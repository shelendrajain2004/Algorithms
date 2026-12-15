#!/usr/bin/env python3
"""
Task Studio - Self-Hosted Brainstorming, Scheduling, and Team Bookmarks
Zero-dependency Python 3 web application that brings the mind map, daily
time-block/reminder planner, and shared team bookmark manager into one workspace.
The bookmark manager supports URLs, Windows folders, local file paths, and UNC
network shares, plus permission-gated browser imports and automatic grouping.

Usage:
    python team_bookmarks.py
    python team_bookmarks.py --port 8080 --host 0.0.0.0
"""

import argparse
import json
import os
import re
import socket
import sqlite3
import sys
import threading
import webbrowser
from datetime import datetime, timezone
from html.parser import HTMLParser
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

APP_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(APP_DIR, "bookmarks.db")
DB_LOCK = threading.Lock()


def get_lan_ip() -> str:
    """Detect the host machine's primary LAN IPv4 address."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"


def infer_bookmark_type(target: str, explicit_type: str = "") -> str:
    """Infer whether target is a web link, folder, or file."""
    if explicit_type in ("link", "folder", "file"):
        return explicit_type
    t = target.strip()
    if re.match(r"^https?://", t, re.IGNORECASE):
        return "link"
    if t.startswith("\\\\") or re.match(r"^[A-Za-z]:\\", t):
        base = os.path.basename(t.rstrip("\\/"))
        if "." in base and not t.endswith("\\"):
            return "file"
        return "folder"
    return "link"


def extract_website_host(target: str) -> str:
    """Extract normalized website hostname (stripping leading www.) for grouping."""
    t = (target or "").strip()
    if not t:
        return "other"
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", t):
        t = "http://" + t
    parsed = urlparse(t)
    host = (parsed.hostname or "").lower()
    if host.startswith("www."):
        host = host[4:]
    return host or "other"


def init_db(db_path: str = DB_PATH) -> None:
    """Initialize SQLite database with WAL mode for concurrent reads/writes."""
    with DB_LOCK:
        conn = sqlite3.connect(db_path)
        try:
            conn.execute("PRAGMA journal_mode=WAL;")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS bookmarks (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    title TEXT NOT NULL,
                    target TEXT NOT NULL,
                    type TEXT NOT NULL DEFAULT 'link',
                    category TEXT NOT NULL DEFAULT 'General',
                    tags TEXT NOT NULL DEFAULT '',
                    description TEXT NOT NULL DEFAULT '',
                    added_by TEXT NOT NULL DEFAULT 'Team',
                    pinned INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL
                )
                """
            )
            cols = {
                row[1]
                for row in conn.execute("PRAGMA table_info(bookmarks)").fetchall()
            }
            if "pinned" not in cols:
                conn.execute(
                    "ALTER TABLE bookmarks ADD COLUMN pinned INTEGER NOT NULL DEFAULT 0"
                )
            conn.commit()
        finally:
            conn.close()


def get_connection(db_path: str = DB_PATH) -> sqlite3.Connection:
    conn = sqlite3.connect(db_path)
    conn.row_factory = sqlite3.Row
    return conn


def get_browser_user_data_dirs() -> dict:
    """Return standard Windows/Linux/macOS User Data directories for Chrome and Edge."""
    dirs = {}
    if sys.platform == "win32":
        local_app = os.environ.get("LOCALAPPDATA", "")
        if local_app:
            dirs["chrome"] = os.path.join(local_app, "Google", "Chrome", "User Data")
            dirs["edge"] = os.path.join(local_app, "Microsoft", "Edge", "User Data")
    elif sys.platform == "darwin":
        home = os.path.expanduser("~")
        dirs["chrome"] = os.path.join(home, "Library", "Application Support", "Google", "Chrome")
        dirs["edge"] = os.path.join(home, "Library", "Application Support", "Microsoft Edge")
    else:
        home = os.path.expanduser("~")
        dirs["chrome"] = os.path.join(home, ".config", "google-chrome")
        dirs["edge"] = os.path.join(home, ".config", "microsoft-edge")
    return dirs


def discover_browser_profiles() -> list:
    """Discover Chrome and Edge profiles that have a Bookmarks file on the host."""
    found = []
    for browser, base_dir in get_browser_user_data_dirs().items():
        if not base_dir or not os.path.isdir(base_dir):
            continue
        try:
            entries = sorted(os.listdir(base_dir))
        except OSError:
            continue
        for entry in entries:
            if entry == "Default" or entry.startswith("Profile "):
                bm_file = os.path.join(base_dir, entry, "Bookmarks")
                if os.path.isfile(bm_file):
                    found.append({
                        "browser": browser,
                        "browser_label": "Google Chrome" if browser == "chrome" else "Microsoft Edge",
                        "profile": entry,
                        "path": bm_file,
                    })
    return found


def parse_chromium_bookmarks_json(raw_text: str, source_label: str = "Browser") -> list:
    """Parse Chromium (Chrome/Edge) Bookmarks JSON into normalized bookmark dicts."""
    data = json.loads(raw_text)
    roots = data.get("roots", {})
    results = []

    def walk(node: dict, folder_trail: list) -> None:
        if not isinstance(node, dict):
            return
        ntype = node.get("type")
        if ntype == "url":
            url = (node.get("url") or "").strip()
            title = (node.get("name") or url).strip()
            if not url or url.lower().startswith(("javascript:", "chrome://", "edge://", "about:")):
                return
            category = " / ".join(folder_trail) if folder_trail else source_label
            results.append({
                "title": title,
                "target": url,
                "type": infer_bookmark_type(url),
                "category": category,
                "tags": source_label.lower().replace(" ", "-"),
                "description": f"Imported from {source_label}",
            })
        elif ntype == "folder" or "children" in node:
            name = (node.get("name") or "").strip()
            next_trail = folder_trail + ([name] if name else [])
            for child in node.get("children", []):
                walk(child, next_trail)

    for root_key in ("bookmark_bar", "other", "synced"):
        if root_key in roots and isinstance(roots[root_key], dict):
            walk(roots[root_key], [])

    return results


class _NetscapeBookmarkParser(HTMLParser):
    """Parser for exported Chrome/Edge HTML bookmark files."""

    def __init__(self, source_label: str = "Browser HTML"):
        super().__init__()
        self.source_label = source_label
        self.folder_stack = []
        self.current_href = None
        self.current_title_parts = []
        self.in_h3 = False
        self.current_h3_parts = []
        self.results = []

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        attr_map = dict(attrs)
        if t == "h3":
            self.in_h3 = True
            self.current_h3_parts = []
        elif t == "a":
            self.current_href = (attr_map.get("href") or "").strip()
            self.current_title_parts = []

    def handle_endtag(self, tag):
        t = tag.lower()
        if t == "h3" and self.in_h3:
            self.in_h3 = False
            folder_name = "".join(self.current_h3_parts).strip()
            if folder_name:
                self.folder_stack.append(folder_name)
        elif t == "dl" and self.folder_stack:
            self.folder_stack.pop()
        elif t == "a" and self.current_href is not None:
            url = self.current_href
            title = "".join(self.current_title_parts).strip() or url
            self.current_href = None
            self.current_title_parts = []
            if url and not url.lower().startswith(("javascript:", "chrome://", "edge://", "about:")):
                category = " / ".join(self.folder_stack) if self.folder_stack else self.source_label
                self.results.append({
                    "title": title,
                    "target": url,
                    "type": infer_bookmark_type(url),
                    "category": category,
                    "tags": "imported",
                    "description": f"Imported from {self.source_label}",
                })

    def handle_data(self, data):
        if self.in_h3:
            self.current_h3_parts.append(data)
        elif self.current_href is not None:
            self.current_title_parts.append(data)


def parse_bookmark_content(raw_text: str, source_label: str = "Browser") -> list:
    """Auto-detect Chromium JSON vs exported HTML bookmark format and parse."""
    stripped = raw_text.lstrip()
    if stripped.startswith("{"):
        return parse_chromium_bookmarks_json(raw_text, source_label)
    parser = _NetscapeBookmarkParser(source_label)
    parser.feed(raw_text)
    return parser.results


HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>TeamBookmarker — Shared Links & Windows Paths</title>
  <style>
    :root, [data-theme="warm"] {
      --bg: #fbf8f3;
      --surface: #ffffff;
      --surface-hover: #f7f2ea;
      --sub-surface: #fdfbf7;
      --row-hover: #f7f1e8;
      --code-bg: #f5efe6;
      --tag-bg: #f3ece1;
      --border: #e6dfd3;
      --border-subtle: #efe9df;
      --border-hover: #cfc4b2;
      --text: #2c2623;
      --text-secondary: #5c534c;
      --muted: #8a7f76;
      --accent: #c86428;
      --accent-hover: #a8501c;
      --accent-soft: rgba(200, 100, 40, 0.10);
      --accent-ring: rgba(200, 100, 40, 0.18);
      --on-accent: #ffffff;
      --green: #2b7a58;
      --amber: #b4690e;
      --purple: #7c4d9c;
      --red: #b83b3b;
      --notice-bg: #fef5eb;
      --notice-border: #f3d2b3;
      --notice-text: #7c3d15;
      --card-shadow: 0 1px 2px rgba(44, 38, 35, 0.04), 0 4px 12px rgba(44, 38, 35, 0.03);
      --card-shadow-hover: 0 4px 14px rgba(44, 38, 35, 0.07);
      --shadow: 0 16px 40px rgba(44, 38, 35, 0.12);
    }

    [data-theme="light"] {
      --bg: #f6f8fa;
      --surface: #ffffff;
      --surface-hover: #f1f5f9;
      --sub-surface: #fafbfc;
      --row-hover: #f1f5f9;
      --code-bg: #f1f5f9;
      --tag-bg: #eef2f6;
      --border: #dce3ec;
      --border-subtle: #e9eef4;
      --border-hover: #b6c2d1;
      --text: #1e293b;
      --text-secondary: #475569;
      --muted: #64748b;
      --accent: #0284c7;
      --accent-hover: #0369a1;
      --accent-soft: rgba(2, 132, 199, 0.10);
      --accent-ring: rgba(2, 132, 199, 0.18);
      --on-accent: #ffffff;
      --green: #059669;
      --amber: #d97706;
      --purple: #7c3aed;
      --red: #dc2626;
      --notice-bg: #e0f2fe;
      --notice-border: #bae6fd;
      --notice-text: #075985;
      --card-shadow: 0 1px 2px rgba(15, 23, 42, 0.04), 0 4px 12px rgba(15, 23, 42, 0.03);
      --card-shadow-hover: 0 4px 14px rgba(15, 23, 42, 0.07);
      --shadow: 0 16px 40px rgba(15, 23, 42, 0.12);
    }

    [data-theme="dark"] {
      --bg: #111827;
      --surface: #1e293b;
      --surface-hover: #273549;
      --sub-surface: rgba(15, 23, 42, 0.45);
      --row-hover: rgba(39, 53, 73, 0.45);
      --code-bg: rgba(15, 23, 42, 0.65);
      --tag-bg: #0f172a;
      --border: #334155;
      --border-subtle: #263244;
      --border-hover: #475569;
      --text: #f1f5f9;
      --text-secondary: #cbd5e1;
      --muted: #94a3b8;
      --accent: #38bdf8;
      --accent-hover: #0ea5e9;
      --accent-soft: rgba(56, 189, 248, 0.14);
      --accent-ring: rgba(56, 189, 248, 0.22);
      --on-accent: #0f172a;
      --green: #34d399;
      --amber: #fbbf24;
      --purple: #a78bfa;
      --red: #f87171;
      --notice-bg: rgba(56, 189, 248, 0.1);
      --notice-border: rgba(56, 189, 248, 0.3);
      --notice-text: #bae6fd;
      --card-shadow: 0 2px 6px rgba(0, 0, 0, 0.2);
      --card-shadow-hover: 0 6px 16px rgba(0, 0, 0, 0.3);
      --shadow: 0 20px 50px rgba(0, 0, 0, 0.55);
    }

    [data-theme="nord"] {
      --bg: #2e3440;
      --surface: #3b4252;
      --surface-hover: #434c5e;
      --sub-surface: rgba(46, 52, 64, 0.55);
      --row-hover: rgba(76, 86, 106, 0.45);
      --code-bg: #2e3440;
      --tag-bg: #2e3440;
      --border: #4c566a;
      --border-subtle: #434c5e;
      --border-hover: #81a1c1;
      --text: #eceff4;
      --text-secondary: #d8dee9;
      --muted: #a5b1c2;
      --accent: #88c0d0;
      --accent-hover: #81a1c1;
      --accent-soft: rgba(136, 192, 208, 0.14);
      --accent-ring: rgba(136, 192, 208, 0.22);
      --on-accent: #2e3440;
      --green: #a3be8c;
      --amber: #ebcb8b;
      --purple: #b48ead;
      --red: #bf616a;
      --notice-bg: rgba(136, 192, 208, 0.12);
      --notice-border: rgba(136, 192, 208, 0.35);
      --notice-text: #d8dee9;
      --card-shadow: 0 2px 6px rgba(0, 0, 0, 0.18);
      --card-shadow-hover: 0 6px 16px rgba(0, 0, 0, 0.28);
      --shadow: 0 20px 50px rgba(0, 0, 0, 0.5);
    }

    [data-theme="emerald"] {
      --bg: #081513;
      --surface: #0f2420;
      --surface-hover: #16332d;
      --sub-surface: rgba(8, 21, 19, 0.55);
      --row-hover: rgba(22, 51, 45, 0.65);
      --code-bg: rgba(8, 21, 19, 0.7);
      --tag-bg: #081513;
      --border: #1e463e;
      --border-subtle: #16332d;
      --border-hover: #2dd4bf;
      --text: #ecfdf5;
      --text-secondary: #a7f3d0;
      --muted: #6ee7b7;
      --accent: #34d399;
      --accent-hover: #10b981;
      --accent-soft: rgba(52, 211, 153, 0.14);
      --accent-ring: rgba(52, 211, 153, 0.22);
      --on-accent: #052e16;
      --green: #4ade80;
      --amber: #fbbf24;
      --purple: #a78bfa;
      --red: #f87171;
      --notice-bg: rgba(52, 211, 153, 0.12);
      --notice-border: rgba(52, 211, 153, 0.35);
      --notice-text: #a7f3d0;
      --card-shadow: 0 2px 6px rgba(0, 0, 0, 0.22);
      --card-shadow-hover: 0 6px 16px rgba(0, 0, 0, 0.34);
      --shadow: 0 20px 50px rgba(0, 0, 0, 0.6);
    }

    * { box-sizing: border-box; margin: 0; padding: 0; }
    body {
      font-family: 'Inter', 'Segoe UI', -apple-system, BlinkMacSystemFont, Roboto, sans-serif;
      background: var(--bg);
      color: var(--text);
      line-height: 1.55;
      min-height: 100vh;
      -webkit-font-smoothing: antialiased;
      transition: background-color 0.2s ease, color 0.2s ease;
    }
    .container { max-width: 1080px; margin: 0 auto; padding: 28px 22px 64px; }

    header {
      display: flex; flex-wrap: wrap; justify-content: space-between;
      align-items: center; gap: 16px; margin-bottom: 22px;
      padding-bottom: 18px; border-bottom: 1px solid var(--border-subtle);
    }
    .brand h1 {
      font-size: 1.45rem; font-weight: 700; letter-spacing: -0.025em;
      display: flex; align-items: center; gap: 9px;
    }
    .brand-dot {
      width: 10px; height: 10px; border-radius: 50%;
      background: var(--accent); display: inline-block;
      box-shadow: 0 0 0 4px var(--accent-soft);
    }
    .brand p { color: var(--muted); font-size: 0.88rem; margin-top: 2px; }
    .header-right { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; }

    .share-bar {
      display: flex; align-items: center; gap: 8px;
      background: var(--surface); border: 1px solid var(--border);
      padding: 6px 12px; border-radius: 999px; font-size: 0.82rem;
      box-shadow: var(--card-shadow);
    }
    .share-bar span { color: var(--muted); font-weight: 500; }
    .share-bar code { color: var(--accent); font-family: Consolas, monospace; font-weight: 600; }

    .theme-switcher {
      display: flex; align-items: center; gap: 6px;
      background: var(--surface); border: 1px solid var(--border);
      padding: 4px 10px; border-radius: 999px; font-size: 0.82rem;
      box-shadow: var(--card-shadow);
    }
    .theme-select {
      background: transparent; color: var(--text); border: none;
      font-size: 0.82rem; font-weight: 600; cursor: pointer; outline: none;
      font-family: inherit;
    }
    .theme-select option { background: var(--surface); color: var(--text); }

    .btn {
      border: 1px solid transparent; border-radius: 10px; padding: 8px 14px;
      font-size: 0.86rem; font-weight: 600; cursor: pointer;
      transition: background 0.15s ease, border-color 0.15s ease, transform 0.08s ease;
      display: inline-flex; align-items: center; gap: 6px;
    }
    .btn:active { transform: scale(0.98); }
    .btn:disabled { opacity: 0.5; cursor: not-allowed; }
    .btn-primary { background: var(--accent); color: var(--on-accent); }
    .btn-primary:hover:not(:disabled) { background: var(--accent-hover); }
    .btn-success { background: var(--green); color: var(--on-accent); }
    .btn-success:hover:not(:disabled) { filter: brightness(0.94); }
    .btn-secondary {
      background: var(--surface); color: var(--text-secondary);
      border-color: var(--border);
    }
    .btn-secondary:hover:not(:disabled) {
      background: var(--surface-hover); color: var(--text); border-color: var(--border-hover);
    }
    .btn-danger {
      background: transparent; color: var(--red);
      border-color: var(--border);
    }
    .btn-danger:hover {
      background: rgba(184, 59, 59, 0.1); border-color: rgba(184, 59, 59, 0.35);
    }
    .btn-sm { padding: 5px 10px; font-size: 0.78rem; border-radius: 8px; }

    .controls {
      display: flex; flex-wrap: wrap; gap: 10px; align-items: center;
      margin-bottom: 16px;
    }
    .search-box {
      flex: 1; min-width: 240px;
      background: var(--surface); border: 1px solid var(--border);
      color: var(--text); padding: 10px 15px; border-radius: 12px;
      font-size: 0.93rem; outline: none;
      box-shadow: var(--card-shadow);
      transition: border-color 0.15s, box-shadow 0.15s;
    }
    .search-box::placeholder { color: var(--muted); }
    .search-box:focus { border-color: var(--accent); box-shadow: 0 0 0 3px var(--accent-ring); }

    .filter-bar {
      display: flex; flex-wrap: wrap; justify-content: space-between;
      align-items: center; gap: 12px; margin-bottom: 20px;
    }
    .tabs { display: flex; flex-wrap: wrap; gap: 6px; }
    .tab {
      background: transparent; color: var(--muted); border: 1px solid transparent;
      padding: 6px 13px; border-radius: 999px; font-size: 0.84rem;
      cursor: pointer; font-weight: 500; transition: all 0.15s;
    }
    .tab:hover { background: var(--surface); color: var(--text); border-color: var(--border); }
    .tab.active {
      background: var(--accent-soft); color: var(--accent);
      border-color: transparent; font-weight: 600;
    }

    .view-controls { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; }
    .segmented {
      display: inline-flex; background: var(--surface); border: 1px solid var(--border);
      border-radius: 10px; padding: 3px; gap: 2px;
      box-shadow: var(--card-shadow);
    }
    .seg-btn {
      border: none; background: transparent; color: var(--muted);
      padding: 5px 12px; border-radius: 7px; font-size: 0.81rem;
      font-weight: 600; cursor: pointer; transition: all 0.15s;
    }
    .seg-btn:hover { color: var(--text); }
    .seg-btn.active { background: var(--accent); color: var(--on-accent); }

    .grid {
      display: grid; grid-template-columns: repeat(auto-fill, minmax(320px, 1fr));
      gap: 14px;
    }
    .card {
      background: var(--surface); border: 1px solid var(--border);
      border-radius: 14px; padding: 16px 18px;
      display: flex; flex-direction: column; justify-content: space-between;
      box-shadow: var(--card-shadow);
      transition: border-color 0.15s, box-shadow 0.15s, transform 0.15s;
    }
    .card:hover {
      border-color: var(--border-hover);
      box-shadow: var(--card-shadow-hover);
      transform: translateY(-1px);
    }
    .card-top { display: flex; justify-content: space-between; align-items: flex-start; gap: 8px; margin-bottom: 6px; }
    .badge {
      font-size: 0.7rem; font-weight: 600; text-transform: uppercase;
      padding: 2px 8px; border-radius: 999px; letter-spacing: 0.04em;
    }
    .badge-link { background: var(--accent-soft); color: var(--accent); }
    .badge-folder { background: rgba(180, 105, 14, 0.12); color: var(--amber); }
    .badge-file { background: rgba(124, 77, 156, 0.12); color: var(--purple); }
    .badge-dup { background: var(--tag-bg); color: var(--muted); }
    .badge-merged { background: rgba(43, 122, 88, 0.12); color: var(--green); }
    .badge-pinned { background: rgba(180, 105, 14, 0.13); color: var(--amber); border: 1px solid rgba(180, 105, 14, 0.28); }
    .btn-pin { background: rgba(180, 105, 14, 0.10); color: var(--amber); border-color: rgba(180, 105, 14, 0.30); }
    .btn-pin:hover { background: rgba(180, 105, 14, 0.18); }
    .card-pinned { border-color: rgba(180, 105, 14, 0.42); }
    .folder-box-pinned { border-color: rgba(180, 105, 14, 0.42); margin-bottom: 14px; }
    .folder-box-pinned > .folder-header { background: rgba(180, 105, 14, 0.06); }
    .pinned-grid-section { margin-bottom: 22px; padding-bottom: 18px; border-bottom: 1px solid var(--border-subtle); }
    .pinned-section-title { font-size: 0.9rem; font-weight: 600; color: var(--amber); margin-bottom: 10px; display: flex; align-items: center; gap: 8px; }

    .card h3 { font-size: 1.02rem; font-weight: 600; margin-bottom: 4px; word-break: break-word; }
    .target-path {
      font-family: Consolas, monospace; font-size: 0.79rem; color: var(--muted);
      background: var(--code-bg); padding: 6px 10px; border-radius: 8px;
      word-break: break-all; margin: 8px 0; border: 1px solid var(--border-subtle);
    }
    .desc { font-size: 0.85rem; color: var(--text-secondary); margin-bottom: 10px; }
    .meta {
      display: flex; flex-wrap: wrap; gap: 6px; align-items: center;
      font-size: 0.76rem; color: var(--muted); margin-bottom: 12px;
    }
    .tag {
      background: var(--tag-bg); border: none;
      padding: 2px 8px; border-radius: 999px; color: var(--text-secondary);
      font-weight: 500;
    }
    .card-actions { display: flex; flex-wrap: wrap; gap: 6px; padding-top: 10px; border-top: 1px solid var(--border-subtle); }

    /* Lightweight Collapsible Folder Structure */
    .folder-stack { display: flex; flex-direction: column; gap: 10px; }
    .folder-box {
      background: var(--surface); border: 1px solid var(--border);
      border-radius: 14px; overflow: hidden;
      box-shadow: var(--card-shadow);
    }
    .folder-header {
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
      gap: 10px; padding: 12px 16px; cursor: pointer;
      background: var(--surface); user-select: none;
      transition: background 0.15s;
    }
    .folder-header:hover { background: var(--surface-hover); }
    .folder-title-wrap {
      display: flex; align-items: center; gap: 10px; min-width: 0; flex: 1;
    }
    .folder-chevron {
      font-size: 0.78rem; color: var(--muted); width: 14px; text-align: center;
    }
    .folder-icon { font-size: 1.05rem; }
    .folder-name {
      font-size: 0.96rem; font-weight: 600; color: var(--text);
      word-break: break-all;
    }
    .folder-count {
      font-size: 0.74rem; font-weight: 600; padding: 2px 9px; border-radius: 999px;
      background: var(--accent-soft); color: var(--accent);
    }
    .folder-actions { display: flex; align-items: center; gap: 6px; }
    .folder-items {
      border-top: 1px solid var(--border-subtle);
      background: var(--sub-surface);
    }
    .folder-row {
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
      gap: 12px; padding: 11px 16px 11px 40px;
      border-bottom: 1px solid var(--border-subtle);
      transition: background 0.12s;
    }
    .folder-row:last-child { border-bottom: none; }
    .folder-row:hover { background: var(--row-hover); }
    .folder-row-main { flex: 1; min-width: 240px; }
    .folder-row-title {
      display: flex; align-items: center; gap: 8px; flex-wrap: wrap;
      font-weight: 600; font-size: 0.93rem; margin-bottom: 2px;
    }
    .folder-row-url {
      font-family: Consolas, monospace; font-size: 0.78rem; color: var(--muted);
      word-break: break-all;
    }
    .folder-row-meta {
      display: flex; flex-wrap: wrap; gap: 6px; align-items: center;
      font-size: 0.74rem; color: var(--muted); margin-top: 5px;
    }
    .folder-row-actions { display: flex; flex-wrap: wrap; gap: 6px; }

    .empty {
      text-align: center; padding: 48px 20px; color: var(--muted);
      background: var(--surface); border: 1px dashed var(--border); border-radius: 14px;
    }

    dialog {
      background: var(--surface); color: var(--text); border: 1px solid var(--border);
      border-radius: 16px; padding: 24px; max-width: 520px; width: 92%;
      margin: auto; box-shadow: var(--shadow);
    }
    dialog.wide { max-width: 760px; }
    dialog::backdrop { background: rgba(28, 25, 23, 0.45); backdrop-filter: blur(2px); }
    dialog h2 { margin-bottom: 14px; font-size: 1.15rem; font-weight: 600; }
    .form-group { margin-bottom: 12px; }
    .form-group label { display: block; font-size: 0.82rem; font-weight: 500; color: var(--text-secondary); margin-bottom: 4px; }
    .form-group input, .form-group select, .form-group textarea {
      width: 100%; background: var(--bg); color: var(--text);
      border: 1px solid var(--border); border-radius: 10px;
      padding: 9px 12px; font-size: 0.9rem; font-family: inherit;
    }
    .form-group input:focus, .form-group select:focus, .form-group textarea:focus {
      outline: none; border-color: var(--accent); box-shadow: 0 0 0 3px var(--accent-ring);
    }
    .modal-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 18px; }

    .import-notice {
      background: var(--notice-bg); border: 1px solid var(--notice-border);
      color: var(--notice-text); padding: 10px 14px; border-radius: 10px; font-size: 0.85rem;
      margin-bottom: 14px;
    }
    .profile-row { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 12px; }
    .preview-toolbar {
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
      gap: 10px; margin: 12px 0 8px; padding: 8px 0; border-top: 1px solid var(--border-subtle);
    }
    .preview-list {
      max-height: 310px; overflow-y: auto; border: 1px solid var(--border);
      border-radius: 10px; background: var(--bg);
    }
    .preview-item {
      display: flex; align-items: flex-start; gap: 10px;
      padding: 9px 12px; border-bottom: 1px solid var(--border-subtle); font-size: 0.85rem;
    }
    .preview-item:last-child { border-bottom: none; }
    .preview-item input[type="checkbox"] { margin-top: 4px; width: 16px; height: 16px; cursor: pointer; accent-color: var(--accent); }
    .preview-info { flex: 1; min-width: 0; }
    .preview-title { font-weight: 600; color: var(--text); word-break: break-word; }
    .preview-url { font-family: Consolas, monospace; font-size: 0.77rem; color: var(--muted); word-break: break-all; }
    .preview-cat { font-size: 0.74rem; color: var(--accent); margin-top: 2px; }

    .toast {
      position: fixed; bottom: 22px; right: 22px; background: var(--text); color: var(--surface);
      padding: 10px 16px; border-radius: 10px; font-weight: 600; font-size: 0.85rem;
      display: none; box-shadow: var(--shadow); z-index: 999;
    }
  </style>
</head>
<body>
  <div class="container">
    <header>
      <div class="brand">
        <h1><span class="brand-dot"></span>TeamBookmarker</h1>
        <p>Shared team directory for web links, Windows folders, files &amp; UNC shares</p>
      </div>
      <div class="header-right">
        <div class="theme-switcher" title="Switch Light, Dark, or Curated Theme">
          <button type="button" id="quickThemeBtn" class="btn btn-secondary btn-sm" onclick="toggleLightDark()" style="padding:3px 8px;" title="Quick toggle Light / Dark">🌙</button>
          <select id="themeSelect" class="theme-select" onchange="setTheme(this.value)" aria-label="Color Theme">
            <option value="warm">Warm Linen (Default)</option>
            <option value="light">Light (Clean Daylight)</option>
            <option value="dark">Dark (Midnight Slate)</option>
            <option value="nord">Nord Frost</option>
            <option value="emerald">Emerald Studio</option>
          </select>
        </div>
        <div class="share-bar">
          <span>Team Link:</span>
          <code id="shareUrl">Loading...</code>
          <button class="btn btn-secondary btn-sm" onclick="copyShareUrl()">Copy Link</button>
        </div>
      </div>
    </header>

    <div class="controls">
      <input id="searchInput" class="search-box" type="text" placeholder="Search by title, URL/path, website, category, tag, or author..." oninput="render()" />
      <button class="btn btn-primary" onclick="openModal()">+ Add Bookmark</button>
      <button class="btn btn-secondary" onclick="openImportModal()">Import Chrome / Edge</button>
      <button class="btn btn-secondary" onclick="exportBookmarks()">Export JSON</button>
    </div>

    <div class="filter-bar">
      <div class="tabs" id="typeTabs">
        <button class="tab active" data-type="all" onclick="setTypeFilter('all', this)">All</button>
        <button class="tab" data-type="link" onclick="setTypeFilter('link', this)">Web Links</button>
        <button class="tab" data-type="folder" onclick="setTypeFilter('folder', this)">Windows Folders</button>
        <button class="tab" data-type="file" onclick="setTypeFilter('file', this)">Files</button>
      </div>

      <div class="view-controls">
        <div class="segmented" title="Auto-merge bookmarks by website or category into collapsible folders">
          <button class="seg-btn active" id="viewFoldersBtn" onclick="setViewMode('folders')">Website Folders</button>
          <button class="seg-btn" id="viewCategoryBtn" onclick="setViewMode('category')">Category Folders</button>
          <button class="seg-btn" id="viewGridBtn" onclick="setViewMode('grid')">Cards</button>
        </div>
        <div id="folderExpandControls" style="display:flex; gap:6px;">
          <button class="btn btn-secondary btn-sm" onclick="expandAllFolders(true)">Expand All</button>
          <button class="btn btn-secondary btn-sm" onclick="expandAllFolders(false)">Collapse All</button>
        </div>
      </div>
    </div>

    <div id="bookmarkContainer"></div>
  </div>

  <!-- Add / Edit Modal -->
  <dialog id="bookmarkModal">
    <h2 id="modalTitle">Add Bookmark</h2>
    <form id="bookmarkForm" onsubmit="saveBookmark(event)">
      <input type="hidden" id="bmId" />
      <div class="form-group">
        <label>Title *</label>
        <input id="bmTitle" required placeholder="e.g., Q4 Architecture Docs or Shared Releases Folder" />
      </div>
      <div class="form-group">
        <label>Type *</label>
        <select id="bmType">
          <option value="link">Web Link (https://...)</option>
          <option value="folder">Windows Folder / UNC Share (C:\... or \\server\...)</option>
          <option value="file">File Path (C:\docs\spec.pdf)</option>
        </select>
      </div>
      <div class="form-group">
        <label>URL or Windows Path *</label>
        <input id="bmTarget" required placeholder="https://... or \\fileserver\team\builds or C:\Projects" />
      </div>
      <div class="form-group">
        <label>Category</label>
        <input id="bmCategory" placeholder="e.g., Engineering, Docs, Tools, Builds" value="General" />
      </div>
      <div class="form-group">
        <label>Tags (comma-separated)</label>
        <input id="bmTags" placeholder="e.g., release, wiki, prod" />
      </div>
      <div class="form-group">
        <label>Added By</label>
        <input id="bmAddedBy" placeholder="Your name" value="Team" />
      </div>
      <div class="form-group">
        <label>Description</label>
        <textarea id="bmDesc" rows="2" placeholder="Optional context for teammates..."></textarea>
      </div>
      <div class="form-group" style="display:flex; align-items:center; gap:8px;">
        <input type="checkbox" id="bmPinned" style="width:16px; height:16px; cursor:pointer;" />
        <label for="bmPinned" style="margin:0; cursor:pointer; color:var(--text);">Pin this bookmark to top</label>
      </div>
      <div class="modal-actions">
        <button type="button" class="btn btn-secondary" onclick="closeModal()">Cancel</button>
        <button type="submit" class="btn btn-primary">Save</button>
      </div>
    </form>
  </dialog>

  <!-- Import Chrome / Edge Permission Modal -->
  <dialog id="importModal" class="wide">
    <h2>Import from Chrome / Edge Bookmarks</h2>
    <div class="import-notice">
      <strong>Permission Required:</strong> Scanning a browser profile or file only <em>previews</em> bookmarks here. Nothing is added to the shared team database until you review, select, and click <strong>Approve &amp; Add Selected</strong>.
    </div>

    <div id="hostProfilesSection" style="display:none;">
      <label style="display:block; font-size:0.84rem; color:var(--muted); margin-bottom:6px;">
        Detected Local Browser Profiles (Host Machine):
      </label>
      <div id="profileButtons" class="profile-row"></div>
    </div>

    <div class="form-group">
      <label>Or select a Chrome/Edge <code>Bookmarks</code> JSON file or exported <code>.html</code> file:</label>
      <input type="file" id="importFileInput" accept=".html,.htm,.json,*" onchange="handleImportFile(event)" />
    </div>

    <div id="previewSection" style="display:none;">
      <div class="preview-toolbar">
        <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
          <input id="previewSearch" type="text" placeholder="Filter preview..." oninput="renderPreview()"
                 style="background:var(--bg); color:var(--text); border:1px solid var(--border); border-radius:6px; padding:5px 9px; font-size:0.84rem;" />
          <button type="button" class="btn btn-secondary btn-sm" onclick="toggleAllPreview(true)">Select New</button>
          <button type="button" class="btn btn-secondary btn-sm" onclick="toggleAllPreview(false)">Deselect All</button>
        </div>
        <span id="previewCount" style="font-size:0.84rem; color:var(--muted);"></span>
      </div>

      <div id="previewList" class="preview-list"></div>

      <div style="display:flex; gap:12px; margin-top:12px; flex-wrap:wrap;">
        <div class="form-group" style="flex:1; min-width:180px; margin-bottom:0;">
          <label>Added By</label>
          <input id="importAddedBy" value="Team" placeholder="Your name" />
        </div>
        <div class="form-group" style="flex:1; min-width:180px; margin-bottom:0;">
          <label>Override Category (optional)</label>
          <input id="importCategoryOverride" placeholder="Leave blank to keep browser folders" />
        </div>
      </div>
    </div>

    <div class="modal-actions">
      <button type="button" class="btn btn-secondary" onclick="closeImportModal()">Cancel</button>
      <button type="button" id="confirmImportBtn" class="btn btn-success" onclick="confirmImport()" disabled>
        Approve &amp; Add Selected (0)
      </button>
    </div>
  </dialog>

  <div id="toast" class="toast"></div>

  <script>
    let bookmarks = [];
    let activeType = 'all';
    let viewMode = localStorage.getItem('tb_view_mode') || 'folders';
    let collapsedFolders = new Set((() => {
      try { return JSON.parse(localStorage.getItem('tb_collapsed_folders') || '[]'); }
      catch (e) { return []; }
    })());
    function saveCollapsedState() {
      localStorage.setItem('tb_collapsed_folders', JSON.stringify(Array.from(collapsedFolders)));
    }
    let isLocalHost = false;
    let previewItems = [];

    async function loadServerInfo() {
      const res = await fetch('/api/info');
      const info = await res.json();
      isLocalHost = info.is_localhost;
      document.getElementById('shareUrl').textContent = info.share_url;
    }

    async function loadBookmarks() {
      const res = await fetch('/api/bookmarks');
      bookmarks = await res.json();
      render();
    }

    function setTypeFilter(type, el) {
      activeType = type;
      document.querySelectorAll('#typeTabs .tab').forEach(t => t.classList.remove('active'));
      el.classList.add('active');
      render();
    }

    function setViewMode(mode) {
      if (!['folders', 'category', 'grid'].includes(mode)) mode = 'folders';
      viewMode = mode;
      localStorage.setItem('tb_view_mode', mode);
      document.getElementById('viewFoldersBtn').classList.toggle('active', mode === 'folders');
      document.getElementById('viewCategoryBtn').classList.toggle('active', mode === 'category');
      document.getElementById('viewGridBtn').classList.toggle('active', mode === 'grid');
      document.getElementById('folderExpandControls').style.display = (mode === 'folders' || mode === 'category') ? 'flex' : 'none';
      render();
    }

    function showToast(msg) {
      const toast = document.getElementById('toast');
      toast.textContent = msg;
      toast.style.display = 'block';
      setTimeout(() => { toast.style.display = 'none'; }, 2600);
    }

    function copyText(text, label = 'Copied to clipboard!') {
      if (navigator.clipboard && window.isSecureContext) {
        navigator.clipboard.writeText(text).then(() => showToast(label));
      } else {
        const ta = document.createElement('textarea');
        ta.value = text;
        document.body.appendChild(ta);
        ta.select();
        document.execCommand('copy');
        ta.remove();
        showToast(label);
      }
    }

    function copyShareUrl() {
      copyText(document.getElementById('shareUrl').textContent, 'Team link copied!');
    }

    function escapeHtml(str) {
      return String(str || '')
        .replace(/&/g, '&amp;').replace(/</g, '&lt;')
        .replace(/>/g, '&gt;').replace(/"/g, '&quot;');
    }

    async function openOnHost(id) {
      const res = await fetch(`/api/bookmarks/${id}/open`, { method: 'POST' });
      const data = await res.json();
      if (res.ok) showToast('Opened on host machine');
      else showToast(data.error || 'Could not open path');
    }

    async function togglePin(id) {
      const res = await fetch(`/api/bookmarks/${id}/pin`, { method: 'POST' });
      const data = await res.json();
      if (res.ok) {
        await loadBookmarks();
        showToast(data.pinned ? 'Pinned to top' : 'Unpinned');
      } else {
        showToast(data.error || 'Could not update pin');
      }
    }

    function getWebsiteFolderKey(bm) {
      if (bm.type === 'link') {
        try {
          const raw = /^https?:\/\//i.test(bm.target) ? bm.target : 'http://' + bm.target;
          let host = new URL(raw).hostname.toLowerCase();
          if (host.startsWith('www.')) host = host.slice(4);
          return { key: `site:${host}`, label: host || 'Other Links', icon: '🌐', kind: 'website' };
        } catch (e) {
          return { key: 'site:other', label: 'Other Links', icon: '🌐', kind: 'website' };
        }
      }
      const t = (bm.target || '').trim();
      if (t.startsWith('\\\\')) {
        const parts = t.slice(2).split('\\').filter(Boolean);
        const server = parts[0] || 'Network Share';
        return { key: `unc:${server.toLowerCase()}`, label: `\\\\${server}`, icon: '🖥️', kind: 'path' };
      }
      const driveMatch = t.match(/^([A-Za-z]):\\/);
      if (driveMatch) {
        const drive = driveMatch[1].toUpperCase();
        return { key: `drive:${drive}`, label: `Local Drive (${drive}:\\)`, icon: '📁', kind: 'path' };
      }
      return { key: 'path:local', label: 'Windows Paths & Files', icon: '📁', kind: 'path' };
    }

    function getCategoryFolderKey(bm) {
      const rawCat = (bm.category || 'General').trim() || 'General';
      return { key: `cat:${rawCat.toLowerCase()}`, label: rawCat, icon: '📂', kind: 'category' };
    }

    function getGroupKey(bm) {
      return viewMode === 'category' ? getCategoryFolderKey(bm) : getWebsiteFolderKey(bm);
    }

    function copyBookmarkTarget(id) {
      const bm = bookmarks.find(b => b.id === id);
      if (bm) copyText(bm.target, 'Path copied! Paste in File Explorer or Win+R');
    }

    function toggleFolder(folderKey) {
      if (!folderKey) return;
      if (collapsedFolders.has(folderKey)) collapsedFolders.delete(folderKey);
      else collapsedFolders.add(folderKey);
      saveCollapsedState();
      render();
    }

    function expandAllFolders(expand) {
      if (expand) {
        collapsedFolders.clear();
      } else {
        collapsedFolders.add('special:pinned');
        bookmarks.forEach(b => collapsedFolders.add(getGroupKey(b).key));
      }
      saveCollapsedState();
      render();
    }

    function copyFolderLinks(folderKey, event) {
      event.stopPropagation();
      const targets = (folderKey === 'special:pinned'
        ? bookmarks.filter(b => !!b.pinned)
        : bookmarks.filter(b => getGroupKey(b).key === folderKey)
      ).map(b => b.target);
      if (targets.length) {
        copyText(targets.join('\n'), `Copied ${targets.length} link(s) from folder!`);
      }
    }

    function render() {
      const q = document.getElementById('searchInput').value.trim().toLowerCase();
      const filtered = bookmarks.filter(b => {
        if (activeType !== 'all' && b.type !== activeType) return false;
        if (!q) return true;
        return [b.title, b.target, b.category, b.tags, b.description, b.added_by]
          .some(v => (v || '').toLowerCase().includes(q));
      });

      const container = document.getElementById('bookmarkContainer');
      if (!filtered.length) {
        container.innerHTML = `<div class="empty">
          No bookmarks match your filter. Click <strong>+ Add Bookmark</strong> or <strong>Import Chrome / Edge</strong>.
        </div>`;
        return;
      }

      if (viewMode === 'folders' || viewMode === 'category') {
        renderFolderView(container, filtered);
      } else {
        renderGridView(container, filtered);
      }
    }

    function renderFolderRow(b) {
      const badgeClass = `badge-${b.type}`;
      const isPinned = !!b.pinned;
      const tagsHtml = (b.tags || '').split(',').map(t => t.trim()).filter(Boolean)
        .map(t => `<span class="tag">#${escapeHtml(t)}</span>`).join('');

      const primaryAction = b.type === 'link'
        ? `<a class="btn btn-primary btn-sm" href="${escapeHtml(b.target)}" target="_blank" rel="noopener noreferrer" style="text-decoration:none;">Open Link</a>`
        : `<button class="btn btn-primary btn-sm" onclick="copyBookmarkTarget(${b.id})">Copy Path</button>`;

      const hostOpenBtn = (isLocalHost && b.type !== 'link')
        ? `<button class="btn btn-secondary btn-sm" onclick="openOnHost(${b.id})">Open Local</button>`
        : '';

      const pinBtn = isPinned
        ? `<button class="btn btn-pin btn-sm" onclick="togglePin(${b.id})" title="Unpin from top">Unpin</button>`
        : `<button class="btn btn-secondary btn-sm" onclick="togglePin(${b.id})" title="Pin to top">Pin</button>`;

      return `
        <div class="folder-row">
          <div class="folder-row-main">
            <div class="folder-row-title">
              <span>${escapeHtml(b.title)}</span>
              <span class="badge ${badgeClass}">${escapeHtml(b.type)}</span>
              ${isPinned ? '<span class="badge badge-pinned">📌 Pinned</span>' : ''}
            </div>
            <div class="folder-row-url">${escapeHtml(b.target)}</div>
            ${b.description ? `<div style="font-size:0.82rem; color:var(--text-secondary); margin-top:3px;">${escapeHtml(b.description)}</div>` : ''}
            <div class="folder-row-meta">
              <span class="tag">${escapeHtml(b.category)}</span>
              ${tagsHtml}
              <span>by ${escapeHtml(b.added_by)}</span>
            </div>
          </div>
          <div class="folder-row-actions">
            ${primaryAction}
            ${hostOpenBtn}
            ${pinBtn}
            <button class="btn btn-secondary btn-sm" onclick="editBookmark(${b.id})">Edit</button>
            <button class="btn btn-danger btn-sm" onclick="deleteBookmark(${b.id})">Delete</button>
          </div>
        </div>
      `;
    }

    function renderFolderBox(g, extraClass = '') {
      const isCollapsed = collapsedFolders.has(g.key);
      const countLabel = g.items.length === 1 ? '1 item' : `${g.items.length} items`;
      const mergedBadge = (g.items.length > 1 && g.key !== 'special:pinned')
        ? `<span class="badge badge-merged">Auto-Merged</span>`
        : '';
      const rowsHtml = isCollapsed ? '' : `<div class="folder-items">` + g.items.map(renderFolderRow).join('') + `</div>`;

      return `
        <div class="folder-box ${extraClass}">
          <div class="folder-header" role="button" tabindex="0" aria-expanded="${!isCollapsed}" data-folder-key="${escapeHtml(g.key)}" onclick="toggleFolder(this.dataset.folderKey)" onkeydown="if(event.key==='Enter'||event.key===' '){event.preventDefault();toggleFolder(this.dataset.folderKey);}">
            <div class="folder-title-wrap">
              <span class="folder-chevron">${isCollapsed ? '▶' : '▼'}</span>
              <span class="folder-icon">${g.icon}</span>
              <span class="folder-name">${escapeHtml(g.label)}</span>
              <span class="folder-count">${countLabel}</span>
              ${mergedBadge}
            </div>
            <div class="folder-actions">
              <button class="btn btn-secondary btn-sm" data-folder-key="${escapeHtml(g.key)}" onclick="copyFolderLinks(this.dataset.folderKey, event)">Copy All</button>
              <button class="btn btn-secondary btn-sm" data-folder-key="${escapeHtml(g.key)}" onclick="event.stopPropagation(); toggleFolder(this.dataset.folderKey)">${isCollapsed ? 'Expand' : 'Collapse'}</button>
            </div>
          </div>
          ${rowsHtml}
        </div>
      `;
    }

    function renderFolderView(container, filtered) {
      const pinnedItems = filtered.filter(b => !!b.pinned);
      const groupsMap = new Map();
      for (const b of filtered) {
        const info = getGroupKey(b);
        if (!groupsMap.has(info.key)) {
          groupsMap.set(info.key, { ...info, items: [] });
        }
        groupsMap.get(info.key).items.push(b);
      }

      // Sort items inside each group with pinned first, then sort folders
      const groups = Array.from(groupsMap.values()).map(g => {
        g.items.sort((a, b) => (b.pinned ? 1 : 0) - (a.pinned ? 1 : 0) || b.id - a.id);
        return g;
      }).sort((a, b) => {
        if (b.items.length !== a.items.length) return b.items.length - a.items.length;
        return a.label.localeCompare(b.label);
      });

      const pinnedBoxHtml = pinnedItems.length
        ? renderFolderBox({ key: 'special:pinned', label: 'Pinned Bookmarks', icon: '📌', items: pinnedItems }, 'folder-box-pinned')
        : '';

      container.innerHTML = `<div class="folder-stack">` + pinnedBoxHtml + groups.map(g => renderFolderBox(g)).join('') + `</div>`;
    }

    function renderGridCard(b) {
      const badgeClass = `badge-${b.type}`;
      const isPinned = !!b.pinned;
      const tagsHtml = (b.tags || '').split(',').map(t => t.trim()).filter(Boolean)
        .map(t => `<span class="tag">#${escapeHtml(t)}</span>`).join('');

      let primaryAction = '';
      if (b.type === 'link') {
        primaryAction = `<a class="btn btn-primary btn-sm" href="${escapeHtml(b.target)}" target="_blank" rel="noopener noreferrer" style="text-decoration:none;">Open Link</a>`;
      } else {
        primaryAction = `<button class="btn btn-primary btn-sm" onclick="copyBookmarkTarget(${b.id})">Copy Path</button>`;
      }

      const hostOpenBtn = (isLocalHost && b.type !== 'link')
        ? `<button class="btn btn-secondary btn-sm" onclick="openOnHost(${b.id})">Open Local</button>`
        : '';

      const pinBtn = isPinned
        ? `<button class="btn btn-pin btn-sm" onclick="togglePin(${b.id})" title="Unpin from top">Unpin</button>`
        : `<button class="btn btn-secondary btn-sm" onclick="togglePin(${b.id})" title="Pin to top">Pin</button>`;

      return `
        <div class="card ${isPinned ? 'card-pinned' : ''}">
          <div>
            <div class="card-top">
              <h3>${escapeHtml(b.title)}</h3>
              <div style="display:flex; gap:6px; align-items:center; flex-shrink:0;">
                ${isPinned ? '<span class="badge badge-pinned">📌 Pinned</span>' : ''}
                <span class="badge ${badgeClass}">${escapeHtml(b.type)}</span>
              </div>
            </div>
            <div class="target-path">${escapeHtml(b.target)}</div>
            ${b.description ? `<p class="desc">${escapeHtml(b.description)}</p>` : ''}
            <div class="meta">
              <span class="tag">${escapeHtml(b.category)}</span>
              ${tagsHtml}
              <span>by ${escapeHtml(b.added_by)}</span>
            </div>
          </div>
          <div class="card-actions">
            ${primaryAction}
            ${hostOpenBtn}
            ${pinBtn}
            <button class="btn btn-secondary btn-sm" onclick="editBookmark(${b.id})">Edit</button>
            <button class="btn btn-danger btn-sm" onclick="deleteBookmark(${b.id})">Delete</button>
          </div>
        </div>
      `;
    }

    function renderGridView(container, filtered) {
      const pinned = filtered.filter(b => !!b.pinned);
      const others = filtered.filter(b => !b.pinned);
      let html = '';
      if (pinned.length) {
        html += `<div class="pinned-grid-section">
          <div class="pinned-section-title">📌 Pinned on Top (${pinned.length})</div>
          <div class="grid">` + pinned.map(renderGridCard).join('') + `</div>
        </div>`;
      }
      if (others.length) {
        html += `<div class="grid">` + others.map(renderGridCard).join('') + `</div>`;
      }
      container.innerHTML = html;
    }

    function openModal(bm = null) {
      document.getElementById('modalTitle').textContent = bm ? 'Edit Bookmark' : 'Add Bookmark';
      document.getElementById('bmId').value = bm ? bm.id : '';
      document.getElementById('bmTitle').value = bm ? bm.title : '';
      document.getElementById('bmType').value = bm ? bm.type : 'link';
      document.getElementById('bmTarget').value = bm ? bm.target : '';
      document.getElementById('bmCategory').value = bm ? bm.category : 'General';
      document.getElementById('bmTags').value = bm ? bm.tags : '';
      document.getElementById('bmAddedBy').value = bm ? bm.added_by : 'Team';
      document.getElementById('bmDesc').value = bm ? bm.description : '';
      document.getElementById('bmPinned').checked = bm ? !!bm.pinned : false;
      document.getElementById('bookmarkModal').showModal();
    }

    function closeModal() {
      document.getElementById('bookmarkModal').close();
    }

    function editBookmark(id) {
      const bm = bookmarks.find(b => b.id === id);
      if (bm) openModal(bm);
    }

    async function saveBookmark(e) {
      e.preventDefault();
      const id = document.getElementById('bmId').value;
      const payload = {
        title: document.getElementById('bmTitle').value.trim(),
        type: document.getElementById('bmType').value,
        target: document.getElementById('bmTarget').value.trim(),
        category: document.getElementById('bmCategory').value.trim() || 'General',
        tags: document.getElementById('bmTags').value.trim(),
        added_by: document.getElementById('bmAddedBy').value.trim() || 'Team',
        description: document.getElementById('bmDesc').value.trim(),
        pinned: document.getElementById('bmPinned').checked ? 1 : 0,
      };
      const url = id ? `/api/bookmarks/${id}` : '/api/bookmarks';
      const method = id ? 'PUT' : 'POST';
      const res = await fetch(url, {
        method,
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload),
      });
      if (res.ok) {
        closeModal();
        await loadBookmarks();
        showToast(id ? 'Bookmark updated' : 'Bookmark added');
      }
    }

    async function deleteBookmark(id) {
      if (!confirm('Delete this bookmark for the team?')) return;
      const res = await fetch(`/api/bookmarks/${id}`, { method: 'DELETE' });
      if (res.ok) {
        await loadBookmarks();
        showToast('Bookmark deleted');
      }
    }

    function exportBookmarks() {
      const blob = new Blob([JSON.stringify(bookmarks, null, 2)], { type: 'application/json' });
      const a = document.createElement('a');
      a.href = URL.createObjectURL(blob);
      a.download = 'team-bookmarks.json';
      a.click();
    }

    // --- Browser Import (Preview + Permission Flow) ---
    async function openImportModal() {
      previewItems = [];
      document.getElementById('previewSection').style.display = 'none';
      document.getElementById('importFileInput').value = '';
      document.getElementById('previewSearch').value = '';
      updateConfirmButton();
      document.getElementById('importModal').showModal();

      if (isLocalHost) {
        const res = await fetch('/api/import/browser-profiles');
        if (res.ok) {
          const profiles = await res.json();
          const sec = document.getElementById('hostProfilesSection');
          const box = document.getElementById('profileButtons');
          if (profiles.length) {
            sec.style.display = 'block';
            box.innerHTML = profiles.map((p, idx) =>
              `<button type="button" class="btn btn-secondary btn-sm" onclick="previewBrowserProfile('${escapeHtml(p.browser)}', '${escapeHtml(p.profile)}')">
                Scan ${escapeHtml(p.browser_label)} (${escapeHtml(p.profile)})
              </button>`
            ).join('');
          } else {
            sec.style.display = 'none';
          }
        }
      }
    }

    function closeImportModal() {
      document.getElementById('importModal').close();
    }

    async function previewBrowserProfile(browser, profile) {
      const res = await fetch('/api/import/preview-browser', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ browser, profile }),
      });
      const data = await res.json();
      if (!res.ok) {
        showToast(data.error || 'Could not read browser profile');
        return;
      }
      setPreviewItems(data.items || []);
    }

    function handleImportFile(e) {
      const file = e.target.files[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = async (ev) => {
        const res = await fetch('/api/import/preview-file', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ content: ev.target.result, filename: file.name }),
        });
        const data = await res.json();
        if (!res.ok) {
          showToast(data.error || 'Could not parse bookmark file');
          return;
        }
        setPreviewItems(data.items || []);
      };
      reader.readAsText(file);
    }

    function setPreviewItems(items) {
      previewItems = items.map((it, idx) => ({
        ...it,
        _idx: idx,
        selected: !it.already_exists,
      }));
      document.getElementById('previewSection').style.display = 'block';
      renderPreview();
    }

    function renderPreview() {
      const q = document.getElementById('previewSearch').value.trim().toLowerCase();
      const list = document.getElementById('previewList');
      const filtered = previewItems.filter(it =>
        !q || (it.title + ' ' + it.target + ' ' + it.category).toLowerCase().includes(q)
      );

      if (!filtered.length) {
        list.innerHTML = '<div style="padding:16px; color:var(--muted); text-align:center;">No bookmarks found.</div>';
      } else {
        list.innerHTML = filtered.map(it => `
          <label class="preview-item">
            <input type="checkbox" ${it.selected ? 'checked' : ''} onchange="togglePreviewItem(${it._idx}, this.checked)" />
            <div class="preview-info">
              <div class="preview-title">
                ${escapeHtml(it.title)}
                ${it.already_exists ? '<span class="badge badge-dup" style="margin-left:6px;">Already Added</span>' : ''}
              </div>
              <div class="preview-url">${escapeHtml(it.target)}</div>
              <div class="preview-cat">Folder: ${escapeHtml(it.category)}</div>
            </div>
          </label>
        `).join('');
      }
      updateConfirmButton();
    }

    function togglePreviewItem(idx, checked) {
      if (previewItems[idx]) previewItems[idx].selected = checked;
      updateConfirmButton();
    }

    function toggleAllPreview(selectNew) {
      previewItems.forEach(it => {
        it.selected = selectNew ? !it.already_exists : false;
      });
      renderPreview();
    }

    function updateConfirmButton() {
      const selectedCount = previewItems.filter(it => it.selected).length;
      const btn = document.getElementById('confirmImportBtn');
      btn.textContent = `Approve & Add Selected (${selectedCount})`;
      btn.disabled = selectedCount === 0;
      document.getElementById('previewCount').textContent =
        previewItems.length ? `${selectedCount} of ${previewItems.length} selected` : '';
    }

    async function confirmImport() {
      const chosen = previewItems.filter(it => it.selected);
      if (!chosen.length) return;
      if (!confirm(`Permission check: Add ${chosen.length} selected bookmark(s) to the shared TeamBookmarker database?`)) {
        return;
      }
      const addedBy = document.getElementById('importAddedBy').value.trim() || 'Team';
      const categoryOverride = document.getElementById('importCategoryOverride').value.trim();
      const res = await fetch('/api/import/confirm', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          approved: true,
          added_by: addedBy,
          category_override: categoryOverride,
          items: chosen,
        }),
      });
      const data = await res.json();
      if (res.ok) {
        closeImportModal();
        await loadBookmarks();
        showToast(`Added ${data.added_count} bookmark(s) to TeamBookmarker!`);
      } else {
        showToast(data.error || 'Import failed');
      }
    }

    const VALID_THEMES = ['dark', 'light', 'nord', 'emerald', 'warm'];
    const LIGHT_THEMES = new Set(['light', 'warm']);
    function setTheme(theme) {
      if (!VALID_THEMES.includes(theme)) theme = 'dark';
      document.documentElement.setAttribute('data-theme', theme);
      localStorage.setItem('tb_theme', theme);
      const sel = document.getElementById('themeSelect');
      if (sel) sel.value = theme;
      const btn = document.getElementById('quickThemeBtn');
      if (btn) btn.textContent = LIGHT_THEMES.has(theme) ? '☀️' : '🌙';
    }
    function toggleLightDark() {
      const current = document.documentElement.getAttribute('data-theme') || 'dark';
      setTheme(LIGHT_THEMES.has(current) ? 'dark' : 'warm');
    }
    (function initTheme() {
      const saved = localStorage.getItem('tb_theme');
      if (saved && VALID_THEMES.includes(saved)) {
        setTheme(saved);
      } else {
        setTheme('warm');
      }
    })();

    setViewMode(viewMode);
    loadServerInfo();
    loadBookmarks();
  </script>
</body>
</html>
"""

UNIFIED_APP_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <meta name="theme-color" content="#172b3a">
  <title>Task Studio — Think, Plan, Save</title>
  <style>
    * { box-sizing: border-box; }
    html, body { margin: 0; min-height: 100%; font-family: "Segoe UI", Arial, sans-serif; color: #172b3a; background: #f3f6f7; }
    .studio-header { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px; padding: 12px 20px; color: #f6f8fa; background: #172b3a; }
    .studio-brand { display: flex; align-items: baseline; gap: 10px; }
    .studio-brand h1 { margin: 0; font-size: 1.15rem; font-weight: 650; }
    .studio-brand span { color: #b7c8d3; font-size: .85rem; }
    .studio-nav { display: flex; flex-wrap: wrap; gap: 8px; }
    .studio-nav button, .studio-alerts { border: 1px solid #536775; border-radius: 6px; padding: 8px 13px; color: #f6f8fa; background: transparent; font: inherit; cursor: pointer; }
    .studio-nav button:hover, .studio-nav button[aria-current="page"], .studio-alerts:hover { color: #172b3a; background: #d6e5ec; border-color: #d6e5ec; }
    .studio-frame { display: none; width: 100%; height: calc(100vh - 65px); min-height: 620px; border: 0; background: white; }
    .studio-frame.is-active { display: block; }
    @media (max-width: 640px) {
      .studio-header { padding: 10px 12px; }
      .studio-brand { width: 100%; }
      .studio-frame { height: calc(100vh - 108px); min-height: 560px; }
    }
  </style>
</head>
<body>
  <header class="studio-header">
    <div class="studio-brand">
      <h1>Task Studio</h1>
      <span>Think it through. Plan the time. Keep your resources close.</span>
    </div>
    <nav class="studio-nav" aria-label="Workspace">
      <button type="button" data-app="brainstorm" aria-current="page">Brainstorm</button>
      <button type="button" data-app="planner">Time planner</button>
      <button type="button" data-app="bookmarks">Team bookmarks</button>
      <button type="button" id="desktop-alerts" class="studio-alerts">Enable desktop alerts</button>
    </nav>
  </header>
  <iframe id="brainstorm-frame" class="studio-frame is-active" title="Brainstorm mind map" src="/brainstorm"></iframe>
  <iframe id="planner-frame" class="studio-frame" title="Daily time planner" src="/planner"></iframe>
  <iframe id="bookmarks-frame" class="studio-frame" title="Team bookmarks" src="/bookmarks"></iframe>
  <script>
    (function () {
      const apps = ["brainstorm", "planner", "bookmarks"];
      const buttons = Array.from(document.querySelectorAll(".studio-nav button[data-app]"));
      const frames = Object.fromEntries(apps.map(function (app) {
        return [app, document.getElementById(app + "-frame")];
      }));

      function showApp(app, updateHash) {
        if (!apps.includes(app)) app = "brainstorm";
        apps.forEach(function (name) {
          frames[name].classList.toggle("is-active", name === app);
        });
        buttons.forEach(function (button) {
          if (button.dataset.app === app) button.setAttribute("aria-current", "page");
          else button.removeAttribute("aria-current");
        });
        try { localStorage.setItem("task-studio-active-app", app); } catch (_err) {}
        if (updateHash && location.hash !== "#" + app) history.replaceState(null, "", "#" + app);
      }

      function sendNotificationPermission() {
        if (frames.planner.contentWindow) {
          frames.planner.contentWindow.postMessage({
            type: "planner-notification-permission",
            permission: typeof Notification === "undefined" ? "unavailable" : Notification.permission
          }, location.origin);
        }
      }

      buttons.forEach(function (button) {
        button.addEventListener("click", function () { showApp(button.dataset.app, true); });
      });
      frames.planner.addEventListener("load", sendNotificationPermission);
      document.getElementById("desktop-alerts").addEventListener("click", function () {
        const button = this;
        if (typeof Notification === "undefined") {
          button.textContent = "Desktop alerts unavailable";
          return;
        }
        Notification.requestPermission().then(function (permission) {
          button.textContent = permission === "granted" ? "Desktop alerts enabled" : "Desktop alerts not enabled";
          sendNotificationPermission();
        }).catch(function () {
          button.textContent = "Could not enable alerts";
        });
      });
      window.addEventListener("hashchange", function () {
        showApp(location.hash.slice(1), false);
      });
      window.addEventListener("message", function (event) {
        if (event.origin !== location.origin || !event.data) return;
        if (event.source === frames.brainstorm.contentWindow && event.data.type === "brainstorm-task") {
          showApp("planner", true);
          frames.planner.contentWindow.postMessage(event.data, location.origin);
        } else if (event.source === frames.planner.contentWindow && event.data.type === "planner-show-notification" &&
                   typeof Notification !== "undefined" && Notification.permission === "granted") {
          new Notification(String(event.data.title || "Task reminder"), { body: String(event.data.body || "") });
        }
      });

      let initialApp = location.hash.slice(1);
      if (!apps.includes(initialApp)) {
        try { initialApp = localStorage.getItem("task-studio-active-app") || "brainstorm"; } catch (_err) { initialApp = "brainstorm"; }
      }
      showApp(initialApp, false);
    })();
  </script>
</body>
</html>
"""


class BookmarkHandler(BaseHTTPRequestHandler):
    db_path = DB_PATH
    share_url = ""

    def log_message(self, format, *args):
        sys.stdout.write(f"[{self.log_date_time_string()}] {self.client_address[0]} - {format % args}\n")
        sys.stdout.flush()

    def _send_json(self, status: int, data) -> None:
        body = json.dumps(data).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0"))
        if length <= 0:
            return {}
        raw = self.rfile.read(length)
        return json.loads(raw.decode("utf-8"))

    def _is_localhost(self) -> bool:
        return self.client_address[0] in ("127.0.0.1", "::1")

    def _annotate_existing(self, items: list) -> list:
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                existing = {
                    row["target"].strip().lower()
                    for row in conn.execute("SELECT target FROM bookmarks").fetchall()
                }
            finally:
                conn.close()
        for it in items:
            it["already_exists"] = it["target"].strip().lower() in existing
        return items

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/":
            body = UNIFIED_APP_PAGE.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        page_paths = {
            "/brainstorm": "Todo_Brainstorming_Mind_Map.html",
            "/planner": "Todo_Min_Time_Blocker_with_Reminders.html",
            "/bookmarks": None,
            "/Todo_Brainstorming_Mind_Map.html": "Todo_Brainstorming_Mind_Map.html",
            "/Todo_Min_Time_Blocker_with_Reminders.html": "Todo_Min_Time_Blocker_with_Reminders.html",
        }
        if parsed.path in page_paths:
            page_name = page_paths[parsed.path]
            if page_name is None:
                body = HTML_PAGE.encode("utf-8")
            else:
                page_path = os.path.join(APP_DIR, page_name)
                try:
                    with open(page_path, "r", encoding="utf-8") as page_file:
                        body = page_file.read().encode("utf-8")
                except OSError as exc:
                    self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"error": f"Could not load {page_name}: {exc}"})
                    return
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/info":
            self._send_json(
                HTTPStatus.OK,
                {
                    "share_url": self.share_url,
                    "hostname": socket.gethostname(),
                    "is_localhost": self._is_localhost(),
                },
            )
            return

        if parsed.path == "/api/import/browser-profiles":
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can inspect local browser profiles"})
                return
            profiles = discover_browser_profiles()
            self._send_json(
                HTTPStatus.OK,
                [
                    {
                        "browser": p["browser"],
                        "browser_label": p["browser_label"],
                        "profile": p["profile"],
                    }
                    for p in profiles
                ],
            )
            return

        if parsed.path == "/api/bookmarks":
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    rows = conn.execute(
                        "SELECT * FROM bookmarks ORDER BY pinned DESC, id DESC"
                    ).fetchall()
                    self._send_json(HTTPStatus.OK, [dict(r) for r in rows])
                finally:
                    conn.close()
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})

    def do_POST(self):
        parsed = urlparse(self.path)

        if parsed.path == "/api/import/preview-browser":
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can read local browser bookmarks"})
                return
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return

            browser = data.get("browser", "")
            profile = data.get("profile", "")
            matches = [
                p for p in discover_browser_profiles()
                if p["browser"] == browser and p["profile"] == profile
            ]
            if not matches:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Browser profile not found"})
                return
            try:
                with open(matches[0]["path"], "r", encoding="utf-8") as f:
                    raw = f.read()
                items = parse_chromium_bookmarks_json(raw, matches[0]["browser_label"])
                self._send_json(HTTPStatus.OK, {"items": self._annotate_existing(items)})
            except Exception as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return

        if parsed.path == "/api/import/preview-file":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            content = data.get("content") or ""
            filename = data.get("filename") or "Browser File"
            try:
                items = parse_bookmark_content(content, filename)
                self._send_json(HTTPStatus.OK, {"items": self._annotate_existing(items)})
            except Exception as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": f"Failed to parse bookmark file: {exc}"})
            return

        if parsed.path == "/api/import/confirm":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            if not data.get("approved"):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Explicit user approval is required"})
                return
            items = data.get("items") or []
            added_by = (data.get("added_by") or "Team").strip() or "Team"
            cat_override = (data.get("category_override") or "").strip()
            created_at = datetime.now(timezone.utc).isoformat()
            added_count = 0

            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    for it in items:
                        title = (it.get("title") or "").strip()
                        target = (it.get("target") or "").strip()
                        if not title or not target:
                            continue
                        btype = infer_bookmark_type(target, it.get("type", ""))
                        category = cat_override or (it.get("category") or "General").strip()
                        tags = (it.get("tags") or "").strip()
                        desc = (it.get("description") or "").strip()
                        conn.execute(
                            """
                            INSERT INTO bookmarks (title, target, type, category, tags, description, added_by, created_at)
                            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                            """,
                            (title, target, btype, category, tags, desc, added_by, created_at),
                        )
                        added_count += 1
                    conn.commit()
                finally:
                    conn.close()

            self._send_json(HTTPStatus.CREATED, {"added_count": added_count})
            return

        if parsed.path == "/api/bookmarks":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return

            title = (data.get("title") or "").strip()
            target = (data.get("target") or "").strip()
            if not title or not target:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "title and target are required"})
                return

            btype = infer_bookmark_type(target, data.get("type", ""))
            category = (data.get("category") or "General").strip()
            tags = (data.get("tags") or "").strip()
            description = (data.get("description") or "").strip()
            added_by = (data.get("added_by") or "Team").strip()
            pinned = 1 if data.get("pinned") else 0
            created_at = datetime.now(timezone.utc).isoformat()

            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO bookmarks (title, target, type, category, tags, description, added_by, pinned, created_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (title, target, btype, category, tags, description, added_by, pinned, created_at),
                    )
                    conn.commit()
                    row = conn.execute(
                        "SELECT * FROM bookmarks WHERE id = ?", (cur.lastrowid,)
                    ).fetchone()
                    self._send_json(HTTPStatus.CREATED, dict(row))
                finally:
                    conn.close()
            return

        m_pin = re.match(r"^/api/bookmarks/(\d+)/pin$", parsed.path)
        if m_pin:
            bm_id = int(m_pin.group(1))
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                data = {}
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    row = conn.execute("SELECT pinned FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                    if not row:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                        return
                    new_pinned = int(bool(data["pinned"])) if "pinned" in data else (0 if row["pinned"] else 1)
                    conn.execute("UPDATE bookmarks SET pinned = ? WHERE id = ?", (new_pinned, bm_id))
                    conn.commit()
                    updated = conn.execute("SELECT * FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                    self._send_json(HTTPStatus.OK, dict(updated))
                finally:
                    conn.close()
            return

        m = re.match(r"^/api/bookmarks/(\d+)/open$", parsed.path)
        if m:
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can open local paths"})
                return
            bm_id = int(m.group(1))
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    row = conn.execute("SELECT target FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                finally:
                    conn.close()
            if not row:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                return
            target = row["target"]
            try:
                if sys.platform == "win32":
                    os.startfile(target)  # noqa: S606
                else:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Local open is supported on Windows hosts"})
                    return
                self._send_json(HTTPStatus.OK, {"status": "opened"})
            except OSError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})

    def do_PUT(self):
        parsed = urlparse(self.path)
        m = re.match(r"^/api/bookmarks/(\d+)$", parsed.path)
        if not m:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})
            return

        bm_id = int(m.group(1))
        try:
            data = self._read_json()
        except json.JSONDecodeError:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
            return

        title = (data.get("title") or "").strip()
        target = (data.get("target") or "").strip()
        if not title or not target:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "title and target are required"})
            return

        btype = infer_bookmark_type(target, data.get("type", ""))
        category = (data.get("category") or "General").strip()
        tags = (data.get("tags") or "").strip()
        description = (data.get("description") or "").strip()
        added_by = (data.get("added_by") or "Team").strip()
        pinned_provided = "pinned" in data
        pinned_val = 1 if data.get("pinned") else 0

        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                if pinned_provided:
                    cur = conn.execute(
                        """
                        UPDATE bookmarks
                        SET title = ?, target = ?, type = ?, category = ?, tags = ?, description = ?, added_by = ?, pinned = ?
                        WHERE id = ?
                        """,
                        (title, target, btype, category, tags, description, added_by, pinned_val, bm_id),
                    )
                else:
                    cur = conn.execute(
                        """
                        UPDATE bookmarks
                        SET title = ?, target = ?, type = ?, category = ?, tags = ?, description = ?, added_by = ?
                        WHERE id = ?
                        """,
                        (title, target, btype, category, tags, description, added_by, bm_id),
                    )
                conn.commit()
                if cur.rowcount == 0:
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                    return
                row = conn.execute("SELECT * FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                self._send_json(HTTPStatus.OK, dict(row))
            finally:
                conn.close()

    def do_DELETE(self):
        parsed = urlparse(self.path)
        m = re.match(r"^/api/bookmarks/(\d+)$", parsed.path)
        if not m:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})
            return

        bm_id = int(m.group(1))
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                cur = conn.execute("DELETE FROM bookmarks WHERE id = ?", (bm_id,))
                conn.commit()
                if cur.rowcount == 0:
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                    return
                self._send_json(HTTPStatus.OK, {"deleted": bm_id})
            finally:
                conn.close()


def run_server(host: str = "0.0.0.0", port: int = 8080, open_browser: bool = True) -> None:
    init_db(DB_PATH)
    lan_ip = get_lan_ip()
    share_url = f"http://{lan_ip}:{port}"
    BookmarkHandler.share_url = share_url
    BookmarkHandler.db_path = DB_PATH

    server = ThreadingHTTPServer((host, port), BookmarkHandler)
    print("=" * 60)
    print("Task Studio is running!")
    print(f"  Local URL : http://localhost:{port}")
    print(f"  Team Link : {share_url}")
    print(f"  Hostname  : http://{socket.gethostname()}:{port}")
    print(f"  Database  : {DB_PATH}")
    print("=" * 60)
    print("Press Ctrl+C to stop.")

    if open_browser:
        threading.Timer(0.8, lambda: webbrowser.open(f"http://localhost:{port}")).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down TeamBookmarker...")
    finally:
        server.server_close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Unified self-hosted brainstorming, planner, and team bookmarks workspace")
    parser.add_argument("--host", default="0.0.0.0", help="Host interface to bind (default: 0.0.0.0)")
    parser.add_argument("--port", type=int, default=8080, help="Port to listen on (default: 8080)")
    parser.add_argument("--no-browser", action="store_true", help="Do not auto-open browser on startup")
    args = parser.parse_args()
    run_server(host=args.host, port=args.port, open_browser=not args.no_browser)
