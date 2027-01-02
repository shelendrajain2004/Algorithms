#!/usr/bin/env python3
"""
Task Studio - Unified Self-Hosted Brainstorming, Diagrams, Time-Blocking & Team Bookmarks
Single zero-dependency Python 3 web application with NO iframes and NO external CDN calls.

Features:
1. Single fast SPA combining Mind Map, Diagrams (drawing design), Time Planner (30-min granularity),
   and Team Bookmarks (shared via SQLite over LAN) in one unified interface.
2. Brainstorm ideas & create tasks in the Mind Map, finalize them, and send directly to the Time Planner
   (single or batch send) with instant shared state — no iframes or postMessage lag.
3. Time Planner schedules tasks & blocks at 30-min granularity with unrestricted durations from
   30 min up to 5 hours (plus custom minutes/hours with no artificial cap), reminders, chimes,
   world clocks, time zone converter, and CSV export.
4. Team Bookmarks supports MULTIPLE links, Windows folders, or file paths per bookmark item using
   a combo box (<select>) to add multiple entries, select any one, copy it, or open it.
5. Full-size inline box editing in both Diagrams (drawing design) and Mind Map — editors fill the
   full length and breadth of the box rather than a reduced input.
6. Resizable boxes in both Mind Map (ideas & tasks) and Diagrams via drag handles on the corner
   and exact Width / Height controls (+ Auto reset) in the Inspector.

Usage:
    python team_bookmarks.py
    python team_bookmarks.py --port 8080 --host 0.0.0.0
"""

import argparse
import csv
import hashlib
import hmac
import io
import json
import secrets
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
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

APP_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.abspath(os.environ.get("APP_DATA_DIR") or APP_DIR)
DB_PATH = os.path.join(DATA_DIR, "bookmarks.db")
CATALYST_DB_PATH = os.path.join(DATA_DIR, "catalysts.db")
MINDMAPS_DIR = os.path.join(DATA_DIR, "mindmaps")
DIAGRAMS_DIR = os.path.join(DATA_DIR, "diagrams")
SESSION_COOKIE_NAME = "ts_session"
DB_LOCK = threading.Lock()
CATALYST_DB_LOCK = threading.Lock()

MINDMAP_EXTS = (".md", ".markdown", ".txt")
DIAGRAM_EXTS = (".json", ".mmd")


def ensure_workspace_dirs() -> None:
    os.makedirs(MINDMAPS_DIR, exist_ok=True)
    os.makedirs(DIAGRAMS_DIR, exist_ok=True)


def safe_workspace_file(kind: str, name: str, loc: str = "folder"):
    if kind not in ("mindmap", "diagram"):
        return None
    raw = (name or "").strip()
    if not raw or "/" in raw or "\\" in raw or ".." in raw or os.path.basename(raw) != raw:
        return None
    exts = MINDMAP_EXTS if kind == "mindmap" else DIAGRAM_EXTS
    if not raw.lower().endswith(exts):
        return None
    base_dir = APP_DIR if loc == "root" else (MINDMAPS_DIR if kind == "mindmap" else DIAGRAMS_DIR)
    full = os.path.realpath(os.path.join(base_dir, raw))
    if os.path.dirname(full) != os.path.realpath(base_dir):
        return None
    return full


def list_workspace_files() -> dict:
    ensure_workspace_dirs()
    def scan(directory: str, exts: tuple, loc: str, skip_names: set):
        out = []
        if not os.path.isdir(directory):
            return out
        try:
            for fn in os.listdir(directory):
                if fn.lower() in skip_names:
                    continue
                if not fn.lower().endswith(exts):
                    continue
                fp = os.path.join(directory, fn)
                if not os.path.isfile(fp):
                    continue
                st = os.stat(fp)
                out.append({
                    "name": fn,
                    "loc": loc,
                    "size": st.st_size,
                    "mtime": int(st.st_mtime * 1000),
                })
        except OSError:
            pass
        return out

    mm = scan(MINDMAPS_DIR, MINDMAP_EXTS, "folder", set())
    mm_names = {x["name"].lower() for x in mm}
    for x in scan(APP_DIR, (".md", ".markdown"), "root", {"readme.md"}):
        if x["name"].lower() not in mm_names:
            mm.append(x)
    mm.sort(key=lambda x: (-x["mtime"], x["name"].lower()))

    dg = scan(DIAGRAMS_DIR, DIAGRAM_EXTS, "folder", set())
    dg_names = {x["name"].lower() for x in dg}
    for x in scan(APP_DIR, (".mmd",), "root", set()):
        if x["name"].lower() not in dg_names:
            dg.append(x)
    dg.sort(key=lambda x: (-x["mtime"], x["name"].lower()))

    return {"mindmaps": mm, "diagrams": dg}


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
    t = (target or "").strip()
    if re.match(r"^https?://", t, re.IGNORECASE):
        return "link"
    if t.startswith("\\\\") or re.match(r"^[A-Za-z]:\\", t):
        base = os.path.basename(t.rstrip("\\/"))
        if "." in base and not t.endswith("\\"):
            return "file"
        return "folder"
    return "link"


def normalize_targets(data: dict) -> list:
    """Normalize bookmark target(s) from either `targets` array or legacy `target`/`type` fields."""
    raw_targets = data.get("targets")
    result = []
    seen = set()
    if isinstance(raw_targets, list):
        for item in raw_targets:
            if isinstance(item, str):
                t = item.strip()
                if not t:
                    continue
                key = t.lower()
                if key in seen:
                    continue
                seen.add(key)
                result.append({
                    "target": t,
                    "type": infer_bookmark_type(t),
                    "label": "",
                })
            elif isinstance(item, dict):
                t = (item.get("target") or "").strip()
                if not t:
                    continue
                key = t.lower()
                if key in seen:
                    continue
                seen.add(key)
                result.append({
                    "target": t,
                    "type": infer_bookmark_type(t, item.get("type", "")),
                    "label": (item.get("label") or "").strip(),
                })
    if not result:
        single = (data.get("target") or "").strip()
        if single:
            result.append({
                "target": single,
                "type": infer_bookmark_type(single, data.get("type", "")),
                "label": "",
            })
    return result


def row_to_bookmark(row: sqlite3.Row) -> dict:
    """Convert a SQLite bookmark row into a JSON-ready dict including `targets` array."""
    d = dict(row)
    targets = []
    raw_json = d.get("targets_json") or ""
    if raw_json:
        try:
            parsed = json.loads(raw_json)
            if isinstance(parsed, list):
                targets = normalize_targets({"targets": parsed})
        except (json.JSONDecodeError, TypeError):
            targets = []
    if not targets and d.get("target"):
        targets = [{
            "target": d["target"],
            "type": infer_bookmark_type(d["target"], d.get("type", "")),
            "label": "",
        }]
    d["targets"] = targets
    d.pop("targets_json", None)
    if targets:
        d["target"] = targets[0]["target"]
        d["type"] = targets[0]["type"]
    return d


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
    """Initialize SQLite database with WAL mode and auto-migrate multi-target support."""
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
                    targets_json TEXT NOT NULL DEFAULT '[]',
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
            if "targets_json" not in cols:
                conn.execute(
                    "ALTER TABLE bookmarks ADD COLUMN targets_json TEXT NOT NULL DEFAULT '[]'"
                )
            # Backfill targets_json for legacy rows
            legacy_rows = conn.execute(
                "SELECT id, target, type FROM bookmarks WHERE targets_json IS NULL OR targets_json = '' OR targets_json = '[]'"
            ).fetchall()
            for row_id, target, btype in legacy_rows:
                if target:
                    tjson = json.dumps([{
                        "target": target,
                        "type": infer_bookmark_type(target, btype or ""),
                        "label": "",
                    }])
                    conn.execute(
                        "UPDATE bookmarks SET targets_json = ? WHERE id = ?",
                        (tjson, row_id),
                    )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS workspace_state (
                    key TEXT PRIMARY KEY,
                    value_json TEXT NOT NULL,
                    version INTEGER NOT NULL DEFAULT 1,
                    updated_at TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS sessions (
                    token_hash TEXT PRIMARY KEY,
                    created_at TEXT NOT NULL
                )
                """
            )
            conn.commit()
        finally:
            conn.close()


def get_catalyst_connection(db_path: str = CATALYST_DB_PATH) -> sqlite3.Connection:
    conn = sqlite3.connect(db_path)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA foreign_keys=ON")
    return conn


def _stamp_company_notes_date(notes_text: str, now_dt: datetime) -> str:
    raw = str(notes_text or "").replace("\r\n", "\n")
    if not raw.strip():
        return ""
    stamp = now_dt.strftime("%d %b %Y, %I:%M %p")
    stamp_line = f"> *Last updated: {stamp}*"
    pat = re.compile(r"^>\s*\*Last updated:.*\*\s*$", re.MULTILINE)
    if pat.search(raw):
        return pat.sub(stamp_line, raw, count=1)
    return f"{stamp_line}\n\n{raw.lstrip()}"


def _infer_checklist_category(title: str) -> str:
    t = title.lower()
    if any(k in t for k in ("ebitda", "margin", "gross margin", "opm", "gm")):
        return "Margin"
    if any(k in t for k in ("ocf", "cash flow", "fcf", "debt", "working capital", "nowc", "inventory")):
        return "Balance Sheet"
    if any(k in t for k in ("plant", "bed", "capacity", "utilization", "qualif", "commission", "capex", "facility", "trial")):
        return "Capacity"
    if any(k in t for k in ("fda", "usfda", "approval", "regulatory", "jv", "validation")):
        return "Regulatory"
    if any(k in t for k in ("growth", "revenue", "run-rate", "guidance", "demand", "arpp", "volume", "stabiliz")):
        return "Demand"
    return "Checklist"


def _extract_next_quarter_checkpoints(notes_text: str) -> list:
    raw = str(notes_text or "").replace("\r\n", "\n")
    lines = raw.split("\n")
    heading_pat = re.compile(r"^\s*(?:#{1,4}\s+|\*\*)?(.+?)\*?\*?\s*$")
    target_pat = re.compile(r"next[\s-]*quarter\s+checklist|what\s+to\s+watch\s+first", re.IGNORECASE)
    qtr_pat = re.compile(r"\b(Q[1-4]\s*FY\d{2}|H[12]\s*FY\d{2}|FY\d{2})\b", re.IGNORECASE)
    item_pat = re.compile(r"^\s*(?:[-*•]\s+(?:\[[ xX]\]\s+)?|\d+\.\s+)(.+?)\s*$")

    in_section = False
    section_qtr = "Next Qtr"
    items = []
    for line in lines:
        trimmed = line.strip()
        if not in_section:
            if not trimmed:
                continue
            is_heading = bool(re.match(r"^\s*#{1,4}\s+", line)) or bool(re.match(r"^\s*\*\*[^*]+\*\*\s*:?\s*$", trimmed))
            if is_heading and target_pat.search(trimmed):
                in_section = True
                qm = qtr_pat.search(trimmed)
                section_qtr = re.sub(r"\s+", " ", qm.group(1).upper()) if qm else "Next Qtr"
            continue

        if re.match(r"^\s*#{1,4}\s+", line) or re.match(r"^\s*---+\s*$", line):
            break
        if not trimmed:
            continue
        im = item_pat.match(line)
        if not im:
            if re.match(r"^\s*\*\*[^*]+\*\*\s*$", trimmed) and not target_pat.search(trimmed):
                break
            continue
        txt = im.group(1).strip()
        txt = re.sub(r"\*\*([^*]+)\*\*", r"\1", txt)
        txt = re.sub(r"\*([^*]+)\*", r"\1", txt)
        txt = re.sub(r"\s+", " ", txt).strip(" -:")
        if not txt or len(txt) < 3:
            continue
        qm = qtr_pat.search(txt)
        qtr = re.sub(r"\s+", " ", qm.group(1).upper()) if qm else section_qtr
        items.append({
            "target_quarter": qtr,
            "title": txt[:240],
            "category": _infer_checklist_category(txt),
        })
    return items


def _sync_checklist_to_catalysts(conn: sqlite3.Connection, cid: int, notes_text: str, now_iso: str) -> int:
    extracted = _extract_next_quarter_checkpoints(notes_text)
    if not extracted:
        return 0
    existing_rows = conn.execute("SELECT title FROM catalysts WHERE company_id = ?", (cid,)).fetchall()
    existing_norm = {re.sub(r"\s+", " ", (r["title"] or "").strip().lower()) for r in existing_rows}
    created = 0
    for it in extracted:
        norm = re.sub(r"\s+", " ", it["title"].strip().lower())
        if norm in existing_norm:
            continue
        conn.execute(
            """
            INSERT INTO catalysts (company_id, target_quarter, title, category, target_metric, actual_value, status, due_date, created_at, updated_at)
            VALUES (?, ?, ?, ?, '', '', 'Pending', '', ?, ?)
            """,
            (cid, it["target_quarter"], it["title"], it["category"], now_iso, now_iso),
        )
        existing_norm.add(norm)
        created += 1
    return created


def init_catalyst_db(db_path: str = CATALYST_DB_PATH) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(db_path)), exist_ok=True)
    with CATALYST_DB_LOCK:
        conn = get_catalyst_connection(db_path)
        try:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS companies (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    name TEXT NOT NULL,
                    ticker TEXT NOT NULL DEFAULT '',
                    sector TEXT NOT NULL DEFAULT '',
                    score INTEGER NOT NULL DEFAULT 0,
                    conviction TEXT NOT NULL DEFAULT 'High',
                    status TEXT NOT NULL DEFAULT 'On Track',
                    dated_catalysts TEXT NOT NULL DEFAULT '',
                    capacity_drivers TEXT NOT NULL DEFAULT '',
                    company_notes TEXT NOT NULL DEFAULT '',
                    notes_updated_at TEXT NOT NULL DEFAULT '',
                    scorecard_json TEXT NOT NULL DEFAULT '{}',
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                )
                """
            )
            _c_cols = [r["name"] for r in conn.execute("PRAGMA table_info(companies)").fetchall()]
            if "company_notes" not in _c_cols:
                conn.execute("ALTER TABLE companies ADD COLUMN company_notes TEXT NOT NULL DEFAULT ''")
            if "notes_updated_at" not in _c_cols:
                conn.execute("ALTER TABLE companies ADD COLUMN notes_updated_at TEXT NOT NULL DEFAULT ''")
            if "scorecard_json" not in _c_cols:
                conn.execute("ALTER TABLE companies ADD COLUMN scorecard_json TEXT NOT NULL DEFAULT '{}'")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS catalysts (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    company_id INTEGER NOT NULL,
                    target_quarter TEXT NOT NULL DEFAULT '',
                    title TEXT NOT NULL,
                    category TEXT NOT NULL DEFAULT 'Pipeline',
                    target_metric TEXT NOT NULL DEFAULT '',
                    actual_value TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL DEFAULT 'Pending',
                    due_date TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL,
                    FOREIGN KEY (company_id) REFERENCES companies(id) ON DELETE CASCADE
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS catalyst_updates (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    company_id INTEGER NOT NULL,
                    quarter TEXT NOT NULL DEFAULT '',
                    entry_date TEXT NOT NULL,
                    summary TEXT NOT NULL,
                    verdict TEXT NOT NULL DEFAULT 'On Track',
                    created_at TEXT NOT NULL,
                    FOREIGN KEY (company_id) REFERENCES companies(id) ON DELETE CASCADE
                )
                """
            )
            cnt = conn.execute("SELECT COUNT(*) FROM companies").fetchone()[0]
            if cnt == 0:
                now = datetime.now().isoformat(timespec="seconds")
                today = datetime.now().strftime("%Y-%m-%d")
                seed_companies = [
                    {
                        "name": "Laurus Labs",
                        "ticker": "LAURUSLABS",
                        "sector": "Pharma / CDMO",
                        "score": 91,
                        "conviction": "High",
                        "status": "On Track",
                        "dated_catalysts": "Small-molecule CDMO Q2 sales jumped +86% YoY to ₹875 Cr (H1: ₹1,710 Cr, +77% YoY); Affordable Medicines +15% YoY to ₹1,302 Cr. 125+ active CDMO projects with no significant customer concentration or near-term patent cliffs.",
                        "capacity_drivers": "Invested ₹864 Cr in H1 (₹470 Cr in Q2) toward ₹3,000 Cr FY27–FY28 capex plan. 500,000L Laurus Bio 4 facility qualifying in Q3 FY27 ahead of commercial supplies in Q1 FY28, KRKA JV validations in mid-2027, peptide commercial revenues by ~'29. Record Q2 revenue ₹2,206 Cr (+33.44% YoY), 63% GM, 34.5% EBITDA margin (+270 bps QoQ). Guidance: >60% GM, >30% EBITDA. H1 ROCE 22.5%, Net Debt/EBITDA 1.02x.",
                        "items": [
                            ("Q3 FY27", "On-schedule qualification of 500,000L Laurus Bio 4 plant", "Capex", "Qualify Q3 FY27"),
                            ("Q3 FY27", "Reversal of Q2 Sep-30 inventory build into positive H2 OCF", "Cash Flow", "Positive H2 OCF"),
                            ("Q3 FY27", "Sustain >30% EBITDA margin and >60% gross margin", "Margin", ">60% GM / >30% EBITDA"),
                            ("Q1 FY28", "Commercial supplies start from Laurus Bio 4", "Capex", "Commercial start"),
                            ("Mid-2027", "KRKA JV validations", "Pipeline", "Validation complete"),
                        ],
                        "update": ("Q2 FY27", "Record Q2 revenue ₹2,206 Cr (+33.44% YoY); CDMO ₹875 Cr (+86% YoY); EBITDA margin 34.5%; Net Debt/EBITDA 1.02x.", "Bullish"),
                    },
                    {
                        "name": "Mankind Pharma",
                        "ticker": "MANKIND",
                        "sector": "Pharma / Specialty",
                        "score": 88,
                        "conviction": "High",
                        "status": "On Track",
                        "dated_catalysts": "Q2 revenue +17% YoY to ₹4,338 Cr; domestic ex-consumer healthcare +15.9% YoY to ₹3,428 Cr; IQVIA secondary sales +15.7% YoY (1.1x IPM, 1.2x volume outperformance). BSV specialty subsidiary sustained >20% YoY growth for 2nd straight quarter.",
                        "capacity_drivers": "H1 capex ₹214 Cr (4.9% of revenue vs. 6%–7% FY27 guide). Q2 EBITDA ₹1,175 Cr (+27.2% YoY, 27.1% margin, +210 bps YoY: +90 bps GM, +40 bps lower R&D at 2.5% vs 3% guide, +80 bps operating leverage). Q2 PAT ₹716 Cr (+37.7% YoY). H1 OCF ₹1,819 Cr (+11.1% YoY); net debt ₹2,639 Cr (0.6x Net Debt/EBITDA), full repayment target by FY28.",
                        "items": [
                            ("Q3 FY27", "BSV specialty portfolio sustaining >20% YoY growth", "Pipeline", ">20% YoY"),
                            ("Q3 FY27", "Stabilize NOWC days below 51 days & OCF/EBITDA toward ~90%", "Cash Flow", "NOWC < 51d / ~90% OCF"),
                            ("Q3 FY27", "Net debt reduction below ₹2,639 Cr (0.6x)", "Debt", "< ₹2,639 Cr"),
                            ("FY28", "Full acquisition-debt repayment", "Debt", "Net Debt ≈ 0"),
                        ],
                        "update": ("Q2 FY27", "Q2 EBITDA +27.2% YoY at 27.1% margin; PAT +37.7% YoY to ₹716 Cr; H1 OCF ₹1,819 Cr; BSV >20% YoY.", "Bullish"),
                    },
                    {
                        "name": "Shaily Engineering Plastics",
                        "ticker": "SHAILY",
                        "sector": "MedTech / Precision Engineering",
                        "score": 87,
                        "conviction": "High",
                        "status": "On Track",
                        "dated_catalysts": "Q2 Healthcare revenue +78% YoY to ₹175 Cr (55% of revenue; H1 ₹318 Cr, +81% YoY) on GLP-1 pen-injector demand (10.4M devices in Q2 toward >36M FY guidance). Signed 2 new IP-led platform contracts, launched Toby Reusable GLP-1 auto-injector; Semiconductor Packaging trials Q3 FY27, commercial Q4 FY27.",
                        "capacity_drivers": "Machine utilization rose to 52.5% (vs. 47.8% YoY) with operating-leverage headroom + Abu Dhabi expansion. Record Q2 revenue ₹320 Cr (+24% YoY), GM 60% (+70 bps YoY), EBITDA crossed ₹100 Cr (₹102 Cr, 31.9% margin). ROCE 41.1%, ROE 29.7%, D/E 0.2x.",
                        "items": [
                            ("Q3 FY27", "Q3 Semiconductor Packaging trial production milestone", "Pipeline", "Trials started"),
                            ("Q3 FY27", "Healthcare device run-rate pacing above 36M annual guidance", "Guidance", ">36M annualized"),
                            ("Q3 FY27", "Sequential stabilization of Consumer segment (-14% YoY in Q2)", "Margin", "QoQ stabilization"),
                            ("Q4 FY27", "Commercial shipments for Semiconductor Packaging", "Pipeline", "Commercial ship"),
                        ],
                        "update": ("Q2 FY27", "Record ₹320 Cr revenue (+24% YoY); EBITDA ₹102 Cr (31.9%); Healthcare +78% YoY; 10.4M GLP-1 devices delivered.", "Bullish"),
                    },
                    {
                        "name": "Sai Life Sciences",
                        "ticker": "SAILIFE",
                        "sector": "CDMO / CRO",
                        "score": 86,
                        "conviction": "High",
                        "status": "On Track",
                        "dated_catalysts": "Q2 revenue +23% YoY (standalone ₹647.1 Cr, +18.36% QoQ); CDMO +20% YoY, CRO +28% YoY. 34 active NCE molecules (1 moved late-phase→commercial, 1 added late-phase) + integrated discovery programs with 2 large pharma customers.",
                        "capacity_drivers": "H1 capex ₹621 Cr toward ₹1,100–₹1,300 Cr FY27 plan. 220 kL small-molecule Bidar capacity ready for FY27 revenue. Q2 utilization 67% (CRO blocks 85%–90%). New Telangana site breaks ground Q4 FY27. Q2/H1 EBITDA margin held at 28%; stronger H2 FY27 expected with Middle East solvent cost pass-throughs.",
                        "items": [
                            ("Q3 FY27", "Commercial batch start & revenue from 220 kL Bidar block", "Capex", "Commercial batches"),
                            ("Q3 FY27", "CRO capacity expansion keeping pace with 85%–90% utilization", "Capex", "New CRO capacity"),
                            ("Q3 FY27", "H2 revenue acceleration holding ~28% EBITDA margin", "Margin", "~28% EBITDA"),
                            ("Q4 FY27", "New Telangana site groundbreaking", "Capex", "Groundbreaking"),
                        ],
                        "update": ("Q2 FY27", "Q2 rev +23% YoY (₹647.1 Cr standalone); EBITDA held 28%; 220 kL Bidar ready for FY27.", "On Track"),
                    },
                    {
                        "name": "Max Healthcare Institute",
                        "ticker": "MAXHEALTH",
                        "sector": "Healthcare / Hospitals",
                        "score": 85,
                        "conviction": "High",
                        "status": "On Track",
                        "dated_catalysts": "Q2 network gross revenue +20% YoY (+8% QoQ) to ₹3,219 Cr (H1 ₹6,200 Cr, +18% YoY). Occupied bed days +13% YoY, ARPP +8% YoY to ₹2.31 lakhs (institutional share trimmed 34%→29%).",
                        "capacity_drivers": "77% occupancy despite +14% YoY operational beds (6,200 total beds in H1, +20% YoY). Max Smart 260 new beds broke even in 3 months (140 beds remaining post-Diwali). ₹415 Cr approved for 209 brownfield beds (18–24m); 400 beds at Zirakpur/Mohali by Dec 2027. H1 op EBITDA ₹1,524 Cr (25.9%), FCF ₹897 Cr.",
                        "items": [
                            ("Q3 FY27", "Commission remaining 140 beds at Max Smart & ease Saket EBITDA drag", "Capex", "140 beds live"),
                            ("Q3 FY27", "Maintain ~77% network occupancy as brownfield beds scale", "Margin", "~77% occupancy"),
                            ("Q3 FY27", "ARPP growth above ₹2.31 lakhs with institutional share ≤29%", "Margin", "ARPP > ₹2.31L"),
                            ("Dec 2027", "400 beds at Zirakpur/Mohali commission", "Capex", "400 beds live"),
                        ],
                        "update": ("Q2 FY27", "Gross revenue ₹3,219 Cr (+20% YoY); 77% occupancy; ARPP ₹2.31L; H1 op EBITDA ₹1,524 Cr (25.9%).", "Bullish"),
                    },
                ]
                for c in seed_companies:
                    cur = conn.execute(
                        """
                        INSERT INTO companies (name, ticker, sector, score, conviction, status, dated_catalysts, capacity_drivers, created_at, updated_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (c["name"], c["ticker"], c["sector"], c["score"], c["conviction"], c["status"],
                         c["dated_catalysts"], c["capacity_drivers"], now, now),
                    )
                    cid = cur.lastrowid
                    for tq, title, cat, tmet in c["items"]:
                        conn.execute(
                            """
                            INSERT INTO catalysts (company_id, target_quarter, title, category, target_metric, actual_value, status, due_date, created_at, updated_at)
                            VALUES (?, ?, ?, ?, ?, '', 'Pending', '', ?, ?)
                            """,
                            (cid, tq, title, cat, tmet, now, now),
                        )
                    uq, usum, uverd = c["update"]
                    conn.execute(
                        """
                        INSERT INTO catalyst_updates (company_id, quarter, entry_date, summary, verdict, created_at)
                        VALUES (?, ?, ?, ?, ?, ?)
                        """,
                        (cid, uq, today, usum, uverd, now),
                    )
            conn.commit()
        finally:
            conn.close()


def fetch_catalysts_payload(db_path: str = CATALYST_DB_PATH) -> dict:
    with CATALYST_DB_LOCK:
        conn = get_catalyst_connection(db_path)
        try:
            companies = [dict(r) for r in conn.execute("SELECT * FROM companies ORDER BY score DESC, name ASC").fetchall()]
            items = [dict(r) for r in conn.execute("SELECT * FROM catalysts ORDER BY id ASC").fetchall()]
            updates = [dict(r) for r in conn.execute("SELECT * FROM catalyst_updates ORDER BY entry_date DESC, id DESC").fetchall()]
        finally:
            conn.close()
    items_by_co = {}
    for it in items:
        items_by_co.setdefault(it["company_id"], []).append(it)
    updates_by_co = {}
    for up in updates:
        updates_by_co.setdefault(up["company_id"], []).append(up)
    for c in companies:
        try:
            c["scorecard"] = json.loads(c.get("scorecard_json") or "{}")
            if not isinstance(c["scorecard"], dict):
                c["scorecard"] = {}
        except (TypeError, json.JSONDecodeError):
            c["scorecard"] = {}
        c["items"] = items_by_co.get(c["id"], [])
        c["updates"] = updates_by_co.get(c["id"], [])
    return {"db_path": db_path, "companies": companies}


def build_catalysts_export(db_path: str = CATALYST_DB_PATH, fmt: str = "json") -> tuple:
    """Return (content_bytes, content_type, filename) for catalyst portfolio export."""
    payload = fetch_catalysts_payload(db_path)
    companies = payload["companies"]
    stamp = datetime.now().strftime("%Y%m%d")
    fmt = (fmt or "json").lower().strip()
    if fmt == "csv":
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow([
            "Company", "Ticker", "Sector", "Score", "Conviction", "Company Status",
            "Quarter", "Category", "Checkpoint", "Target Metric", "Actual Value",
            "Checkpoint Status", "Due Date", "Updated At",
        ])
        for c in companies:
            items = c.get("items") or []
            if not items:
                writer.writerow([
                    c["name"], c["ticker"], c["sector"], c["score"], c["conviction"], c["status"],
                    "", "", "", "", "", "", "", c.get("updated_at", ""),
                ])
            for it in items:
                writer.writerow([
                    c["name"], c["ticker"], c["sector"], c["score"], c["conviction"], c["status"],
                    it.get("target_quarter", ""), it.get("category", ""), it.get("title", ""),
                    it.get("target_metric", ""), it.get("actual_value", ""), it.get("status", ""),
                    it.get("due_date", ""), it.get("updated_at", ""),
                ])
        return (
            buf.getvalue().encode("utf-8-sig"),
            "text/csv; charset=utf-8",
            f"catalysts-export-{stamp}.csv",
        )
    if fmt in ("md", "markdown"):
        lines = [
            f"# Inflection & Catalyst Portfolio Brief ({datetime.now().strftime('%d %b %Y')})",
            "",
        ]
        all_items = [it for c in companies for it in (c.get("items") or [])]
        verified = sum(1 for it in all_items if it.get("status") == "Verified")
        pending = sum(1 for it in all_items if it.get("status") == "Pending")
        delayed = sum(1 for it in all_items if it.get("status") == "Delayed")
        missed = sum(1 for it in all_items if it.get("status") == "Missed")
        lines.append(
            f"**Tracked:** {len(companies)} companies · **Checkpoints:** {len(all_items)} total "
            f"({verified} verified, {pending} pending, {delayed} delayed, {missed} missed)"
        )
        lines.extend(["", "| Company | Ticker | Score | Conviction | Status | Verified |", "| --- | --- | ---: | --- | --- | ---: |"])
        for c in companies:
            its = c.get("items") or []
            dn = sum(1 for i in its if i.get("status") == "Verified")
            lines.append(f"| {c['name']} | {c['ticker']} | {c['score']} | {c['conviction']} | {c['status']} | {dn}/{len(its)} |")
        for c in companies:
            lines.extend(["", f"## {c['name']} ({c['ticker'] or '—'}) — {c['score']}/100 · {c['status']}"])
            if c.get("sector"):
                lines.append(f"*Sector:* {c['sector']} · *Conviction:* {c['conviction']}")
            if c.get("dated_catalysts"):
                lines.extend(["", f"**Dated Catalysts:** {c['dated_catalysts']}"])
            if c.get("capacity_drivers"):
                lines.extend(["", f"**Capacity & Margin Drivers:** {c['capacity_drivers']}"])
            its = c.get("items") or []
            if its:
                lines.extend(["", "| Quarter | Category | Checkpoint | Target | Actual | Status | Due |", "| --- | --- | --- | --- | --- | --- | --- |"])
                for it in its:
                    lines.append(
                        f"| {it.get('target_quarter','')} | {it.get('category','')} | "
                        f"{str(it.get('title','')).replace('|', '/')} | {str(it.get('target_metric','')).replace('|', '/')} | "
                        f"{str(it.get('actual_value','')).replace('|', '/')} | {it.get('status','')} | {it.get('due_date','')} |"
                    )
            ups = c.get("updates") or []
            if ups:
                lines.extend(["", "**Recent Updates:**"])
                for u in ups[:5]:
                    lines.append(f"- **{u.get('quarter','')} ({u.get('entry_date','')}, {u.get('verdict','')})**: {u.get('summary','')}")
        return (
            "\n".join(lines).encode("utf-8"),
            "text/markdown; charset=utf-8",
            f"catalysts-brief-{stamp}.md",
        )
    out = {
        "exported_at": datetime.now().isoformat(timespec="seconds"),
        "version": 1,
        "companies": companies,
    }
    return (
        json.dumps(out, indent=2, ensure_ascii=False).encode("utf-8"),
        "application/json; charset=utf-8",
        f"catalysts-backup-{stamp}.json",
    )


def generate_qr_svg(text: str, scale: int = 6, border: int = 4) -> str:
    """Zero-dependency pure-Python ISO/IEC 18004 QR Code SVG generator (Byte mode, ECC-L, V1-V6)."""
    data = (text or "").encode("utf-8")
    # Version specs (ECC Level L): (version, total_codewords, ec_codewords_per_block, num_blocks, data_capacity_bytes, align_pos)
    specs = [
        (1, 26, 7, 1, 17, []),
        (2, 44, 10, 1, 32, [6, 18]),
        (3, 70, 15, 1, 53, [6, 22]),
        (4, 100, 20, 1, 78, [6, 26]),
        (5, 134, 26, 1, 106, [6, 30]),
        (6, 172, 18, 2, 134, [6, 34]),
    ]
    spec = None
    for s in specs:
        if len(data) <= s[4]:
            spec = s
            break
    if spec is None:
        # Truncate gracefully if absurdly long URL
        spec = specs[-1]
        data = data[: spec[4]]
    ver, total_cw, ec_cw, num_blocks, _, align_pos = spec
    data_cw_total = total_cw - ec_cw * num_blocks

    # GF(256) exp/log tables with primitive polynomial 0x11d
    exp_t = [0] * 512
    log_t = [0] * 256
    x = 1
    for i in range(255):
        exp_t[i] = x
        log_t[x] = i
        x <<= 1
        if x & 0x100:
            x ^= 0x11D
    for i in range(255, 512):
        exp_t[i] = exp_t[i - 255]

    def gf_mul(a: int, b: int) -> int:
        return 0 if a == 0 or b == 0 else exp_t[log_t[a] + log_t[b]]

    def rs_gen(degree: int) -> list:
        poly = [1]
        for i in range(degree):
            nxt = [0] * (len(poly) + 1)
            factor = exp_t[i]
            for j, coef in enumerate(poly):
                nxt[j] ^= coef
                nxt[j + 1] ^= gf_mul(coef, factor)
            poly = nxt
        return poly

    def rs_rem(msg: list, ec_len: int) -> list:
        gen = rs_gen(ec_len)
        rem = [0] * ec_len
        for b in msg:
            lead = b ^ rem[0]
            rem = rem[1:] + [0]
            if lead != 0:
                for i in range(ec_len):
                    rem[i] ^= gf_mul(gen[i + 1], lead)
        return rem

    # Bit stream: mode 0100 (Byte), 8-bit length, payload, terminator, pad bytes
    bits = []
    def push_bits(val: int, length: int) -> None:
        for i in range(length - 1, -1, -1):
            bits.append((val >> i) & 1)

    push_bits(0b0100, 4)
    push_bits(len(data), 8)
    for b in data:
        push_bits(b, 8)
    max_bits = data_cw_total * 8
    push_bits(0, min(4, max_bits - len(bits)))
    while len(bits) % 8 != 0:
        bits.append(0)
    codewords = [int("".join(str(b) for b in bits[i : i + 8]), 2) for i in range(0, len(bits), 8)]
    pad_seq = (0xEC, 0x11)
    pi = 0
    while len(codewords) < data_cw_total:
        codewords.append(pad_seq[pi & 1])
        pi += 1

    # Split into blocks and compute ECC
    block_size = data_cw_total // num_blocks
    data_blocks = [codewords[i * block_size : (i + 1) * block_size] for i in range(num_blocks)]
    ecc_blocks = [rs_rem(blk, ec_cw) for blk in data_blocks]
    interleaved = []
    for i in range(block_size):
        for blk in data_blocks:
            interleaved.append(blk[i])
    for i in range(ec_cw):
        for eblk in ecc_blocks:
            interleaved.append(eblk[i])

    # Build module matrix
    size = 17 + 4 * ver
    grid = [[None] * size for _ in range(size)]
    reserved = [[False] * size for _ in range(size)]

    def set_mod(r: int, c: int, val: int, res: bool = True) -> None:
        if 0 <= r < size and 0 <= c < size:
            grid[r][c] = 1 if val else 0
            if res:
                reserved[r][c] = True

    def place_finder(tr: int, tc: int) -> None:
        for dr in range(-1, 8):
            for dc in range(-1, 8):
                r, c = tr + dr, tc + dc
                if 0 <= r < size and 0 <= c < size:
                    in_outer = 0 <= dr <= 6 and 0 <= dc <= 6
                    if not in_outer:
                        set_mod(r, c, 0)
                    else:
                        dark = (dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4))
                        set_mod(r, c, 1 if dark else 0)

    place_finder(0, 0)
    place_finder(0, size - 7)
    place_finder(size - 7, 0)

    # Timing patterns
    for i in range(8, size - 8):
        v = 1 if i % 2 == 0 else 0
        set_mod(6, i, v)
        set_mod(i, 6, v)

    # Alignment patterns
    if align_pos:
        for ar in align_pos:
            for ac in align_pos:
                if reserved[ar][ac]:
                    continue
                for dr in range(-2, 3):
                    for dc in range(-2, 3):
                        dark = max(abs(dr), abs(dc)) in (0, 2)
                        set_mod(ar + dr, ac + dc, 1 if dark else 0)

    # Reserve format info + dark module
    for i in range(9):
        if i != 6:
            reserved[8][i] = True
            reserved[i][8] = True
    for i in range(8):
        reserved[8][size - 1 - i] = True
        reserved[size - 1 - i][8] = True
    set_mod(4 * ver + 9, 8, 1)

    # Place data bits (upward/downward zig-zag)
    data_bits = []
    for cw in interleaved:
        for i in range(7, -1, -1):
            data_bits.append((cw >> i) & 1)
    bit_idx = 0
    col = size - 1
    upward = True
    while col > 0:
        if col == 6:
            col -= 1
        rows = range(size - 1, -1, -1) if upward else range(size)
        for r in rows:
            for dc in (0, -1):
                c = col + dc
                if not reserved[r][c]:
                    grid[r][c] = data_bits[bit_idx] if bit_idx < len(data_bits) else 0
                    bit_idx += 1
        col -= 2
        upward = not upward

    # Format info helper (ECC level L = 01)
    def format_bits(mask: int) -> int:
        fmt_data = (0b01 << 3) | mask
        d = fmt_data << 10
        poly = 0b10100110111
        for i in range(14, 9, -1):
            if (d >> i) & 1:
                d ^= poly << (i - 10)
        return ((fmt_data << 10) | d) ^ 0b101010000010010

    def apply_mask_and_format(mask: int) -> list:
        m = [row[:] for row in grid]
        for r in range(size):
            for c in range(size):
                if not reserved[r][c]:
                    cond = (
                        ((r + c) % 2 == 0) if mask == 0 else
                        (r % 2 == 0) if mask == 1 else
                        (c % 3 == 0) if mask == 2 else
                        ((r + c) % 3 == 0) if mask == 3 else
                        (((r // 2) + (c // 3)) % 2 == 0) if mask == 4 else
                        (((r * c) % 2 + (r * c) % 3) == 0) if mask == 5 else
                        ((((r * c) % 2 + (r * c) % 3) % 2) == 0) if mask == 6 else
                        ((((r + c) % 2 + (r * c) % 3) % 2) == 0)
                    )
                    if cond:
                        m[r][c] ^= 1
        fb = format_bits(mask)
        # Place format bits around top-left finder
        coords1 = [
            (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 7), (8, 8),
            (7, 8), (5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 8),
        ]
        coords2 = [
            (size - 1, 8), (size - 2, 8), (size - 3, 8), (size - 4, 8),
            (size - 5, 8), (size - 6, 8), (size - 7, 8),
            (8, size - 8), (8, size - 7), (8, size - 6), (8, size - 5),
            (8, size - 4), (8, size - 3), (8, size - 2), (8, size - 1),
        ]
        for i in range(15):
            bit = (fb >> i) & 1
            r1, c1 = coords1[14 - i]
            m[r1][c1] = bit
            r2, c2 = coords2[14 - i]
            m[r2][c2] = bit
        return m

    def penalty(m: list) -> int:
        p = 0
        for r in range(size):
            run = 1
            for c in range(1, size):
                if m[r][c] == m[r][c - 1]:
                    run += 1
                else:
                    if run >= 5:
                        p += run - 2
                    run = 1
            if run >= 5:
                p += run - 2
        for c in range(size):
            run = 1
            for r in range(1, size):
                if m[r][c] == m[r - 1][c]:
                    run += 1
                else:
                    if run >= 5:
                        p += run - 2
                    run = 1
            if run >= 5:
                p += run - 2
        for r in range(size - 1):
            for c in range(size - 1):
                s = m[r][c] + m[r][c + 1] + m[r + 1][c] + m[r + 1][c + 1]
                if s in (0, 4):
                    p += 3
        dark = sum(sum(row) for row in m)
        p += abs(dark * 100 // (size * size) - 50) // 5 * 10
        return p

    best_mat = min((apply_mask_and_format(mk) for mk in range(8)), key=penalty)
    dim = (size + border * 2) * scale
    paths = []
    for r in range(size):
        for c in range(size):
            if best_mat[r][c]:
                px = (c + border) * scale
                py = (r + border) * scale
                paths.append(f"M{px},{py}h{scale}v{scale}h-{scale}z")
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {dim} {dim}" '
        f'width="{dim}" height="{dim}" shape-rendering="crispEdges">'
        f'<rect width="{dim}" height="{dim}" fill="#ffffff"/>'
        f'<path d="{"".join(paths)}" fill="#0f172a"/></svg>'
    )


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


def _make_app_icon_png(size: int) -> bytes:
    """Generate a crisp zero-dependency Task Studio PNG app icon using stdlib zlib/struct."""
    import struct, zlib

    w = h = size
    bg = (15, 23, 42)        # #0f172a
    accent = (15, 98, 254)   # #0f62fe
    teal = (45, 212, 191)    # #2dd4bf
    white = (248, 250, 252)  # #f8fafc
    rad = size * 0.22

    cx, cy = 0.50, 0.50
    nodes = [
        (0.28, 0.30, 0.085, teal),
        (0.72, 0.30, 0.085, accent),
        (0.28, 0.70, 0.085, accent),
        (0.72, 0.70, 0.085, teal),
        (cx, cy, 0.125, white),
    ]
    lines = [(0.28, 0.30, cx, cy), (0.72, 0.30, cx, cy), (0.28, 0.70, cx, cy), (0.72, 0.70, cx, cy)]
    line_half = 0.032

    def dist_to_seg(px, py, x1, y1, x2, y2):
        dx, dy = x2 - x1, y2 - y1
        t = ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy + 1e-12)
        t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
        return ((px - (x1 + t * dx)) ** 2 + (py - (y1 + t * dy)) ** 2) ** 0.5

    rows = bytearray()
    for y in range(h):
        rows.append(0)
        ny = (y + 0.5) / h
        for x in range(w):
            nx = (x + 0.5) / w
            qx = max(rad - x, x - (w - 1 - rad), 0.0)
            qy = max(rad - y, y - (h - 1 - rad), 0.0)
            if (qx * qx + qy * qy) > rad * rad:
                rows.extend((0, 0, 0, 0))
                continue
            r, g, b = bg
            r = min(255, int(r + (1.0 - ny) * 18))
            g = min(255, int(g + (1.0 - ny) * 28))
            b = min(255, int(b + (1.0 - ny) * 52))
            for x1, y1, x2, y2 in lines:
                if dist_to_seg(nx, ny, x1, y1, x2, y2) <= line_half:
                    r, g, b = (148, 163, 184)
                    break
            for px, py, pr, col in nodes:
                if (nx - px) ** 2 + (ny - py) ** 2 <= pr * pr:
                    r, g, b = col
            rows.extend((r, g, b, 255))

    def chunk(ctype: bytes, data: bytes) -> bytes:
        return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", zlib.crc32(ctype + data) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0)
    idat = zlib.compress(bytes(rows), 9)
    return b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr) + chunk(b"IDAT", idat) + chunk(b"IEND", b"")


PWA_ICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 192 192">
  <rect width="192" height="192" rx="42" fill="#0f172a"/>
  <g stroke="#94a3b8" stroke-width="10" stroke-linecap="round">
    <line x1="54" y1="58" x2="96" y2="96"/>
    <line x1="138" y1="58" x2="96" y2="96"/>
    <line x1="54" y1="134" x2="96" y2="96"/>
    <line x1="138" y1="134" x2="96" y2="96"/>
  </g>
  <circle cx="54" cy="58" r="16" fill="#2dd4bf"/>
  <circle cx="138" cy="58" r="16" fill="#0f62fe"/>
  <circle cx="54" cy="134" r="16" fill="#0f62fe"/>
  <circle cx="138" cy="134" r="16" fill="#2dd4bf"/>
  <circle cx="96" cy="96" r="24" fill="#f8fafc"/>
</svg>"""

PWA_MANIFEST_JSON = json.dumps({
    "id": "/",
    "name": "Task Studio",
    "short_name": "Task Studio",
    "description": "Mind Map, Flow Diagrams, 30-minute Time Planner, Focus Mode, Task Summary, Catalysts & Bookmarks",
    "start_url": "/#planner",
    "scope": "/",
    "display": "standalone",
    "display_override": ["standalone", "minimal-ui"],
    "orientation": "any",
    "categories": ["productivity", "finance"],
    "theme_color": "#0f172a",
    "background_color": "#f5f6f7",
    "icons": [
        {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
        {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "maskable"},
        {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"},
        {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "maskable"},
        {"src": "/icon.svg", "sizes": "any", "type": "image/svg+xml"},
    ],
    "shortcuts": [
        {"name": "Time Planner", "short_name": "Tasks", "url": "/#planner", "icons": [{"src": "/icon-192.png", "sizes": "192x192"}]},
        {"name": "Task Summary", "short_name": "Summary", "url": "/#summary", "icons": [{"src": "/icon-192.png", "sizes": "192x192"}]},
        {"name": "Catalyst Tracker", "short_name": "Catalysts", "url": "/#catalysts", "icons": [{"src": "/icon-192.png", "sizes": "192x192"}]},
        {"name": "Quick Capture", "short_name": "Quick Add", "url": "/#quick-add", "icons": [{"src": "/icon-192.png", "sizes": "192x192"}]},
    ],
}, indent=2)

PWA_SW_JS = """const CACHE_NAME = 'task-studio-shell-v3';
const SHELL_URLS = ['/', '/manifest.json', '/icon.svg', '/icon-192.png', '/icon-512.png'];

self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CACHE_NAME).then((cache) => cache.addAll(SHELL_URLS).catch(() => {})).then(() => self.skipWaiting())
  );
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys().then((keys) => Promise.all(keys.filter((k) => k !== CACHE_NAME).map((k) => caches.delete(k)))).then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', (event) => {
  const req = event.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.pathname.startsWith('/api/')) return;
  event.respondWith(
    fetch(req)
      .then((res) => {
        if (res && res.ok) {
          const clone = res.clone();
          caches.open(CACHE_NAME).then((cache) => cache.put(req, clone)).catch(() => {});
        }
        return res;
      })
      .catch(() => caches.match(req).then((hit) => hit || caches.match('/')))
  );
});
"""

_ICON_PNG_CACHE = {}

LOGIN_PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <meta name="theme-color" content="#0f172a" />
  <meta name="apple-mobile-web-app-capable" content="yes" />
  <meta name="mobile-web-app-capable" content="yes" />
  <link rel="manifest" href="/manifest.json" />
  <link rel="icon" type="image/svg+xml" href="/icon.svg" />
  <link rel="apple-touch-icon" href="/icon-192.png" />
  <title>Sign in — Task Studio</title>
  <style>
    *, *::before, *::after { box-sizing: border-box; }
    body {
      margin: 0;
      min-height: 100vh;
      min-height: 100dvh;
      display: grid;
      place-items: center;
      background: #0f172a;
      color: #f8fafc;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
      padding: 16px;
    }
    .card {
      width: 100%;
      max-width: 360px;
      background: #1e293b;
      border: 1px solid #334155;
      border-radius: 14px;
      padding: 28px 24px;
      box-shadow: 0 20px 50px rgba(0, 0, 0, 0.45);
    }
    .brand {
      display: flex;
      align-items: center;
      gap: 10px;
      margin-bottom: 6px;
    }
    .brand img { width: 32px; height: 32px; border-radius: 8px; }
    h1 { margin: 0; font-size: 1.25rem; font-weight: 700; }
    p { margin: 0 0 20px; font-size: 0.88rem; color: #94a3b8; }
    label { display: block; font-size: 0.8rem; font-weight: 600; color: #cbd5e1; margin-bottom: 6px; }
    input[type="password"] {
      width: 100%;
      padding: 11px 12px;
      border-radius: 8px;
      border: 1px solid #475569;
      background: #0f172a;
      color: #f8fafc;
      font-size: 1rem;
      outline: none;
    }
    input[type="password"]:focus { border-color: #3b82f6; box-shadow: 0 0 0 3px rgba(59, 130, 246, 0.25); }
    button {
      margin-top: 14px;
      width: 100%;
      padding: 11px 14px;
      border: none;
      border-radius: 8px;
      background: #0f62fe;
      color: #fff;
      font-size: 0.95rem;
      font-weight: 600;
      cursor: pointer;
    }
    button:hover { background: #0043ce; }
    button:disabled { opacity: 0.65; cursor: wait; }
    .err {
      margin-top: 12px;
      font-size: 0.82rem;
      color: #fca5a5;
      min-height: 1.2em;
    }
  </style>
</head>
<body>
  <form class="card" id="login-form">
    <div class="brand">
      <img src="/icon.svg" alt="Task Studio" />
      <h1>Task Studio</h1>
    </div>
    <p>Enter your workspace password to continue.</p>
    <label for="pw">Password</label>
    <input id="pw" type="password" autocomplete="current-password" autofocus required />
    <button type="submit" id="submit-btn">Sign in</button>
    <div class="err" id="err"></div>
  </form>
  <script>
    const form = document.getElementById('login-form');
    const pw = document.getElementById('pw');
    const err = document.getElementById('err');
    const btn = document.getElementById('submit-btn');
    form.addEventListener('submit', async (e) => {
      e.preventDefault();
      err.textContent = '';
      btn.disabled = true;
      try {
        const res = await fetch('/api/auth/login', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ password: pw.value })
        });
        const data = await res.json().catch(() => ({}));
        if (res.ok && data.ok) {
          location.replace('/');
          return;
        }
        err.textContent = data.error || 'Incorrect password.';
        pw.select();
      } catch (_) {
        err.textContent = 'Could not reach server. Please try again.';
      } finally {
        btn.disabled = false;
      }
    });
  </script>
</body>
</html>
"""

UNIFIED_APP_PAGE = r"""<!DOCTYPE html>
<html lang="en" data-theme="light">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover, interactive-widget=resizes-content" />
  <meta name="theme-color" id="meta-theme-color" content="#0f172a" />
  <meta name="format-detection" content="telephone=no" />
  <meta name="apple-mobile-web-app-capable" content="yes" />
  <meta name="mobile-web-app-capable" content="yes" />
  <meta name="application-name" content="Task Studio" />
  <meta name="apple-mobile-web-app-status-bar-style" content="black-translucent" />
  <meta name="apple-mobile-web-app-title" content="Task Studio" />
  <link rel="manifest" href="/manifest.json" />
  <link rel="icon" type="image/svg+xml" href="/icon.svg" />
  <link rel="apple-touch-icon" href="/icon-192.png" />
  <title>Task Studio — Mind Map, Diagrams, Planner &amp; Bookmarks</title>
  <style>
    /* =====================================================================
       Design System & Themes (Zero external fonts = instant load)
       ===================================================================== */
    :root, [data-theme="light"] {
      color-scheme: light;
      --bg: #f5f6f7;
      --surface: #ffffff;
      --surface-alt: #f4f5f6;
      --surface-hover: #eceff2;
      --border: #d8dde3;
      --border-subtle: #e6eaef;
      --border-strong: #9ca7b4;
      --text: #1b2229;
      --text-secondary: #4a5562;
      --muted: #687382;
      --accent: #0f62fe;
      --accent-hover: #0043ce;
      --accent-soft: rgba(15, 98, 254, 0.10);
      --accent-ring: rgba(15, 98, 254, 0.22);
      --on-accent: #ffffff;
      --green: #198038;
      --green-soft: rgba(25, 128, 56, 0.12);
      --amber: #9c6500;
      --amber-soft: rgba(180, 105, 14, 0.13);
      --purple: #6929c4;
      --purple-soft: rgba(105, 41, 196, 0.12);
      --red: #c5221f;
      --red-soft: rgba(197, 34, 31, 0.11);
      --teal: #005d5d;
      --teal-soft: rgba(0, 93, 93, 0.11);
      --header-bg: #162330;
      --header-text: #f4f7fa;
      --header-muted: #a9bac9;
      --shadow-sm: 0 1px 2px rgba(15, 23, 42, 0.05);
      --shadow-md: 0 6px 18px rgba(15, 23, 42, 0.10);
      --font-sans: 'Segoe UI', system-ui, -apple-system, BlinkMacSystemFont, Roboto, sans-serif;
      --font-mono: 'Cascadia Mono', Consolas, 'SFMono-Regular', ui-monospace, monospace;
      --data-1: #0f62fe;
      --data-2: #198038;
      --data-3: #b45309;
      --data-4: #6929c4;
    }

    [data-theme="warm"] {
      color-scheme: light;
      --bg: #faf7f2;
      --surface: #ffffff;
      --surface-alt: #f5efe6;
      --surface-hover: #ede4d7;
      --border: #e1d7c8;
      --border-subtle: #ede6da;
      --border-strong: #c2b39c;
      --text: #2a2420;
      --text-secondary: #594f47;
      --muted: #82766b;
      --accent: #c86428;
      --accent-hover: #a8501c;
      --accent-soft: rgba(200, 100, 40, 0.11);
      --accent-ring: rgba(200, 100, 40, 0.22);
      --on-accent: #ffffff;
      --header-bg: #2c2420;
      --header-text: #fbf8f3;
      --header-muted: #c7bbb0;
      --data-1: #3c5a6e;
      --data-2: #4f6b53;
      --data-3: #b45309;
      --data-4: #7c4d9c;
    }

    [data-theme="dark"] {
      color-scheme: dark;
      --bg: #0f1621;
      --surface: #182230;
      --surface-alt: #121a26;
      --surface-hover: #212e40;
      --border: #2c3b52;
      --border-subtle: #222f42;
      --border-strong: #475c7a;
      --text: #eef2f6;
      --text-secondary: #c4cedb;
      --muted: #8b9bb0;
      --accent: #4d9eff;
      --accent-hover: #2e84f0;
      --accent-soft: rgba(77, 158, 255, 0.16);
      --accent-ring: rgba(77, 158, 255, 0.28);
      --on-accent: #09131f;
      --green: #34d399;
      --green-soft: rgba(52, 211, 153, 0.15);
      --amber: #fbbf24;
      --amber-soft: rgba(251, 191, 36, 0.15);
      --purple: #b794f6;
      --purple-soft: rgba(183, 148, 246, 0.15);
      --red: #f87171;
      --red-soft: rgba(248, 113, 113, 0.15);
      --teal: #2dd4bf;
      --teal-soft: rgba(45, 212, 191, 0.15);
      --header-bg: #0b111a;
      --header-text: #eef2f6;
      --header-muted: #8b9bb0;
      --shadow-sm: 0 1px 3px rgba(0, 0, 0, 0.30);
      --shadow-md: 0 8px 24px rgba(0, 0, 0, 0.45);
      --data-1: #4d9eff;
      --data-2: #34d399;
      --data-3: #fbbf24;
      --data-4: #b794f6;
    }

    *, *::before, *::after { box-sizing: border-box; }
    html, body {
      margin: 0;
      padding: 0;
      height: 100%;
      font-family: var(--font-sans);
      background: var(--bg);
      color: var(--text);
      font-size: 14px;
      line-height: 1.45;
      -webkit-font-smoothing: antialiased;
    }
    button, input, select, textarea { font-family: inherit; font-size: inherit; color: inherit; }
    :focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
    [hidden] { display: none !important; }

    /* =====================================================================
       Top Unified Navigation Bar
       ===================================================================== */
    .app-shell {
      display: flex;
      flex-direction: column;
      min-height: 100vh;
    }
    .topbar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 10px 16px;
      padding: 8px 16px;
      background: var(--header-bg);
      color: var(--header-text);
      border-bottom: 1px solid rgba(255, 255, 255, 0.08);
      position: sticky;
      top: 0;
      z-index: 100;
    }
    .brand {
      display: flex;
      align-items: center;
      gap: 10px;
    }
    .brand-dot {
      width: 10px;
      height: 10px;
      border-radius: 50%;
      background: var(--accent);
      box-shadow: 0 0 0 3px rgba(77, 158, 255, 0.25);
    }
    .brand h1 {
      margin: 0;
      font-size: 1rem;
      font-weight: 700;
      letter-spacing: -0.02em;
    }
    .brand-sub {
      color: var(--header-muted);
      font-size: 0.78rem;
      display: none;
    }
    @media (min-width: 1120px) { .brand-sub { display: inline; } }

    .nav-tabs {
      display: flex;
      flex-wrap: wrap;
      gap: 4px;
      background: rgba(255, 255, 255, 0.07);
      padding: 3px;
      border-radius: 8px;
    }
    .nav-tab {
      border: 0;
      background: transparent;
      color: var(--header-muted);
      padding: 6px 13px;
      border-radius: 6px;
      font-size: 0.84rem;
      font-weight: 600;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      gap: 6px;
      transition: background 0.12s, color 0.12s;
      white-space: nowrap;
    }
    .nav-tab:hover { color: var(--header-text); background: rgba(255, 255, 255, 0.09); }
    .nav-tab.is-active {
      background: var(--accent);
      color: var(--on-accent);
    }
    .nav-count {
      font-size: 0.7rem;
      padding: 1px 6px;
      border-radius: 999px;
      background: rgba(255, 255, 255, 0.18);
      font-family: var(--font-mono);
    }
    .topbar-right {
      display: flex;
      align-items: center;
      gap: 8px;
      flex-wrap: wrap;
    }
    .top-btn {
      border: 1px solid rgba(255, 255, 255, 0.22);
      background: transparent;
      color: var(--header-text);
      padding: 5px 10px;
      border-radius: 6px;
      font-size: 0.78rem;
      font-weight: 600;
      cursor: pointer;
      white-space: nowrap;
    }
    .top-btn:hover { background: rgba(255, 255, 255, 0.12); }
    .sync-pill {
      display: inline-flex;
      align-items: center;
      gap: 6px;
      padding: 4px 10px;
      border-radius: 999px;
      font-size: 0.74rem;
      font-weight: 600;
      border: 1px solid rgba(255, 255, 255, 0.2);
      background: rgba(255, 255, 255, 0.08);
      color: var(--header-text);
      cursor: pointer;
      white-space: nowrap;
      font-family: var(--font-mono);
    }
    .sync-pill:hover { background: rgba(255, 255, 255, 0.16); }
    .sync-dot {
      width: 7px;
      height: 7px;
      border-radius: 50%;
      background: #94a3b8;
      display: inline-block;
    }
    .sync-pill[data-state="synced"] .sync-dot { background: #34d399; }
    .sync-pill[data-state="saving"] .sync-dot { background: #fbbf24; }
    .sync-pill[data-state="offline"] .sync-dot { background: #f87171; }
    .theme-sel {
      background: rgba(255, 255, 255, 0.1);
      color: var(--header-text);
      border: 1px solid rgba(255, 255, 255, 0.2);
      border-radius: 6px;
      padding: 5px 8px;
      font-size: 0.78rem;
      font-weight: 600;
      cursor: pointer;
    }
    .theme-sel option { background: var(--surface); color: var(--text); }

    /* =====================================================================
       Shared UI Primitives
       ===================================================================== */
    .view-pane {
      flex: 1;
      padding: 14px 16px 32px;
      max-width: 1520px;
      width: 100%;
      margin: 0 auto;
    }
    .panel {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      box-shadow: var(--shadow-sm);
    }
    .btn {
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 5px;
      padding: 6px 12px;
      min-height: 32px;
      border-radius: 7px;
      border: 1px solid var(--border);
      background: var(--surface);
      color: var(--text);
      font-size: 0.82rem;
      font-weight: 600;
      cursor: pointer;
      white-space: nowrap;
      transition: background 0.12s, border-color 0.12s;
      text-decoration: none;
    }
    .btn:hover:not(:disabled) { background: var(--surface-hover); border-color: var(--border-strong); }
    .btn:disabled { opacity: 0.45; cursor: not-allowed; }
    .btn-primary {
      background: var(--accent);
      border-color: var(--accent);
      color: var(--on-accent);
    }
    .btn-primary:hover:not(:disabled) { background: var(--accent-hover); border-color: var(--accent-hover); }
    .btn-success {
      background: var(--green);
      border-color: var(--green);
      color: #ffffff;
    }
    .btn-success:hover:not(:disabled) { filter: brightness(0.92); }
    .btn-danger { color: var(--red); border-color: var(--border); background: transparent; }
    .btn-danger:hover:not(:disabled) { background: var(--red-soft); border-color: var(--red); }
    .btn-sm { padding: 4px 9px; min-height: 28px; font-size: 0.76rem; border-radius: 6px; }
    .btn-xs { padding: 2px 7px; min-height: 24px; font-size: 0.72rem; border-radius: 5px; }

    .input, .select, .textarea {
      width: 100%;
      background: var(--bg);
      color: var(--text);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 6px 10px;
      font-size: 0.86rem;
    }
    .input, .select { min-height: 34px; }
    .textarea { resize: vertical; line-height: 1.4; }
    .input:focus, .select:focus, .textarea:focus {
      outline: none;
      border-color: var(--accent);
      box-shadow: 0 0 0 2px var(--accent-ring);
    }
    .field { display: grid; gap: 3px; }
    .field-label {
      font-size: 0.72rem;
      font-weight: 600;
      color: var(--muted);
      text-transform: uppercase;
      letter-spacing: 0.04em;
    }
    .row-2 { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px; }
    .row-3 { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; }
    .pill {
      display: inline-flex;
      align-items: center;
      gap: 4px;
      font-size: 0.7rem;
      font-weight: 600;
      padding: 2px 7px;
      border-radius: 999px;
      background: var(--surface-alt);
      color: var(--text-secondary);
      white-space: nowrap;
    }
    .pill-blue { background: var(--accent-soft); color: var(--accent); }
    .pill-green { background: var(--green-soft); color: var(--green); }
    .pill-amber { background: var(--amber-soft); color: var(--amber); }
    .pill-purple { background: var(--purple-soft); color: var(--purple); }
    .pill-red { background: var(--red-soft); color: var(--red); }
    .kbd {
      font-family: var(--font-mono);
      font-size: 0.68rem;
      padding: 1px 4px;
      border-radius: 4px;
      background: var(--surface-alt);
      border: 1px solid var(--border);
      color: var(--muted);
    }
    .btn-primary .kbd { background: rgba(255,255,255,0.2); border-color: transparent; color: #fff; }
    .segmented {
      display: inline-flex;
      background: var(--surface-alt);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 2px;
      gap: 2px;
    }
    .seg-btn {
      border: 0;
      background: transparent;
      color: var(--muted);
      padding: 4px 10px;
      border-radius: 5px;
      font-size: 0.78rem;
      font-weight: 600;
      cursor: pointer;
      white-space: nowrap;
    }
    .seg-btn:hover { color: var(--text); }
    .seg-btn.is-active { background: var(--accent); color: var(--on-accent); }

    .toast {
      position: fixed;
      bottom: 20px;
      right: 20px;
      background: var(--header-bg);
      color: var(--header-text);
      padding: 10px 16px;
      border-radius: 8px;
      font-weight: 600;
      font-size: 0.84rem;
      box-shadow: var(--shadow-md);
      z-index: 9999;
      display: none;
      max-width: 380px;
    }
    .toast.show { display: block; }

    /* Custom Right-Click Context Menu */
    .ctx-menu {
      position: fixed;
      z-index: 10000;
      min-width: 195px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 9px;
      padding: 5px;
      box-shadow: var(--shadow-md);
      display: none;
      flex-direction: column;
      gap: 1px;
    }
    .ctx-menu.show { display: flex; }
    .ctx-menu button {
      border: 0;
      background: transparent;
      color: var(--text);
      text-align: left;
      padding: 6px 10px;
      border-radius: 6px;
      font-size: 0.81rem;
      font-weight: 500;
      cursor: pointer;
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 12px;
      white-space: nowrap;
    }
    .ctx-menu button:hover:not(:disabled) { background: var(--accent-soft); color: var(--accent); }
    .ctx-menu button.ctx-danger { color: var(--red); }
    .ctx-menu button.ctx-danger:hover:not(:disabled) { background: var(--red-soft); color: var(--red); }
    .ctx-menu button:disabled { opacity: 0.4; cursor: not-allowed; }
    .ctx-sep { height: 1px; background: var(--border-subtle); margin: 3px 4px; }
    .ctx-label { font-size: 0.68rem; font-weight: 700; color: var(--muted); text-transform: uppercase; padding: 4px 10px 2px; letter-spacing: 0.04em; }

    /* World clock AM/PM formatting */
    .wc-card .wc-ampm { font-size: 0.72rem; font-weight: 700; color: var(--accent); margin-left: 3px; }
    .wc-card .wc-date { display: block; font-size: 0.72rem; color: var(--text-secondary); margin-top: 2px; }
    .wc-card .wc-meta { display: flex; justify-content: space-between; align-items: center; gap: 4px; }

    /* =====================================================================
       VIEW 5: Batch Tracker (24h Clock Timeline + Delay/Issue/Metrics)
       ===================================================================== */
    .bt-kpis {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
      gap: 10px;
      margin-bottom: 12px;
    }
    .bt-kpi {
      background: var(--surface);
      border: 1px solid var(--border);
      border-left: 3px solid var(--accent);
      border-radius: 10px;
      padding: 10px 14px;
    }
    .bt-kpi.kpi-green { border-left-color: var(--green); }
    .bt-kpi.kpi-amber { border-left-color: var(--amber); }
    .bt-kpi.kpi-red { border-left-color: var(--red); }
    .bt-kpi strong { display: block; font-size: 1.3rem; font-family: var(--font-mono); }
    .bt-kpi span { font-size: 0.72rem; color: var(--muted); }

    .bt-timeline-panel {
      padding: 12px 14px;
      margin-bottom: 12px;
      display: grid;
      gap: 8px;
    }
    .bt-axis {
      display: grid;
      grid-template-columns: 165px 1fr;
      gap: 10px;
      font-size: 0.68rem;
      font-family: var(--font-mono);
      color: var(--muted);
      align-items: center;
    }
    .bt-axis-ticks {
      display: flex;
      justify-content: space-between;
      padding: 0 2px;
    }
    .bt-track-row {
      display: grid;
      grid-template-columns: 165px 1fr;
      gap: 10px;
      align-items: center;
      min-height: 28px;
    }
    .bt-track-name {
      font-size: 0.78rem;
      font-weight: 600;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }
    .bt-track-bar-bg {
      position: relative;
      height: 22px;
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      border-radius: 5px;
      overflow: hidden;
    }
    .bt-bar {
      position: absolute;
      top: 2px;
      bottom: 2px;
      border-radius: 4px;
      font-size: 0.66rem;
      font-weight: 700;
      color: #fff;
      display: flex;
      align-items: center;
      padding: 0 6px;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
      cursor: pointer;
    }
    .bt-bar-scheduled { background: #64748b; }
    .bt-bar-running { background: var(--accent); }
    .bt-bar-completed { background: var(--green); }
    .bt-bar-delayed { background: var(--amber); }
    .bt-bar-issue { background: var(--red); }
    .bt-now-line {
      position: absolute;
      top: 0;
      bottom: 0;
      width: 2px;
      background: var(--red);
      z-index: 5;
      pointer-events: none;
    }
    .bt-list { display: grid; gap: 8px; }
    .bt-card {
      background: var(--surface);
      border: 1px solid var(--border);
      border-left: 4px solid var(--border-strong);
      border-radius: 10px;
      padding: 12px 14px;
      display: grid;
      gap: 8px;
      box-shadow: var(--shadow-sm);
    }
    .bt-card.st-running { border-left-color: var(--accent); }
    .bt-card.st-completed { border-left-color: var(--green); }
    .bt-card.st-delayed { border-left-color: var(--amber); }
    .bt-card.st-issue { border-left-color: var(--red); }
    .bt-card-pinned { background: linear-gradient(0deg, var(--amber-soft), var(--amber-soft)), var(--surface); }
    .bt-card-head { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 8px; }
    .bt-metrics { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; font-family: var(--font-mono); font-size: 0.75rem; }
    .pl-log-list { display: grid; gap: 8px; max-height: 280px; overflow-y: auto; }
    .pl-log-item {
      border: 1px solid var(--border);
      border-left: 3px solid var(--accent);
      border-radius: 8px;
      padding: 9px 11px;
      background: var(--bg);
      display: grid;
      gap: 4px;
      font-size: 0.82rem;
    }
    .pl-log-item-head { display: flex; justify-content: space-between; align-items: center; gap: 6px; flex-wrap: wrap; }
    .pl-log-next { font-size: 0.78rem; color: var(--text-secondary); background: var(--surface-alt); border-radius: 5px; padding: 4px 7px; }
    .pl-todo-latest { font-size: 0.74rem; color: var(--text-secondary); background: var(--surface-alt); border-left: 2px solid var(--accent); padding: 4px 7px; border-radius: 4px; }
    .bt-issue-box {
      background: var(--red-soft);
      border: 1px solid rgba(197, 34, 31, 0.25);
      border-radius: 6px;
      padding: 6px 9px;
      font-size: 0.78rem;
      color: var(--red);
    }

    /* =====================================================================
       VIEW 1: Mind Map (Brainstorming & Task Creation)
       ===================================================================== */
    .mm-layout {
      display: grid;
      grid-template-columns: 220px minmax(0, 1fr) 330px;
      gap: 12px;
      align-items: start;
    }
    @media (max-width: 1180px) { .mm-layout { grid-template-columns: 1fr; } }
    .files-panel {
      display: flex;
      flex-direction: column;
      overflow: hidden;
      max-height: calc(100vh - 105px);
    }
    .files-head {
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 6px;
      padding: 10px 12px;
      border-bottom: 1px solid var(--border-subtle);
      background: var(--surface);
    }
    .files-body {
      padding: 8px;
      display: grid;
      gap: 12px;
      overflow-y: auto;
    }
    .files-sec { display: grid; gap: 5px; }
    .files-sec-head {
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 4px;
      padding: 0 2px;
    }
    .files-sec-title {
      font-size: 0.72rem;
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.04em;
      color: var(--muted);
    }
    .files-list { display: grid; gap: 3px; }
    .file-row {
      display: flex;
      align-items: center;
      gap: 4px;
      padding: 5px 6px;
      border-radius: 6px;
      border: 1px solid transparent;
      background: transparent;
      cursor: pointer;
      min-width: 0;
      transition: background 0.1s, border-color 0.1s;
    }
    .file-row:hover { background: var(--surface-hover); border-color: var(--border-subtle); }
    .file-row.is-active { background: var(--accent-soft); border-color: var(--accent); color: var(--accent); }
    .file-row-name {
      flex: 1;
      min-width: 0;
      font-size: 0.78rem;
      font-weight: 600;
      white-space: nowrap;
      overflow: hidden;
      text-overflow: ellipsis;
    }
    .file-row-badge {
      font-size: 0.62rem;
      font-family: var(--font-mono);
      color: var(--muted);
      flex-shrink: 0;
    }
    .file-row-del {
      border: 0;
      background: transparent;
      color: var(--muted);
      font-size: 0.86rem;
      line-height: 1;
      cursor: pointer;
      padding: 1px 4px;
      border-radius: 4px;
      opacity: 0;
      flex-shrink: 0;
    }
    .file-row:hover .file-row-del { opacity: 1; }
    .file-row-del:hover { background: var(--red-soft); color: var(--red); }
    .files-empty { font-size: 0.74rem; color: var(--muted); padding: 6px 4px; }
    .mm-canvas-panel { display: flex; flex-direction: column; overflow: hidden; }
    .mm-toolbar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 8px 12px;
      border-bottom: 1px solid var(--border-subtle);
      background: var(--surface);
    }
    .mm-toolbar-group { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }
    .mm-viewport {
      position: relative;
      height: calc(100vh - 155px);
      min-height: 520px;
      background-color: var(--bg);
      background-image: radial-gradient(var(--border) 1px, transparent 1px);
      background-size: 22px 22px;
      overflow: hidden;
      cursor: grab;
      user-select: none;
      touch-action: none;
    }
    .mm-viewport:active { cursor: grabbing; }
    .mm-stage { position: absolute; top: 0; left: 0; transform-origin: 0 0; }
    .mm-edges { position: absolute; top: 0; left: 0; overflow: visible; pointer-events: none; }
    .edge-path { fill: none; stroke-width: 2; stroke-linecap: round; }
    .edge-path.dimmed { opacity: 0.2; }
    .edge-b0 { stroke: var(--data-1); }
    .edge-b1 { stroke: var(--data-2); }
    .edge-b2 { stroke: var(--data-3); }
    .edge-b3 { stroke: var(--data-4); }
    .mm-nodes { position: absolute; top: 0; left: 0; }

    .mm-node {
      position: absolute;
      display: flex;
      flex-direction: column;
      justify-content: center;
      background: var(--surface);
      border: 1.5px solid var(--border);
      border-radius: 8px;
      padding: 7px 10px;
      cursor: pointer;
      box-shadow: var(--shadow-sm);
      transition: border-color 0.1s, background 0.1s;
    }
    .mm-node:hover { border-color: var(--border-strong); }
    .mm-node.is-selected {
      border-color: var(--accent);
      box-shadow: 0 0 0 2px var(--accent-ring);
      z-index: 10;
    }
    .mm-node.is-drop-target {
      outline: 2px dashed var(--green);
      outline-offset: 2px;
      background: var(--green-soft);
    }
    .mm-node.is-dimmed { opacity: 0.25; }
    .mm-node.is-search-match { outline: 2px solid var(--amber); outline-offset: 2px; }
    .mm-node.depth-0 {
      background: var(--accent);
      border-color: var(--accent);
      color: var(--on-accent);
      border-radius: 10px;
    }
    .mm-node.depth-0.is-selected { outline: 2px solid var(--text); outline-offset: 2px; }
    .mm-node.depth-1.b0 { border-left: 4px solid var(--data-1); }
    .mm-node.depth-1.b1 { border-left: 4px solid var(--data-2); }
    .mm-node.depth-1.b2 { border-left: 4px solid var(--data-3); }
    .mm-node.depth-1.b3 { border-left: 4px solid var(--data-4); }

    .mm-node-inner {
      display: flex;
      align-items: center;
      gap: 6px;
      width: 100%;
      height: 100%;
      min-height: 22px;
    }
    .mm-node-title {
      flex: 1;
      min-width: 0;
      font-weight: 600;
      font-size: 0.87rem;
      line-height: 1.3;
      word-break: break-word;
      overflow-wrap: anywhere;
    }
    .depth-0 .mm-node-title { font-size: 1rem; font-weight: 700; }
    .mm-node.is-done { background: var(--green-soft); border-color: var(--green); border-left-width: 4px; }
    .mm-node.is-done .mm-node-title { text-decoration: none; color: var(--text); opacity: 0.92; }

    /* Full-box inline editor in Mind Map */
    .mm-node.is-editing { padding: 0; overflow: hidden; }
    .mm-node-editor {
      width: 100%;
      height: 100%;
      min-height: 36px;
      border: 0;
      border-radius: 7px;
      padding: 7px 10px;
      background: var(--surface);
      color: var(--text);
      font-family: inherit;
      font-size: 0.88rem;
      font-weight: 600;
      line-height: 1.3;
      resize: none;
      outline: 2px solid var(--accent);
      outline-offset: -2px;
    }

    .mm-check {
      width: 16px;
      height: 16px;
      border-radius: 4px;
      border: 1.5px solid var(--border-strong);
      background: var(--surface);
      color: #fff;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      font-size: 11px;
      font-weight: 700;
      cursor: pointer;
      flex-shrink: 0;
      padding: 0;
    }
    .mm-check.is-done { background: var(--green); border-color: var(--green); }
    .mm-node-badges {
      display: flex;
      flex-wrap: wrap;
      gap: 4px;
      margin-top: 3px;
      align-items: center;
    }
    .mm-node-badges:empty { display: none; }
    .mm-badge-notes {
      background: var(--accent-soft);
      color: var(--accent);
      border: 1px solid color-mix(in srgb, var(--accent) 30%, transparent);
      cursor: pointer;
    }
    .mm-badge-notes:hover { filter: brightness(0.95); }
    #mm-notes-modal {
      width: min(660px, 92vw);
      height: min(460px, 78vh);
      min-width: 340px;
      min-height: 260px;
      max-width: 96vw;
      max-height: 92vh;
      resize: both;
      overflow: hidden;
      padding: 16px 18px;
      box-sizing: border-box;
    }
    #mm-notes-modal[open] {
      display: flex;
      flex-direction: column;
      gap: 10px;
    }
    #mm-notes-grid {
      flex: 1;
      min-height: 0;
      display: grid;
      grid-template-columns: 1fr;
      gap: 10px;
    }
    #mm-notes-grid.mode-split { grid-template-columns: 1fr 1fr; }
    #mm-notes-grid.mode-edit #mm-notes-preview-wrap { display: none; }
    #mm-notes-grid.mode-preview #mm-notes-editor-wrap { display: none; }
    #mm-notes-editor-wrap { display: flex; flex-direction: column; min-height: 0; }
    #mm-notes-input {
      flex: 1;
      min-height: 120px;
      height: 100%;
      width: 100%;
      resize: none;
      font-family: var(--font-mono);
      font-size: 0.82rem;
      line-height: 1.5;
    }
    #mm-notes-preview-wrap {
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 12px 14px;
      background: var(--bg);
      overflow-y: auto;
      min-height: 0;
    }
    @media (max-width: 720px) {
      #mm-notes-modal { width: 95vw; height: 76vh; resize: none; }
      #mm-notes-grid.mode-split { grid-template-columns: 1fr; }
    }

    .mm-badge {
      font-size: 0.63rem;
      font-weight: 700;
      padding: 1px 5px;
      border-radius: 999px;
      font-family: var(--font-mono);
    }
    .mm-badge-rollup { background: var(--surface-alt); color: var(--text-secondary); }
    .depth-0 .mm-badge-rollup { background: rgba(255,255,255,0.22); color: #fff; }
    .mm-badge-final { background: var(--amber-soft); color: var(--amber); }
    .mm-badge-sent { background: var(--green-soft); color: var(--green); }
    .prio-dot { width: 7px; height: 7px; border-radius: 50%; flex-shrink: 0; }
    .prio-high { background: var(--red); }
    .prio-medium { background: var(--amber); }
    .prio-low { background: var(--accent); }
    .collapse-btn {
      width: 18px;
      height: 18px;
      border-radius: 50%;
      border: 1px solid var(--border);
      background: var(--surface-alt);
      color: var(--text-secondary);
      font-size: 0.68rem;
      font-weight: 700;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      cursor: pointer;
      flex-shrink: 0;
      padding: 0;
    }

    /* Corner resize handle shared by Mind Map & Diagram nodes */
    .resize-handle {
      position: absolute;
      right: -2px;
      bottom: -2px;
      width: 14px;
      height: 14px;
      cursor: nwse-resize;
      z-index: 25;
      border-radius: 0 0 6px 0;
      opacity: 0;
      transition: opacity 0.12s;
      background:
        linear-gradient(135deg, transparent 45%, var(--accent) 45%, var(--accent) 58%, transparent 58%, transparent 72%, var(--accent) 72%, var(--accent) 85%, transparent 85%);
    }
    .resize-handle {
      touch-action: none;
    }
    .mm-node:hover .resize-handle,
    .mm-node.is-selected .resize-handle,
    .dg-node:hover .resize-handle,
    .dg-node.is-selected .resize-handle {
      opacity: 1;
    }
    .files-mobile-toggle { display: none; }
    .files-close-btn { display: none; }
    .files-backdrop {
      display: none;
      position: fixed;
      inset: 0;
      background: rgba(15, 23, 42, 0.48);
      z-index: 90;
    }
    .files-backdrop.is-open { display: block; }
    @media (pointer: coarse) {
      .resize-handle {
        width: 28px;
        height: 28px;
        right: -4px;
        bottom: -4px;
        opacity: 0.85;
      }
      .mm-node.is-selected .resize-handle,
      .dg-node.is-selected .resize-handle {
        opacity: 1;
      }
      .mm-viewport { touch-action: none; }
    }
    @media (max-width: 768px) {
      .topbar {
        padding: 8px 10px;
        padding-top: max(8px, env(safe-area-inset-top));
        gap: 8px;
      }
      .nav-tabs {
        overflow-x: auto;
        -webkit-overflow-scrolling: touch;
        max-width: 100%;
        flex-wrap: nowrap;
        scrollbar-width: none;
      }
      .nav-tabs::-webkit-scrollbar { display: none; }
      .nav-tab { padding: 6px 10px; font-size: 0.78rem; white-space: nowrap; }
      .view-pane { padding: 8px; padding-bottom: max(12px, env(safe-area-inset-bottom)); }
      .mm-layout, .dg-grid, .pl-grid { grid-template-columns: 1fr !important; }
      .mm-viewport { min-height: 56vh; height: 56vh; touch-action: none; }
      .dg-canvas-scroll { -webkit-overflow-scrolling: touch; max-height: 60vh; }
      .files-mobile-toggle { display: inline-flex; }
      .files-close-btn { display: inline-flex; }
      .files-panel {
        position: fixed;
        top: 0;
        left: 0;
        bottom: 0;
        width: min(300px, 84vw);
        max-height: 100vh;
        height: 100dvh;
        border-radius: 0 12px 12px 0;
        z-index: 100;
        transform: translateX(-105%);
        transition: transform 0.22s ease;
        box-shadow: 0 12px 36px rgba(0, 0, 0, 0.35);
      }
      .files-panel.is-open { transform: translateX(0); }
      .bt-kpis { grid-template-columns: repeat(2, minmax(0, 1fr)); }
      .bt-axis, .bt-track-row {
        grid-template-columns: 1fr;
        gap: 4px;
      }
      .bt-card, .bt-card-head, .bt-metrics {
        flex-direction: column;
        align-items: stretch;
      }
      .pl-slot-row, .pl-todo-card {
        flex-direction: column;
        align-items: stretch;
      }
      .row-2, .row-3 { grid-template-columns: 1fr; }
      .bm-grid { grid-template-columns: 1fr; }
    }

    .mm-float-bar {
      position: absolute;
      z-index: 30;
      display: inline-flex;
      align-items: center;
      gap: 2px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 2px;
      box-shadow: var(--shadow-md);
    }
    .mm-float-bar button {
      border: 0;
      background: transparent;
      color: var(--text);
      padding: 3px 7px;
      border-radius: 5px;
      font-size: 0.72rem;
      font-weight: 600;
      cursor: pointer;
      white-space: nowrap;
    }
    .mm-float-bar button:hover { background: var(--surface-hover); }
    .mm-float-bar button.send-btn { color: var(--green); }
    .mm-float-bar button.del-btn { color: var(--red); }

    .mm-hud-left {
      position: absolute;
      left: 12px;
      bottom: 12px;
      display: inline-flex;
      align-items: center;
      gap: 2px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 2px;
      box-shadow: var(--shadow-sm);
      z-index: 20;
    }
    .mm-hud-right {
      position: absolute;
      right: 12px;
      bottom: 12px;
      display: flex;
      gap: 10px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 5px 10px;
      font-size: 0.72rem;
      color: var(--muted);
      z-index: 20;
      pointer-events: none;
    }
    @media (max-width: 900px) { .mm-hud-right { display: none; } }

    .mm-sidebar { display: flex; flex-direction: column; overflow: hidden; }
    .sidebar-sec { padding: 12px 14px; display: grid; gap: 8px; }
    .sidebar-sec + .sidebar-sec { border-top: 1px solid var(--border-subtle); }
    .sec-head { display: flex; justify-content: space-between; align-items: center; gap: 8px; }
    .sec-title { margin: 0; font-size: 0.9rem; font-weight: 700; }
    .kpi-mini-row { display: grid; grid-template-columns: repeat(3, 1fr); gap: 6px; }
    .kpi-mini {
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      border-radius: 7px;
      padding: 6px 8px;
      text-align: center;
    }
    .kpi-mini strong { display: block; font-size: 1.05rem; font-family: var(--font-mono); }
    .kpi-mini span { font-size: 0.68rem; color: var(--muted); }
    .progress-bar { height: 6px; background: var(--surface-alt); border-radius: 999px; overflow: hidden; }
    .progress-fill { height: 100%; background: var(--green); transition: width 0.2s; }
    .mm-checklist { display: grid; gap: 6px; max-height: 290px; overflow-y: auto; }
    .mm-chk-row {
      display: flex;
      align-items: flex-start;
      gap: 7px;
      padding: 7px 8px;
      border: 1px solid var(--border-subtle);
      border-radius: 7px;
      background: var(--bg);
      cursor: pointer;
    }
    .mm-chk-row:hover { background: var(--surface-hover); }
    .mm-chk-row.is-selected { border-color: var(--accent); background: var(--accent-soft); }
    .mm-chk-body { flex: 1; min-width: 0; }
    .mm-chk-title { font-weight: 600; font-size: 0.82rem; word-break: break-word; }
    .mm-chk-row.is-done { background: var(--green-soft); border-left: 3px solid var(--green); }
    .mm-chk-row.is-done .mm-chk-title { text-decoration: none; color: var(--text-secondary); opacity: 0.92; }
    .mm-chk-meta { font-size: 0.7rem; color: var(--muted); margin-top: 2px; display: flex; flex-wrap: wrap; gap: 4px; align-items: center; }

    /* =====================================================================
       VIEW 2: Diagrams (Drawing Design with Full-Box Edit & Resize)
       ===================================================================== */
    .dg-layout { display: grid; gap: 12px; }
    .dg-toolbar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 10px;
      padding: 10px 14px;
    }
    .dg-grid {
      display: grid;
      grid-template-columns: 220px minmax(0, 1.35fr) minmax(290px, 0.65fr);
      gap: 12px;
      align-items: start;
    }
    @media (max-width: 1180px) { .dg-grid { grid-template-columns: 1fr; } }
    .dg-canvas-panel {
      background: #17181d;
      color: #f3eef3;
      border-color: #2f313b;
      padding: 12px;
      display: grid;
      gap: 10px;
    }
    .dg-canvas-scroll {
      overflow: auto;
      border: 1px solid #2f313b;
      border-radius: 8px;
      background: #17181d;
    }
    .dg-canvas {
      position: relative;
      min-width: 920px;
      min-height: 540px;
      background-color: #17181d;
      background-image: radial-gradient(#2d2f3a 0.9px, transparent 0.9px);
      background-size: 24px 24px;
      user-select: none;
    }
    .dg-edges { position: absolute; inset: 0; pointer-events: none; overflow: visible; }
    .dg-edges line { stroke: #f0edf1; stroke-width: 2; marker-end: url(#dg-arrow); }
    .dg-edges marker path { fill: #f0edf1; }
    .dg-edges text {
      fill: #f0edf1;
      stroke: #17181d;
      stroke-width: 5px;
      paint-order: stroke;
      font-size: 12px;
      text-anchor: middle;
    }
    .dg-nodes { position: absolute; inset: 0; }
    .dg-node {
      position: absolute;
      cursor: grab;
      touch-action: none;
      z-index: 2;
      display: flex;
      align-items: center;
      justify-content: center;
    }
    .dg-node:active { cursor: grabbing; }
    .dg-node-face {
      position: relative;
      width: 100%;
      height: 100%;
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 8px 12px;
      border: 2px solid transparent;
      border-radius: 6px;
      background:
        linear-gradient(145deg, #2b2129, #222028) padding-box,
        linear-gradient(105deg, #0f7bff 0%, #7c3aed 50%, #ff1e6b 100%) border-box;
      color: #f7f2f5;
      font-weight: 600;
      font-size: 0.86rem;
      text-align: center;
      word-break: break-word;
      overflow: hidden;
    }
    .dg-node-component .dg-node-face::before,
    .dg-node-component .dg-node-face::after {
      content: "";
      position: absolute;
      top: 0;
      bottom: 0;
      width: 2px;
      background: linear-gradient(180deg, #0f7bff, #7c3aed 50%, #ff1e6b);
    }
    .dg-node-component .dg-node-face::before { left: 10px; }
    .dg-node-component .dg-node-face::after { right: 10px; }
    .dg-node-decision .dg-node-face {
      clip-path: polygon(50% 0%, 100% 50%, 50% 100%, 0% 50%);
      border: none;
      background: linear-gradient(135deg, #7c3aed, #ff1e6b);
      padding: 2px;
    }
    .dg-node-decision .dg-node-face-inner {
      width: 100%;
      height: 100%;
      clip-path: polygon(50% 0%, 100% 50%, 50% 100%, 0% 50%);
      background: linear-gradient(145deg, #2b2129, #222028);
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 12px 24px;
    }
    .dg-node-database .dg-node-face {
      border-radius: 50% / 22%;
    }
    .dg-node.is-selected .dg-node-face {
      outline: 2px solid #ffffff;
      outline-offset: 3px;
    }
    .dg-node.is-connect-src .dg-node-face {
      outline: 2.5px solid #fbbf24;
      outline-offset: 3px;
    }
    /* FULL LENGTH & BREADTH inline editor for drawing design boxes */
    .dg-node-editor {
      position: absolute;
      inset: 0;
      width: 100%;
      height: 100%;
      margin: 0;
      padding: 8px 10px;
      box-sizing: border-box;
      border: 2px solid #4d9eff;
      border-radius: 6px;
      background: #1f1b24;
      color: #ffffff;
      font-family: inherit;
      font-size: 0.9rem;
      font-weight: 600;
      line-height: 1.35;
      text-align: center;
      resize: none;
      outline: none;
      z-index: 40;
    }
    .dg-node .resize-handle {
      background:
        linear-gradient(135deg, transparent 45%, #4d9eff 45%, #4d9eff 58%, transparent 58%, transparent 72%, #4d9eff 72%, #4d9eff 85%, transparent 85%);
    }
    .dg-edge-list { display: flex; flex-wrap: wrap; gap: 6px; }
    .dg-edge-chip {
      display: inline-flex;
      align-items: center;
      gap: 6px;
      padding: 3px 8px;
      border-radius: 6px;
      background: #252731;
      color: #e6e1e8;
      font-size: 0.76rem;
    }
    .dg-edge-chip button { border: 0; background: transparent; color: #f87171; cursor: pointer; font-weight: 700; }
    .dg-side-panel { padding: 12px 14px; display: grid; gap: 10px; }
    .dg-code {
      min-height: 300px;
      font-family: var(--font-mono);
      font-size: 0.78rem;
      background: #17181d;
      color: #eef2f6;
      border-color: #2f313b;
      white-space: pre;
    }

    /* =====================================================================
       VIEW 3: Time Planner (30-min Granularity, Unrestricted 30m to 5+ hrs)
       ===================================================================== */
    .pl-top-strip {
      display: grid;
      grid-template-columns: auto minmax(0, 1fr);
      gap: 16px;
      align-items: center;
      background: linear-gradient(135deg, var(--surface) 0%, var(--surface-alt) 100%);
      border: 1px solid var(--border);
      border-radius: 14px;
      padding: 14px 18px;
      margin-bottom: 12px;
      box-shadow: var(--shadow-sm);
    }
    .pl-clock-wrap {
      display: flex;
      align-items: center;
      gap: 16px;
      padding-right: 16px;
      border-right: 1px solid var(--border-subtle);
    }
    .pl-analog-svg {
      width: 140px;
      height: 140px;
      flex-shrink: 0;
      filter: drop-shadow(0 4px 12px rgba(15, 23, 42, 0.12));
    }
    .pl-clock-face { fill: var(--surface); stroke: var(--border); stroke-width: 2.5; }
    .pl-clock-ring-bg { fill: none; stroke: var(--border-subtle); stroke-width: 4; }
    .pl-clock-ring-prog { fill: none; stroke: var(--accent); stroke-width: 4; stroke-linecap: round; transform: rotate(-90deg); transform-origin: 80px 80px; transition: stroke-dashoffset 0.5s ease; }
    .pl-clock-num { fill: var(--text); font-size: 11px; font-weight: 700; text-anchor: middle; dominant-baseline: central; font-family: var(--font-mono); }
    .pl-clock-tick { stroke: var(--muted); stroke-linecap: round; }
    .pl-hand-hour { stroke: var(--text); stroke-width: 4.5; stroke-linecap: round; }
    .pl-hand-min { stroke: var(--text-secondary); stroke-width: 3; stroke-linecap: round; }
    .pl-hand-sec { stroke: var(--accent); stroke-width: 1.8; stroke-linecap: round; }
    .pl-clock-hub { fill: var(--accent); stroke: var(--surface); stroke-width: 2; }
    .pl-digital-block { display: grid; gap: 3px; min-width: 138px; }
    .pl-digital-time {
      font-size: 1.75rem;
      font-weight: 800;
      font-family: var(--font-mono);
      letter-spacing: -0.02em;
      line-height: 1.1;
      color: var(--text);
    }
    .pl-digital-date { font-size: 0.82rem; font-weight: 600; color: var(--text-secondary); }
    .pl-digital-tz { font-size: 0.72rem; color: var(--muted); }
    .pl-day-pct {
      margin-top: 4px;
      display: inline-flex;
      align-items: center;
      gap: 6px;
      font-size: 0.71rem;
      font-weight: 600;
      color: var(--accent);
      background: var(--accent-soft);
      padding: 2px 8px;
      border-radius: 999px;
      width: fit-content;
    }
    .pl-day-sched {
      display: grid;
      gap: 10px;
      min-width: 0;
    }
    .pl-day-sched-head {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }
    .pl-day-sched-title {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 8px;
      font-size: 0.92rem;
      font-weight: 700;
      color: var(--text);
    }
    .pl-day-sched-summary {
      display: inline-flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 6px;
      font-size: 0.72rem;
      font-weight: 600;
      color: var(--muted);
    }
    .pl-day-sched-actions {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 5px;
    }
    .pl-day-cards {
      display: grid;
      grid-template-columns: repeat(auto-fill, minmax(150px, 1fr));
      gap: 8px;
    }
    .pl-day-card {
      text-align: left;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 8px 10px;
      cursor: pointer;
      display: grid;
      gap: 5px;
      color: var(--text);
      transition: border-color 0.14s, background 0.14s, transform 0.1s;
    }
    .pl-day-card:hover { border-color: var(--accent); transform: translateY(-1px); }
    .pl-day-card.is-selected {
      border-color: var(--accent);
      background: var(--accent-soft);
      box-shadow: 0 0 0 2px var(--accent-ring);
    }
    .pl-day-card.is-all-done { border-left: 3px solid var(--green); }
    .pl-day-card.is-has-pending { border-left: 3px solid var(--amber); }
    .pl-day-card.is-backlog { border-left: 3px solid var(--muted); }
    .pl-day-card-top {
      display: flex;
      justify-content: space-between;
      align-items: baseline;
      gap: 4px;
    }
    .pl-day-card-name { font-size: 0.78rem; font-weight: 700; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .pl-day-card-hrs { font-size: 0.68rem; font-family: var(--font-mono); color: var(--muted); flex-shrink: 0; }
    .pl-day-card-counts {
      display: flex;
      flex-wrap: wrap;
      gap: 4px;
      align-items: center;
    }
    .pl-dc-pill {
      padding: 1px 6px;
      border-radius: 999px;
      font-size: 0.66rem;
      font-weight: 700;
      font-family: var(--font-mono);
    }
    .pl-dc-pend { background: var(--amber-soft); color: var(--amber); }
    .pl-dc-done { background: var(--green-soft); color: var(--green); }
    .pl-dc-zero { background: var(--surface-alt); color: var(--muted); }
    .pl-hero-kpis {
      display: grid;
      grid-template-columns: repeat(4, minmax(0, 1fr));
      gap: 10px;
    }
    .pl-kpi {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 11px 13px;
      border-left: 3px solid var(--accent);
      display: flex;
      flex-direction: column;
      justify-content: space-between;
      gap: 4px;
    }
    .pl-kpi.kpi-live { border-left-color: var(--teal); }
    .pl-kpi.kpi-done { border-left-color: var(--green); }
    .pl-kpi.kpi-rem { border-left-color: var(--amber); }
    .pl-kpi-label {
      font-size: 0.68rem;
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.05em;
      color: var(--muted);
    }
    .pl-kpi strong { display: block; font-size: 1.18rem; font-family: var(--font-mono); line-height: 1.2; word-break: break-word; }
    .pl-kpi span { font-size: 0.73rem; color: var(--muted); }
    .pl-kpi-bar {
      height: 5px;
      background: var(--border-subtle);
      border-radius: 999px;
      overflow: hidden;
      margin-top: 3px;
    }
    .pl-kpi-bar > i {
      display: block;
      height: 100%;
      width: 0%;
      background: var(--accent);
      border-radius: 999px;
      transition: width 0.3s ease;
    }
    .pl-kpi.kpi-done .pl-kpi-bar > i { background: var(--green); }
    @media (max-width: 1180px) {
      .pl-top-strip { grid-template-columns: 1fr; }
      .pl-clock-wrap { border-right: none; border-bottom: 1px solid var(--border-subtle); padding-right: 0; padding-bottom: 12px; }
      .pl-hero-kpis { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    }
    @media (max-width: 768px) {
      .pl-top-strip { padding: 12px; gap: 12px; }
      .pl-analog-svg { width: 112px; height: 112px; }
      .pl-digital-time { font-size: 1.38rem; }
      .pl-hero-kpis { grid-template-columns: 1fr; }
    }
    .pl-alerts { display: grid; gap: 8px; margin-bottom: 12px; }
    .pl-alerts:empty { display: none; }
    .pl-alert {
      background: var(--amber-soft);
      border: 1px solid var(--amber);
      border-left: 4px solid var(--amber);
      border-radius: 8px;
      padding: 10px 14px;
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 10px;
    }
    .pl-grid {
      display: grid;
      grid-template-columns: minmax(340px, 4.6fr) minmax(0, 7.4fr);
      gap: 12px;
      align-items: start;
    }
    @media (max-width: 980px) { .pl-grid { grid-template-columns: 1fr; } }
    .pl-left, .pl-right { display: grid; gap: 12px; }
    .pl-card { padding: 12px 14px; display: grid; gap: 10px; }
    .pl-todo-list { display: grid; gap: 5px; max-height: none; overflow-y: visible; }
    .pl-todo {
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 6px 8px;
      background: var(--bg);
      display: grid;
      gap: 3px;
    }
    .pl-todo.is-done {
      background: var(--green-soft);
      border-color: var(--green);
      border-left: 4px solid var(--green);
      opacity: 0.95;
    }
    .pl-todo.is-done .pl-todo-title {
      text-decoration: none;
      color: var(--text);
    }
    .pl-done-badge {
      display: inline-flex;
      align-items: center;
      gap: 3px;
      padding: 1px 6px;
      border-radius: 999px;
      font-size: 0.66rem;
      font-weight: 700;
      background: var(--green);
      color: #fff;
      flex-shrink: 0;
    }
    .pl-done-group {
      margin-top: 6px;
      border: 1px solid var(--border-subtle);
      border-radius: 8px;
      background: var(--surface-alt);
      overflow: hidden;
    }
    .pl-done-group > summary {
      list-style: none;
      cursor: pointer;
      padding: 7px 10px;
      font-size: 0.76rem;
      font-weight: 700;
      color: var(--green);
      display: flex;
      align-items: center;
      justify-content: space-between;
      user-select: none;
    }
    .pl-done-group > summary::-webkit-details-marker { display: none; }
    .pl-done-group > summary::after { content: "▸"; font-size: 0.78rem; transition: transform 0.15s; }
    .pl-done-group[open] > summary::after { transform: rotate(90deg); }
    .pl-done-group-body {
      display: grid;
      gap: 5px;
      padding: 0 6px 6px;
    }
    .pl-todo.is-picking { border-color: var(--accent); background: var(--accent-soft); }
    .pl-todo.is-overdue {
      background: var(--red-soft);
      border-color: var(--red);
      border-left: 4px solid var(--red);
    }
    .pl-overdue-badge {
      display: inline-flex;
      align-items: center;
      gap: 3px;
      padding: 1px 6px;
      border-radius: 999px;
      font-size: 0.66rem;
      font-weight: 700;
      background: var(--red);
      color: #fff;
      flex-shrink: 0;
    }
    .pl-overdue-group {
      margin-bottom: 6px;
      border: 1px solid var(--red);
      border-radius: 8px;
      background: var(--red-soft);
      overflow: hidden;
    }
    .pl-overdue-group-head {
      padding: 6px 10px;
      font-size: 0.74rem;
      font-weight: 700;
      color: var(--red);
      display: flex;
      align-items: center;
      justify-content: space-between;
    }
    .pl-overdue-group-body {
      display: grid;
      gap: 5px;
      padding: 0 6px 6px;
    }
    .seg-btn.is-overdue-btn.is-active {
      background: var(--red);
      color: #fff;
      border-color: var(--red);
    }
    .pl-day-card.is-overdue-card {
      border-color: var(--red);
      border-left: 3px solid var(--red);
      background: var(--red-soft);
    }
    .pl-dc-over { background: var(--red); color: #fff; }
    .pl-todo-head { display: flex; align-items: center; gap: 6px; min-width: 0; }
    .pl-todo-head input[type="checkbox"] { margin: 0; flex-shrink: 0; }
    .pl-todo-title {
      font-size: 0.82rem;
      font-weight: 600;
      line-height: 1.25;
      flex: 1;
      min-width: 0;
      overflow: hidden;
      text-overflow: ellipsis;
      white-space: nowrap;
    }
    .pl-todo-when {
      font-size: 0.71rem;
      font-family: var(--font-mono);
      color: var(--text-secondary);
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 5px;
    }
    .pl-todo-when.is-am { color: var(--text-secondary); }
    .pl-todo-when.is-pm { color: var(--text-secondary); }
    .pl-todo-latest { font-size: 0.7rem; color: var(--muted); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .pl-todo-actions { display: flex; flex-wrap: wrap; gap: 4px; align-items: center; }
    .pl-todo-actions .btn-xs { padding: 2px 6px; font-size: 0.68rem; line-height: 1.3; min-height: 0; }
    .pl-todo .pill { padding: 1px 6px; font-size: 0.66rem; }
    .pl-todo-title { font-weight: 600; font-size: 0.88rem; flex: 1; word-break: break-word; }
    .pl-todo-meta { display: flex; flex-wrap: wrap; gap: 4px; align-items: center; }
    .pl-todo-actions { display: flex; flex-wrap: wrap; gap: 5px; }
    .dur-stepper { display: flex; gap: 4px; align-items: center; }
    .dur-stepper .select { flex: 1; }
    .dur-custom-wrap { display: flex; gap: 6px; align-items: center; margin-top: 4px; }
    .dur-custom-wrap input { width: 110px; }

    .pl-cal-toolbar {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 10px;
      padding: 10px 14px;
    }
    .pl-slots {
      border-top: 1px solid var(--border);
      max-height: calc(100vh - 260px);
      min-height: 480px;
      overflow-y: auto;
    }
    .slot-row {
      display: grid;
      grid-template-columns: 106px minmax(0, 1fr);
      border-bottom: 1px solid var(--border-subtle);
      min-height: 44px;
    }
    .slot-row.hour-start { border-top: 1px solid var(--border); }
    .slot-row:first-child.hour-start { border-top: 0; }
    .slot-time {
      padding: 6px 8px;
      border-right: 1px solid var(--border-subtle);
      background: var(--surface-alt);
      font-family: var(--font-mono);
      font-size: 0.74rem;
      display: flex;
      flex-direction: column;
      justify-content: center;
      white-space: nowrap;
    }
    .slot-row.is-now .slot-time {
      border-left: 3px solid var(--red);
      background: var(--red-soft);
      font-weight: 700;
    }
    .slot-body {
      padding: 5px 10px;
      display: flex;
      flex-direction: column;
      justify-content: center;
      gap: 5px;
    }
    .slot-row.is-open:hover .slot-body { background: var(--surface-hover); }
    .slot-row.is-drop .slot-body { outline: 2px dashed var(--accent); outline-offset: -2px; background: var(--accent-soft); }
    .slot-row.is-todo .slot-body { background: var(--accent-soft); border-left: 3px solid var(--accent); }
    .slot-row.is-todo.is-done .slot-body { background: var(--green-soft); border-left: 3px solid var(--green); }
    .slot-row.is-cat-deep-work .slot-body { background: var(--accent-soft); border-left: 3px solid var(--accent); }
    .slot-row.is-cat-meeting .slot-body { background: var(--purple-soft); border-left: 3px solid var(--purple); }
    .slot-row.is-cat-admin .slot-body { background: var(--teal-soft); border-left: 3px solid var(--teal); }
    .slot-row.is-cat-personal .slot-body { background: var(--green-soft); border-left: 3px solid var(--green); }
    .slot-row.is-cat-buffer .slot-body { background: var(--surface-alt); border-left: 3px solid var(--muted); }
    .slot-line { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 6px; }
    .slot-line + .slot-line { margin-top: 5px; padding-top: 5px; border-top: 1px dashed var(--line); }
    .slot-title-wrap { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; font-weight: 600; font-size: 0.85rem; }
    .slot-inline-edit {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 7px;
      padding: 10px;
      display: grid;
      gap: 8px;
    }
    .pl-banner {
      background: var(--accent-soft);
      border: 1px solid var(--accent);
      border-radius: 8px;
      padding: 8px 12px;
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
    }
    .wc-strip {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
      gap: 8px;
    }
    .wc-card {
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      border-radius: 7px;
      padding: 7px 10px;
    }
    .wc-card strong { display: block; font-size: 1.05rem; font-family: var(--font-mono); }
    .wc-card small { color: var(--muted); font-size: 0.72rem; }

    /* =====================================================================
       VIEW 4: Team Bookmarks (Multi-link/folder Combo Box)
       ===================================================================== */
    .bm-header {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 10px;
      margin-bottom: 12px;
    }
    .bm-controls { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin-bottom: 12px; }
    .bm-controls .input { flex: 1; min-width: 220px; }
    /* =====================================================================
       VIEW 5: Prompt Library (SQLite-synced)
       ===================================================================== */
    .pr-toolbar {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 10px;
      margin-bottom: 10px;
    }
    .pr-filters {
      display: grid;
      grid-template-columns: minmax(180px, 2fr) repeat(3, minmax(120px, 1fr)) auto;
      gap: 8px;
      margin-bottom: 10px;
      align-items: center;
    }
    @media (max-width: 980px) { .pr-filters { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
    @media (max-width: 560px) { .pr-filters { grid-template-columns: 1fr; } }
    .pr-tag-bar {
      display: flex;
      flex-wrap: wrap;
      gap: 6px;
      margin-bottom: 12px;
      align-items: center;
    }
    .pr-tag-chip {
      border: 1px solid var(--border);
      background: var(--surface);
      color: var(--text-secondary);
      border-radius: 999px;
      padding: 3px 10px;
      font-size: 0.72rem;
      font-weight: 600;
      cursor: pointer;
    }
    .pr-tag-chip:hover { border-color: var(--accent); color: var(--accent); }
    .pr-tag-chip.is-active { background: var(--accent); color: #fff; border-color: var(--accent); }
    .pr-grid {
      display: grid;
      grid-template-columns: repeat(auto-fill, minmax(330px, 1fr));
      gap: 12px;
    }
    @media (max-width: 768px) { .pr-grid { grid-template-columns: 1fr; } }
    .pr-card {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 12px 14px;
      display: flex;
      flex-direction: column;
      gap: 8px;
      box-shadow: var(--shadow-sm);
    }
    .pr-card.is-pinned { border-color: var(--amber); border-left: 4px solid var(--amber); }
    .pr-card-head { display: flex; align-items: flex-start; justify-content: space-between; gap: 8px; }
    .pr-card-title { font-size: 0.94rem; font-weight: 700; color: var(--text); line-height: 1.3; }
    .pr-pin-btn {
      background: transparent;
      border: 1px solid var(--border-subtle);
      border-radius: 6px;
      cursor: pointer;
      font-size: 0.95rem;
      line-height: 1;
      padding: 3px 6px;
      color: var(--muted);
      flex-shrink: 0;
    }
    .pr-pin-btn.is-pinned { color: var(--amber); border-color: var(--amber); background: var(--amber-soft); }
    .pr-meta { display: flex; flex-wrap: wrap; gap: 5px; align-items: center; }
    .pr-preview {
      margin: 0;
      padding: 8px 10px;
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 7px;
      font-family: var(--font-mono);
      font-size: 0.75rem;
      color: var(--text-secondary);
      line-height: 1.45;
      white-space: pre-wrap;
      word-break: break-word;
      display: -webkit-box;
      -webkit-line-clamp: 5;
      -webkit-box-orient: vertical;
      overflow: hidden;
    }
    .pr-notes { font-size: 0.74rem; color: var(--muted); }
    .pr-tags { display: flex; flex-wrap: wrap; gap: 4px; }
    .pr-tag {
      font-size: 0.68rem;
      padding: 1px 7px;
      border-radius: 999px;
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      color: var(--text-secondary);
      cursor: pointer;
    }
    .pr-tag:hover { border-color: var(--accent); color: var(--accent); }
    .pr-card-foot {
      margin-top: auto;
      padding-top: 6px;
      border-top: 1px solid var(--border-subtle);
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 6px;
    }
    .pr-used { font-size: 0.7rem; color: var(--muted); font-family: var(--font-mono); }

    /* =====================================================================
       VIEW 6: Stock Inflection & Catalyst Tracker (separate catalysts.db)
       ===================================================================== */
    .cat-kpis {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(145px, 1fr));
      gap: 10px;
      margin-bottom: 12px;
    }
    .cat-kpi {
      background: var(--surface);
      border: 1px solid var(--border);
      border-left: 3px solid var(--accent);
      border-radius: 10px;
      padding: 10px 14px;
    }
    .cat-kpi.k-green { border-left-color: var(--green); }
    .cat-kpi.k-amber { border-left-color: var(--amber); }
    .cat-kpi.k-red { border-left-color: var(--red); }
    .cat-kpi strong { display: block; font-size: 1.25rem; font-family: var(--font-mono); }
    .cat-kpi span { font-size: 0.72rem; color: var(--muted); }
    .cat-filters {
      display: grid;
      grid-template-columns: minmax(180px, 2fr) repeat(2, minmax(130px, 1fr)) auto;
      gap: 8px;
      margin-bottom: 12px;
      align-items: center;
    }
    @media (max-width: 820px) { .cat-filters { grid-template-columns: 1fr 1fr; } }
    @media (max-width: 520px) { .cat-filters { grid-template-columns: 1fr; } }
    .cat-list { display: grid; gap: 12px; }
    .cat-card {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 14px 16px;
      display: grid;
      gap: 10px;
      box-shadow: var(--shadow-sm);
    }
    .cat-card.st-on-track { border-left: 4px solid var(--green); }
    .cat-card.st-delayed { border-left: 4px solid var(--amber); }
    .cat-card.st-thesis-broken { border-left: 4px solid var(--red); }
    .cat-card-head {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: flex-start;
      gap: 10px;
    }
    .cat-score-badge {
      display: inline-flex;
      align-items: center;
      justify-content: center;
      min-width: 54px;
      padding: 4px 8px;
      border-radius: 8px;
      background: var(--accent-soft);
      color: var(--accent);
      font-family: var(--font-mono);
      font-weight: 800;
      font-size: 0.92rem;
    }
    .cat-notes-details {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 10px;
      overflow: hidden;
    }
    .cat-notes-details > summary {
      cursor: pointer;
      list-style: none;
      padding: 8px 12px;
      font-size: 0.78rem;
      font-weight: 700;
      color: var(--text);
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      user-select: none;
      background: var(--surface-alt);
    }
    .cat-notes-details > summary::-webkit-details-marker { display: none; }
    .cat-notes-details[open] > summary { border-bottom: 1px solid var(--border-subtle); }
    .cat-notes-body { padding: 12px 14px; }
    .cat-md {
      font-size: 0.84rem;
      line-height: 1.52;
      color: var(--text);
      overflow-wrap: break-word;
    }
    .cat-md h1, .cat-md h2, .cat-md h3 {
      margin: 12px 0 6px;
      line-height: 1.3;
      color: var(--text);
    }
    .cat-md h1:first-child, .cat-md h2:first-child, .cat-md h3:first-child { margin-top: 0; }
    .cat-md h1 { font-size: 1.06rem; border-bottom: 1px solid var(--border-subtle); padding-bottom: 4px; }
    .cat-md h2 { font-size: 0.94rem; color: var(--accent); }
    .cat-md h3 { font-size: 0.86rem; }
    .cat-md p { margin: 0 0 7px; }
    .cat-md ul, .cat-md ol { margin: 4px 0 9px; padding-left: 20px; display: grid; gap: 3px; }
    .cat-md blockquote {
      margin: 6px 0 9px;
      padding: 6px 10px;
      border-left: 3px solid var(--accent);
      background: var(--surface-alt);
      border-radius: 0 6px 6px 0;
      color: var(--muted);
      font-size: 0.81rem;
    }
    .cat-md code {
      font-family: var(--font-mono);
      font-size: 0.78em;
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      padding: 1px 4px;
      border-radius: 4px;
    }
    .cat-md hr { border: 0; border-top: 1px solid var(--border-subtle); margin: 10px 0; }
    .cat-md-table-wrap {
      overflow-x: auto;
      margin: 8px 0 10px;
      border: 1px solid var(--border);
      border-radius: 8px;
    }
    .cat-md table {
      width: 100%;
      border-collapse: collapse;
      font-size: 0.79rem;
      background: var(--surface);
    }
    .cat-md th, .cat-md td {
      padding: 6px 9px;
      text-align: left;
      border-bottom: 1px solid var(--border-subtle);
      border-right: 1px solid var(--border-subtle);
      vertical-align: top;
    }
    .cat-md th:last-child, .cat-md td:last-child { border-right: 0; }
    .cat-md tr:last-child td { border-bottom: 0; }
    .cat-md thead th {
      background: var(--surface-alt);
      font-weight: 700;
      font-size: 0.75rem;
      text-transform: none;
      white-space: nowrap;
    }
    .cat-md tbody tr:nth-child(even) td { background: color-mix(in srgb, var(--surface-alt) 45%, transparent); }
    .cat-notes-toolbar {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
      margin-bottom: 8px;
    }
    .cat-notes-grid-modal {
      display: grid;
      grid-template-columns: 1fr 1fr;
      gap: 12px;
      min-height: 400px;
    }
    .cat-notes-grid-modal.mode-edit { grid-template-columns: 1fr; }
    .cat-notes-grid-modal.mode-edit #cat-notes-preview-wrap { display: none; }
    .cat-notes-grid-modal.mode-preview { grid-template-columns: 1fr; }
    #cat-notes-editor-wrap { display: grid; }
    .cat-notes-grid-modal.mode-preview #cat-notes-editor-wrap,
    #cat-notes-modal.is-preview-fullscreen #cat-notes-editor-wrap { display: none !important; }
    #cat-notes-modal {
      width: min(1020px, 96vw);
      max-height: 92vh;
      box-sizing: border-box;
    }
    #cat-notes-modal.is-preview-fullscreen {
      width: 100vw;
      max-width: 100vw;
      height: 100vh;
      max-height: 100vh;
      margin: 0;
      border-radius: 0;
      border: 0;
      padding: 16px 24px;
    }
    #cat-notes-modal.is-preview-fullscreen[open] {
      display: flex;
      flex-direction: column;
    }
    #cat-notes-modal.is-preview-fullscreen .cat-notes-toolbar {
      display: none;
    }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-grid {
      flex: 1;
      min-height: 0;
      display: flex;
      flex-direction: column;
    }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview-wrap {
      flex: 1;
      min-height: 0;
      max-height: none;
      padding: 22px 28px;
      border-radius: 12px;
    }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview {
      max-width: 1040px;
      margin: 0 auto;
      font-size: 0.94rem;
      line-height: 1.65;
    }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview h1 { font-size: 1.38rem; }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview h2 { font-size: 1.14rem; margin-top: 18px; }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview h3 { font-size: 0.98rem; }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview table { font-size: 0.87rem; }
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview th,
    #cat-notes-modal.is-preview-fullscreen #cat-notes-preview td { padding: 8px 12px; }
    @media (max-width: 820px) {
      .cat-notes-grid-modal { grid-template-columns: 1fr; min-height: 280px; }
      #cat-notes-modal.is-preview-fullscreen { padding: 12px 12px; }
      #cat-notes-modal.is-preview-fullscreen #cat-notes-preview-wrap { padding: 14px 14px; }
    }
    #cat-notes-input {
      width: 100%;
      height: 100%;
      min-height: 360px;
      resize: vertical;
      font-family: var(--font-mono);
      font-size: 0.8rem;
      line-height: 1.5;
    }
    #cat-notes-preview-wrap {
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 12px 14px;
      background: var(--bg);
      overflow-y: auto;
      max-height: 58vh;
    }
    .btn-has-notes {
      border-color: var(--accent);
      color: var(--accent);
      background: var(--accent-soft);
    }
    .cat-notes-grid {
      display: grid;
      grid-template-columns: 1fr 1fr;
      gap: 10px;
    }
    @media (max-width: 820px) { .cat-notes-grid { grid-template-columns: 1fr; } }
    .cat-note-box {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 8px;
      padding: 9px 11px;
      font-size: 0.8rem;
      line-height: 1.45;
      color: var(--text-secondary);
    }
    .cat-note-box strong {
      display: block;
      font-size: 0.7rem;
      text-transform: uppercase;
      letter-spacing: 0.04em;
      color: var(--muted);
      margin-bottom: 4px;
    }
    .cat-items { display: grid; gap: 6px; }
    .cat-item-row {
      display: grid;
      grid-template-columns: 82px minmax(0, 1fr) 115px 150px auto;
      gap: 8px;
      align-items: center;
      padding: 7px 10px;
      border-radius: 8px;
      border: 1px solid var(--border-subtle);
      background: var(--surface-alt);
      font-size: 0.8rem;
    }
    .cat-item-row.st-verified { background: var(--green-soft); border-color: var(--green); }
    .cat-item-row.st-delayed { background: var(--amber-soft); border-color: var(--amber); }
    .cat-item-row.st-missed { background: var(--red-soft); border-color: var(--red); }
    @media (max-width: 960px) {
      .cat-item-row { grid-template-columns: 1fr; gap: 5px; }
    }
    .cat-updates {
      display: grid;
      gap: 5px;
      padding-top: 6px;
      border-top: 1px solid var(--border-subtle);
    }
    .cat-update-row {
      display: flex;
      flex-wrap: wrap;
      align-items: baseline;
      gap: 8px;
      font-size: 0.79rem;
      padding: 5px 8px;
      background: var(--bg);
      border-radius: 6px;
    }
    .bm-filter-bar { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 10px; margin-bottom: 14px; }
    .bm-folder-stack { display: grid; gap: 10px; }
    .bm-folder {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      overflow: hidden;
      box-shadow: var(--shadow-sm);
    }
    .bm-folder-pinned { border-color: var(--amber); }
    .bm-folder-head {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
      padding: 10px 14px;
      cursor: pointer;
      background: var(--surface);
      user-select: none;
    }
    .bm-folder-head:hover { background: var(--surface-hover); }
    .bm-folder-title { display: flex; align-items: center; gap: 8px; font-weight: 700; font-size: 0.92rem; }
    .bm-folder-items { border-top: 1px solid var(--border-subtle); background: var(--bg); }
    .bm-row {
      padding: 10px 14px 10px 28px;
      border-bottom: 1px solid var(--border-subtle);
      display: grid;
      gap: 6px;
    }
    .bm-row:last-child { border-bottom: none; }
    .bm-row-top { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 8px; }
    .bm-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(340px, 1fr)); gap: 12px; }
    .bm-card {
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 13px 15px;
      display: flex;
      flex-direction: column;
      gap: 8px;
      box-shadow: var(--shadow-sm);
    }
    .bm-card-pinned { border-color: var(--amber); }
    .bm-combo-row {
      display: flex;
      flex-wrap: wrap;
      gap: 6px;
      align-items: center;
      background: var(--surface-alt);
      border: 1px solid var(--border-subtle);
      border-radius: 7px;
      padding: 5px;
    }
    .bm-combo-row .select {
      flex: 1;
      min-width: 180px;
      min-height: 30px;
      font-family: var(--font-mono);
      font-size: 0.76rem;
      background: var(--surface);
    }
    .bm-single-path {
      font-family: var(--font-mono);
      font-size: 0.76rem;
      color: var(--text-secondary);
      background: var(--surface-alt);
      padding: 5px 8px;
      border-radius: 6px;
      word-break: break-all;
      flex: 1;
    }
    .bm-target-builder {
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 10px;
      background: var(--surface-alt);
      display: grid;
      gap: 8px;
    }
    .bm-target-list { display: grid; gap: 5px; max-height: 170px; overflow-y: auto; }
    .bm-target-item {
      display: flex;
      align-items: center;
      gap: 6px;
      background: var(--surface);
      border: 1px solid var(--border-subtle);
      border-radius: 6px;
      padding: 5px 8px;
      font-size: 0.78rem;
    }
    .bm-target-item code {
      flex: 1;
      min-width: 0;
      font-family: var(--font-mono);
      overflow: hidden;
      text-overflow: ellipsis;
      white-space: nowrap;
    }

    dialog {
      background: var(--surface);
      color: var(--text);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 20px;
      max-width: 600px;
      width: 94%;
      box-shadow: var(--shadow-md);
      margin: auto;
    }
    dialog.wide { max-width: 760px; }
    dialog::backdrop { background: rgba(10, 15, 25, 0.45); }
    dialog h2 { margin: 0 0 12px; font-size: 1.08rem; }
    .modal-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 14px; }
    .preview-list { max-height: 300px; overflow-y: auto; border: 1px solid var(--border); border-radius: 8px; }
    .preview-item { display: flex; gap: 8px; padding: 8px 10px; border-bottom: 1px solid var(--border-subtle); font-size: 0.82rem; }
    .preview-item:last-child { border-bottom: none; }
    .empty-box {
      text-align: center;
      padding: 36px 18px;
      background: var(--surface);
      border: 1px dashed var(--border);
      border-radius: 10px;
      color: var(--muted);
    }
    /* =====================================================================
       NEW FEATURES: Focus Mode, Analytics, Smart Schedule, Catalyst Pro & Mobile Shell
       ===================================================================== */
    /* 1. Task Manager Analytics Strip */
    .pl-analytics-strip {
      margin-bottom: 12px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 12px;
      overflow: hidden;
      box-shadow: var(--shadow-sm);
    }
    .pl-analytics-summary {
      list-style: none;
      cursor: pointer;
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 10px 14px;
      background: var(--surface-alt);
      font-size: 0.84rem;
      font-weight: 700;
      user-select: none;
    }
    .pl-analytics-summary::-webkit-details-marker { display: none; }
    .pl-analytics-badges { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
    .pl-analytics-body {
      padding: 12px 14px;
      display: grid;
      grid-template-columns: repeat(4, minmax(0, 1fr)) 1.5fr;
      gap: 12px;
      align-items: center;
      border-top: 1px solid var(--border-subtle);
    }
    .pl-stat-box {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 10px;
      padding: 10px 12px;
    }
    .pl-stat-box strong { display: block; font-size: 1.2rem; font-family: var(--font-mono); color: var(--text); }
    .pl-stat-box span { font-size: 0.72rem; color: var(--muted); }
    .pl-chart-box {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 10px;
      padding: 8px 12px;
    }
    .pl-chart-box svg { width: 100%; height: 96px; display: block; }
    @media (max-width: 1024px) {
      .pl-analytics-body { grid-template-columns: repeat(2, minmax(0, 1fr)); }
      .pl-chart-box { grid-column: 1 / -1; }
    }

    /* 2. Floating Focus Timer Mini-Bar & Modal */
    .focus-minibar {
      position: fixed;
      left: 50%;
      bottom: 18px;
      transform: translateX(-50%);
      z-index: 95;
      display: flex;
      align-items: center;
      gap: 10px;
      padding: 8px 14px;
      border-radius: 999px;
      background: var(--header-bg, #0f172a);
      color: var(--header-text, #f8fafc);
      box-shadow: 0 10px 28px rgba(15, 23, 42, 0.35);
      font-size: 0.84rem;
      max-width: calc(100vw - 24px);
    }
    .focus-minibar[hidden] { display: none; }
    .focus-minibar-time { font-family: var(--font-mono); font-weight: 800; font-size: 0.96rem; letter-spacing: 0.03em; }
    .focus-minibar-title { max-width: 180px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; opacity: 0.9; }
    .focus-ring-wrap {
      display: grid;
      place-items: center;
      position: relative;
      width: 210px;
      height: 210px;
      margin: 6px auto 12px;
    }
    .focus-ring-wrap svg { width: 210px; height: 210px; transform: rotate(-90deg); }
    .focus-ring-center {
      position: absolute;
      inset: 0;
      display: flex;
      flex-direction: column;
      align-items: center;
      justify-content: center;
      pointer-events: none;
    }
    .focus-time-big { font-family: var(--font-mono); font-size: 2.35rem; font-weight: 800; line-height: 1; }
    .focus-phase-lbl { font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); margin-top: 6px; font-weight: 700; }
    .focus-preset-row { display: flex; flex-wrap: wrap; gap: 6px; justify-content: center; margin-bottom: 10px; }
    .focus-controls { display: flex; flex-wrap: wrap; gap: 8px; justify-content: center; }

    /* Recurrence badge & auto-plan strip */
    .pl-smart-bar {
      display: flex;
      flex-wrap: wrap;
      gap: 6px;
      align-items: center;
      padding: 8px 10px;
      background: var(--surface-alt);
      border: 1px dashed var(--border);
      border-radius: 8px;
      font-size: 0.76rem;
    }
    .pill-teal { background: rgba(13, 148, 136, 0.14); color: #0f766e; border-color: rgba(13, 148, 136, 0.3); }
    [data-theme="dark"] .pill-teal { background: rgba(45, 212, 191, 0.16); color: #5eead4; border-color: rgba(45, 212, 191, 0.35); }

    /* 3. Catalyst Health Alerts Banner, Roadmap, Conviction Matrix & Scorecard */
    .cat-alerts-banner {
      display: grid;
      gap: 6px;
      margin-bottom: 12px;
      padding: 10px 12px;
      border-radius: 10px;
      border: 1px solid color-mix(in srgb, var(--amber) 45%, var(--border));
      background: var(--amber-soft);
      font-size: 0.8rem;
    }
    .cat-alerts-banner[hidden] { display: none; }
    .cat-alerts-head { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 6px; font-weight: 700; }
    .cat-alert-chips { display: flex; flex-wrap: wrap; gap: 6px; }
    .cat-alert-chip {
      display: inline-flex;
      align-items: center;
      gap: 5px;
      padding: 4px 8px;
      border-radius: 999px;
      background: var(--surface);
      border: 1px solid var(--border);
      font-size: 0.73rem;
      cursor: pointer;
      color: var(--text);
    }
    .cat-alert-chip:hover { border-color: var(--accent); }
    .cat-alert-chip.sev-red { border-color: var(--red); color: var(--red); }
    .cat-alert-chip.sev-amber { border-color: var(--amber); }

    .cat-roadmap-wrap {
      overflow-x: auto;
      -webkit-overflow-scrolling: touch;
      padding-bottom: 6px;
    }
    .cat-roadmap-grid {
      display: grid;
      grid-auto-flow: column;
      grid-auto-columns: minmax(265px, 310px);
      gap: 12px;
      align-items: start;
    }
    .cat-qtr-col {
      background: var(--bg);
      border: 1px solid var(--border);
      border-radius: 10px;
      overflow: hidden;
    }
    .cat-qtr-head {
      display: flex;
      justify-content: space-between;
      align-items: center;
      padding: 9px 12px;
      background: var(--surface-alt);
      border-bottom: 1px solid var(--border-subtle);
      font-weight: 700;
      font-size: 0.85rem;
      font-family: var(--font-mono);
    }
    .cat-qtr-items { padding: 8px; display: grid; gap: 8px; }
    .cat-rm-card {
      background: var(--surface);
      border: 1px solid var(--border-subtle);
      border-left: 3px solid var(--accent);
      border-radius: 8px;
      padding: 8px 10px;
      display: grid;
      gap: 5px;
      font-size: 0.78rem;
    }
    .cat-rm-card.st-verified { border-left-color: var(--green); background: var(--green-soft); }
    .cat-rm-card.st-delayed { border-left-color: var(--amber); background: var(--amber-soft); }
    .cat-rm-card.st-missed { border-left-color: var(--red); background: var(--red-soft); }
    .cat-rm-card.is-due-soon { box-shadow: 0 0 0 1px var(--amber); }

    .cat-matrix-card {
      background: var(--bg);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 14px;
      display: grid;
      gap: 10px;
    }
    .cat-matrix-svg { width: 100%; max-height: 430px; display: block; background: var(--surface); border: 1px solid var(--border-subtle); border-radius: 10px; }
    .cat-matrix-legend { display: flex; flex-wrap: wrap; gap: 12px; font-size: 0.75rem; color: var(--muted); align-items: center; }
    .cat-legend-dot { width: 10px; height: 10px; border-radius: 50%; display: inline-block; margin-right: 4px; vertical-align: middle; }
    .cat-card.is-highlight {
      box-shadow: 0 0 0 2px var(--accent), var(--shadow-md);
      transition: box-shadow 0.25s ease;
    }

    /* Scorecard Sliders */
    .cat-scorecard-box {
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 10px 12px;
      background: var(--surface-alt);
      display: grid;
      gap: 8px;
    }
    .cat-scorecard-head { display: flex; justify-content: space-between; align-items: center; font-size: 0.82rem; font-weight: 700; }
    .cat-sc-row { display: grid; grid-template-columns: 145px 1fr 34px; gap: 8px; align-items: center; font-size: 0.78rem; }
    .cat-sc-row input[type="range"] { width: 100%; accent-color: var(--accent); }
    .cat-sc-val { font-family: var(--font-mono); font-weight: 700; text-align: right; }
    @media (max-width: 520px) {
      .cat-sc-row { grid-template-columns: 115px 1fr 28px; }
    }

    /* 4. Universal Quick-Add FAB & Mobile Bottom Nav + More Sheet */
    .toast { bottom: 86px !important; }
    .quick-fab {
      position: fixed;
      right: 20px;
      bottom: 22px;
      z-index: 96;
      width: 54px;
      height: 54px;
      border-radius: 50%;
      border: 0;
      background: var(--accent);
      color: #fff;
      font-size: 1.65rem;
      font-weight: 700;
      line-height: 1;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      cursor: pointer;
      box-shadow: 0 8px 24px rgba(37, 99, 235, 0.38);
      transition: transform 0.14s ease, filter 0.14s ease;
    }
    .quick-fab:hover { transform: scale(1.06); filter: brightness(1.06); }
    .quick-fab:active { transform: scale(0.96); }

    .mobile-bottom-nav { display: none; }
    .mobile-more-sheet {
      position: fixed;
      inset: 0;
      z-index: 120;
      background: rgba(10, 15, 25, 0.5);
      display: flex;
      align-items: flex-end;
    }
    .mobile-more-sheet[hidden] { display: none; }
    .mobile-more-card {
      width: 100%;
      background: var(--surface);
      border-top: 1px solid var(--border);
      border-radius: 18px 18px 0 0;
      padding: 14px 16px max(22px, env(safe-area-inset-bottom));
      display: grid;
      gap: 10px;
      box-shadow: 0 -10px 30px rgba(0, 0, 0, 0.25);
    }
    .mobile-more-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px; }
    .mobile-more-item {
      display: flex;
      align-items: center;
      gap: 8px;
      padding: 12px;
      border-radius: 10px;
      border: 1px solid var(--border);
      background: var(--surface-alt);
      color: var(--text);
      font-size: 0.86rem;
      font-weight: 600;
      cursor: pointer;
      text-align: left;
    }

    .qa-chip-row { display: flex; flex-wrap: wrap; gap: 6px; }
    .qa-chip {
      padding: 6px 11px;
      border-radius: 999px;
      border: 1px solid var(--border);
      background: var(--surface-alt);
      color: var(--text);
      font-size: 0.78rem;
      font-weight: 600;
      cursor: pointer;
    }
    .qa-chip.is-active { background: var(--accent); color: #fff; border-color: var(--accent); }

    .qr-box {
      display: grid;
      place-items: center;
      padding: 16px;
      background: #fff;
      border-radius: 12px;
      border: 1px solid var(--border);
      margin: 0 auto;
    }
    .qr-box img { width: 220px; height: 220px; display: block; image-rendering: pixelated; }

    .offline-banner {
      background: #b45309;
      color: #fff;
      font-size: 0.78rem;
      font-weight: 600;
      text-align: center;
      padding: 6px 12px;
      position: sticky;
      top: 0;
      z-index: 110;
    }
    .offline-banner[hidden] { display: none; }
    .install-pill {
      display: inline-flex;
      align-items: center;
      gap: 4px;
      border: 1px solid rgba(96, 165, 250, 0.45);
      background: rgba(37, 99, 235, 0.25);
      color: #eff6ff;
      border-radius: 999px;
      padding: 4px 10px;
      font-size: 0.74rem;
      font-weight: 700;
      cursor: pointer;
      white-space: nowrap;
    }
    .install-pill[hidden] { display: none; }

    @media (max-width: 768px) {
      html, body {
        overflow-x: clip;
        max-width: 100%;
        overscroll-behavior-y: contain;
        -webkit-tap-highlight-color: transparent;
      }
      .app-shell, .view-pane {
        overflow-x: clip;
        max-width: 100%;
        min-height: 100dvh;
      }
      .topbar, .mobile-bottom-nav, .btn, .seg-btn, .quick-fab, .qa-chip, .mb-nav-btn {
        user-select: none;
        -webkit-user-select: none;
      }
      .topbar {
        min-height: 50px;
        flex-wrap: nowrap;
        justify-content: space-between;
        padding: max(8px, env(safe-area-inset-top)) 12px 8px;
        gap: 8px;
      }
      .brand h1 { font-size: 0.96rem; white-space: nowrap; }
      .brand-sub { display: none !important; }
      .topbar-right { gap: 6px; flex-wrap: nowrap; }
      .sync-pill { padding: 3px 8px; font-size: 0.7rem; }
      .pl-grid > *, .pl-left, .pl-card, .panel, .pl-top-strip, .pl-day-sched, .pl-analytics-strip {
        min-width: 0 !important;
        max-width: 100% !important;
        box-sizing: border-box;
      }
      .pl-cal-toolbar, .sec-head, .pl-day-sched-head, .pl-smart-bar {
        flex-wrap: wrap;
        min-width: 0;
      }
      .pl-grid .segmented { flex-wrap: wrap; }
      .pl-clock-wrap { flex-wrap: wrap; justify-content: center; text-align: center; }
      .pl-slots { overflow-x: auto; -webkit-overflow-scrolling: touch; }
      .topbar .nav-tabs { display: none; }
      .topbar-right .theme-sel,
      .topbar-right #btn-desktop-alerts,
      .topbar-right #btn-phone-pair { display: none; }
      .mobile-bottom-nav {
        position: fixed;
        left: 0;
        right: 0;
        bottom: 0;
        z-index: 90;
        display: grid;
        grid-template-columns: repeat(5, minmax(0, 1fr));
        background: color-mix(in srgb, var(--surface) 92%, transparent);
        backdrop-filter: blur(14px);
        -webkit-backdrop-filter: blur(14px);
        border-top: 1px solid var(--border);
        padding: 4px 4px max(7px, env(safe-area-inset-bottom));
        box-shadow: 0 -4px 18px rgba(15, 23, 42, 0.09);
      }
      .mb-nav-btn {
        display: flex;
        flex-direction: column;
        align-items: center;
        justify-content: center;
        gap: 2px;
        border: 0;
        background: transparent;
        color: var(--muted);
        padding: 6px 2px;
        font-size: 0.67rem;
        font-weight: 600;
        cursor: pointer;
        border-radius: 10px;
        position: relative;
        transition: transform 0.1s ease, background 0.15s ease;
      }
      .mb-nav-btn:active { transform: scale(0.93); }
      .mb-nav-btn .mb-ico { font-size: 1.08rem; line-height: 1.1; }
      .mb-nav-btn.is-active { color: var(--accent); background: var(--accent-soft); }
      .mb-nav-badge {
        position: absolute;
        top: 2px;
        right: calc(50% - 19px);
        min-width: 15px;
        height: 15px;
        padding: 0 4px;
        border-radius: 999px;
        background: var(--accent);
        color: #fff;
        font-size: 0.6rem;
        font-weight: 700;
        line-height: 15px;
        font-family: var(--font-mono);
      }
      .view-pane { padding: 10px 8px calc(88px + env(safe-area-inset-bottom)) !important; }
      .quick-fab {
        right: 14px;
        bottom: calc(74px + env(safe-area-inset-bottom));
        width: 52px;
        height: 52px;
      }
      .focus-minibar {
        bottom: calc(74px + env(safe-area-inset-bottom));
        left: 12px;
        right: 76px;
        transform: none;
        justify-content: space-between;
      }
      .focus-minibar-title { max-width: 100px; }
      .toast { bottom: calc(138px + env(safe-area-inset-bottom)) !important; }
      /* Bottom-sheet feel for dialogs on mobile */
      dialog {
        width: 100% !important;
        max-width: 100% !important;
        max-height: 92dvh;
        overflow-y: auto;
        overscroll-behavior: contain;
        margin: auto 0 0 0;
        padding: 16px 16px max(22px, env(safe-area-inset-bottom));
        border-radius: 18px 18px 0 0;
        border-bottom: 0;
        box-shadow: 0 -10px 34px rgba(15, 23, 42, 0.28);
      }
      .btn, .input, .select, .textarea { min-height: 40px; max-width: 100%; }
      /* Prevent mobile browser auto-zoom when focusing inputs */
      .input, .select, .textarea { font-size: 16px; }
      .btn-xs { min-height: 32px; padding: 4px 9px; font-size: 0.78rem; }
      .cat-item-row { padding: 10px; }
      .pl-todo-actions .btn, .cat-card-head .btn { flex: 1 1 auto; justify-content: center; }
      .panel { border-radius: 12px; }
    }

    /* 5. Task Summary Report (Selected Date / Weekly / Monthly / Range) */
    .pl-summary-panel {
      margin-bottom: 12px;
      scroll-margin-top: 132px;
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 12px;
      overflow: hidden;
      box-shadow: var(--shadow-sm);
    }
    .pl-summary-summary {
      list-style: none;
      cursor: pointer;
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 10px 14px;
      background: var(--surface-alt);
      font-size: 0.84rem;
      font-weight: 700;
      user-select: none;
    }
    .pl-summary-summary::-webkit-details-marker { display: none; }
    .pl-sum-body {
      padding: 12px 14px;
      display: grid;
      gap: 12px;
      border-top: 1px solid var(--border-subtle);
      min-width: 0;
    }
    .pl-sum-toolbar {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }
    .pl-sum-controls {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      gap: 6px;
    }
    .pl-sum-kpis {
      display: grid;
      grid-template-columns: repeat(6, minmax(0, 1fr));
      gap: 8px;
    }
    .pl-sum-kpi {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-left: 3px solid var(--accent);
      border-radius: 10px;
      padding: 9px 11px;
      min-width: 0;
    }
    .pl-sum-kpi strong { display: block; font-size: 1.2rem; font-family: var(--font-mono); color: var(--text); line-height: 1.15; }
    .pl-sum-kpi span { display: block; font-size: 0.72rem; color: var(--muted); margin-top: 2px; }
    .pl-sum-kpi small { display: block; font-size: 0.68rem; color: var(--muted); font-family: var(--font-mono); margin-top: 2px; }
    .pl-sum-kpi.k-green { border-left-color: var(--green); }
    .pl-sum-kpi.k-blue { border-left-color: var(--accent); }
    .pl-sum-kpi.k-red { border-left-color: var(--red); }
    .pl-sum-kpi.k-amber { border-left-color: var(--amber); }
    .pl-sum-kpi.k-purple { border-left-color: #7c3aed; }
    .pl-sum-progress {
      display: flex;
      height: 10px;
      border-radius: 999px;
      overflow: hidden;
      background: var(--border-subtle);
      border: 1px solid var(--border-subtle);
    }
    .pl-sum-progress > i { display: block; height: 100%; transition: width 0.25s ease; }
    .pl-sum-charts-grid {
      display: grid;
      grid-template-columns: 1.45fr 1fr;
      gap: 10px;
      min-width: 0;
    }
    .pl-sum-box {
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-radius: 10px;
      padding: 10px 12px;
      min-width: 0;
      display: grid;
      gap: 8px;
      align-content: start;
    }
    .pl-sum-box-title {
      font-size: 0.74rem;
      font-weight: 700;
      color: var(--muted);
      display: flex;
      justify-content: space-between;
      align-items: center;
      gap: 6px;
      flex-wrap: wrap;
    }
    .pl-sum-trend-svg { width: 100%; height: 155px; display: block; }
    .pl-sum-cat-table {
      width: 100%;
      border-collapse: collapse;
      font-size: 0.76rem;
    }
    .pl-sum-cat-table th, .pl-sum-cat-table td {
      padding: 5px 6px;
      border-bottom: 1px solid var(--border-subtle);
      text-align: right;
      font-family: var(--font-mono);
    }
    .pl-sum-cat-table th:first-child, .pl-sum-cat-table td:first-child {
      text-align: left;
      font-family: inherit;
      font-weight: 600;
    }
    .pl-sum-cat-table tr:last-child td { border-bottom: 0; }
    .pl-sum-list-head {
      display: flex;
      flex-wrap: wrap;
      justify-content: space-between;
      align-items: center;
      gap: 8px;
    }
    .pl-sum-list {
      display: grid;
      gap: 6px;
      max-height: 310px;
      overflow-y: auto;
    }
    .pl-sum-row {
      display: flex;
      align-items: flex-start;
      gap: 9px;
      padding: 8px 10px;
      background: var(--bg);
      border: 1px solid var(--border-subtle);
      border-left: 3px solid var(--accent);
      border-radius: 8px;
      font-size: 0.8rem;
      min-width: 0;
    }
    .pl-sum-row.st-done { border-left-color: var(--green); background: var(--green-soft); }
    .pl-sum-row.st-done .pl-sum-row-title { text-decoration: line-through; opacity: 0.78; }
    .pl-sum-row.st-overdue { border-left-color: var(--red); background: var(--red-soft); }
    .pl-sum-row-main { flex: 1; min-width: 0; display: grid; gap: 3px; }
    .pl-sum-row-title { font-weight: 600; color: var(--text); overflow-wrap: break-word; }
    .pl-sum-row-meta { display: flex; flex-wrap: wrap; gap: 5px; align-items: center; font-size: 0.71rem; color: var(--muted); }
    @media (max-width: 1080px) {
      .pl-sum-kpis { grid-template-columns: repeat(3, minmax(0, 1fr)); }
      .pl-sum-charts-grid { grid-template-columns: 1fr; }
    }
    @media (max-width: 768px) {
      .pl-summary-panel { min-width: 0 !important; max-width: 100% !important; }
      .pl-sum-kpis { grid-template-columns: repeat(2, minmax(0, 1fr)); }
      .pl-sum-controls .segmented { flex-wrap: wrap; }
      .pl-sum-controls input[type="date"] { width: 100%; max-width: 165px; }
    }
  </style>
</head>
<body>
  <div class="app-shell">
    <div id="offline-banner" class="offline-banner" hidden>Offline — showing cached data. Changes sync when reconnected.</div>
    <!-- ==================== UNIFIED TOP BAR ==================== -->
    <header class="topbar">
      <div class="brand">
        <span class="brand-dot"></span>
        <h1>Task Studio</h1>
        <span class="brand-sub">Brainstorm · Diagrams · 30m Planner · Bookmarks</span>
      </div>

      <nav class="nav-tabs" role="tablist" aria-label="Workspace sections">
        <button type="button" class="nav-tab is-active" data-view="mindmap" onclick="switchView('mindmap')">
          Mind Map <span class="nav-count" id="nav-mm-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="diagrams" onclick="switchView('diagrams')">
          Diagrams <span class="nav-count" id="nav-dg-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="planner" onclick="switchView('planner')">
          Time Planner <span class="nav-count" id="nav-pl-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="batches" onclick="switchView('batches')">
          Batches <span class="nav-count" id="nav-bt-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="catalysts" onclick="switchView('catalysts')">
          Catalysts <span class="nav-count" id="nav-cat-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="prompts" onclick="switchView('prompts')">
          Prompts <span class="nav-count" id="nav-pr-count">0</span>
        </button>
        <button type="button" class="nav-tab" data-view="bookmarks" onclick="switchView('bookmarks')">
          Bookmarks <span class="nav-count" id="nav-bm-count">0</span>
        </button>
      </nav>

      <div class="topbar-right">
        <button type="button" id="sync-pill" class="sync-pill" data-state="loading" onclick="syncNow()" title="SQLite workspace sync status — click to check for updates">
          <span class="sync-dot"></span><span id="sync-pill-text">Sync…</span>
        </button>
        <select id="themeSelect" class="theme-sel" onchange="setTheme(this.value)" aria-label="Color theme">
          <option value="light">Light</option>
          <option value="warm">Warm Linen</option>
          <option value="dark">Dark Slate</option>
        </select>
        <button type="button" id="btn-install-pwa" class="install-pill" hidden onclick="installPwaApp()" title="Install Task Studio as an Android app">📲 Install</button>
        <button type="button" class="top-btn" id="btn-phone-pair" onclick="openPhoneModal()" title="Open on mobile via QR code">📱 Phone</button>
        <button type="button" class="top-btn" id="btn-desktop-alerts" onclick="enableDesktopAlerts()">Enable Alerts</button>
        <button type="button" class="top-btn" id="btn-logout" onclick="tsLogout()" hidden title="Sign out of Task Studio">Log out</button>
      </div>
    </header>

    <!-- ==================== VIEW 1: MIND MAP ==================== -->
    <section id="view-mindmap" class="view-pane">
      <div class="mm-layout">
        <aside class="panel files-panel" data-files-panel aria-label="Mind map and diagram files"></aside>
        <div class="panel mm-canvas-panel">
          <div class="mm-toolbar">
            <div class="mm-toolbar-group">
              <button type="button" class="btn btn-sm files-mobile-toggle" onclick="fsToggleDrawer()" title="Open saved files">Files</button>
              <button type="button" class="btn btn-sm" onclick="mmOpenNewModal()" title="Create a new mind map from a template">+ New Mind Map</button>
              <button type="button" class="btn btn-primary btn-sm" onclick="mmAddChild()">+ Subtopic <span class="kbd">Tab</span></button>
              <button type="button" class="btn btn-sm" onclick="mmAddSibling()">+ Sibling <span class="kbd">Enter</span></button>
              <button type="button" class="btn btn-sm" onclick="mmToggleKind()">Idea ↔ Task <span class="kbd">T</span></button>
              <button type="button" class="btn btn-sm" onclick="mmToggleDone()">Done <span class="kbd">Space</span></button>
              <button type="button" class="btn btn-sm" onclick="mmToggleFinalize()" title="Mark task finalized before sending to planner">Finalize</button>
              <button type="button" class="btn btn-success btn-sm" onclick="mmSendSelectedToPlanner()">Send → Planner</button>
              <button type="button" class="btn btn-primary btn-sm" onclick="mmOpenAiPrompt()" title="Generate a structured AI prompt from your mind map to paste into Gemini">AI Prompt</button>
              <button type="button" class="btn btn-sm" id="mm-undo-btn" onclick="mmUndo()" disabled title="Ctrl+Z">↶</button>
              <button type="button" class="btn btn-sm" id="mm-redo-btn" onclick="mmRedo()" disabled title="Ctrl+Y">↷</button>
            </div>
            <div class="mm-toolbar-group">
              <div class="segmented">
                <button type="button" class="seg-btn is-active" id="mm-lay-balanced" onclick="mmSetLayout('balanced')">Balanced</button>
                <button type="button" class="seg-btn" id="mm-lay-tree" onclick="mmSetLayout('tree')">Tree</button>
              </div>
              <div class="segmented">
                <button type="button" class="seg-btn is-active" id="mm-flt-all" onclick="mmSetFilter('all')">All</button>
                <button type="button" class="seg-btn" id="mm-flt-open" onclick="mmSetFilter('open')">Open</button>
                <button type="button" class="seg-btn" id="mm-flt-final" onclick="mmSetFilter('final')">Finalized</button>
                <button type="button" class="seg-btn" id="mm-flt-idea" onclick="mmSetFilter('idea')">Ideas</button>
              </div>
              <input type="search" id="mm-search" class="input" style="width:140px; min-height:28px; padding:3px 8px;" placeholder="Find topic…" oninput="mmSetSearch(this.value)" />
              <select id="mm-preset" class="select" style="width:130px; min-height:28px; padding:2px 6px;" onchange="mmLoadPreset(this)">
                <option value="">Template…</option>
                <option value="blank">Blank map</option>
                <option value="launch">Product launch</option>
                <option value="sprint">Weekly sprint</option>
              </select>
              <button type="button" class="btn btn-sm" onclick="mmExportMd()">Export .md</button>
              <button type="button" class="btn btn-sm" onclick="document.getElementById('mm-import-md').click()">Open .md</button>
              <input type="file" id="mm-import-md" accept=".md,.markdown,.txt" hidden onchange="mmImportMd(this)" />
            </div>
          </div>

          <div id="mm-viewport" class="mm-viewport" tabindex="0" aria-label="Interactive mind map canvas">
            <div id="mm-stage" class="mm-stage">
              <svg id="mm-edges" class="mm-edges"></svg>
              <div id="mm-nodes" class="mm-nodes"></div>
            </div>
            <div class="mm-hud-left">
              <button type="button" class="btn btn-xs" style="border:0;" onclick="mmAdjustZoom(-0.15)">−</button>
              <span id="mm-zoom-label" style="font-family:var(--font-mono); font-size:0.74rem; min-width:42px; text-align:center;">100%</span>
              <button type="button" class="btn btn-xs" style="border:0;" onclick="mmAdjustZoom(0.15)">+</button>
              <button type="button" class="btn btn-xs" style="border:0;" onclick="mmFitView()">Fit</button>
            </div>
            <div class="mm-hud-right">
              <span><span class="kbd">Dbl-Click</span> Full-box edit</span>
              <span><span class="kbd">Corner</span> Resize box</span>
              <span><span class="kbd">Tab</span> Child</span>
              <span><span class="kbd">Enter</span> Sibling</span>
              <span><span class="kbd">Drag</span> Reparent</span>
            </div>
          </div>
        </div>

        <aside class="panel mm-sidebar">
          <div class="sidebar-sec">
            <div class="sec-head">
              <h3 class="sec-title">Brainstorm Progress</h3>
              <span class="pill pill-green" id="mm-prog-pill">0%</span>
            </div>
            <div class="kpi-mini-row">
              <div class="kpi-mini"><strong id="mm-stat-done">0</strong><span>Done</span></div>
              <div class="kpi-mini"><strong id="mm-stat-open">0</strong><span>Open Tasks</span></div>
              <div class="kpi-mini"><strong id="mm-stat-ideas">0</strong><span>Ideas</span></div>
            </div>
            <div class="progress-bar"><div id="mm-prog-fill" class="progress-fill" style="width:0%"></div></div>
          </div>

          <div class="sidebar-sec">
            <div class="sec-head">
              <h3 class="sec-title">Selected Box</h3>
              <span class="pill" id="mm-insp-depth">Root</span>
            </div>
            <div class="field">
              <label class="field-label" for="mm-insp-title">Title (or double-click box on canvas)</label>
              <textarea id="mm-insp-title" class="textarea" rows="2" oninput="mmInspUpdateTitle(this.value)"></textarea>
            </div>
            <div class="row-2">
              <div class="field">
                <label class="field-label" for="mm-insp-kind">Kind</label>
                <select id="mm-insp-kind" class="select" onchange="mmInspUpdateKind(this.value)">
                  <option value="idea">Brainstorm Idea</option>
                  <option value="todo">Task (Todo)</option>
                </select>
              </div>
              <div class="field">
                <label class="field-label" for="mm-insp-prio">Priority</label>
                <select id="mm-insp-prio" class="select" onchange="mmInspUpdatePrio(this.value)">
                  <option value="none">None</option>
                  <option value="low">Low</option>
                  <option value="medium">Medium</option>
                  <option value="high">High</option>
                </select>
              </div>
            </div>
            <div class="row-3">
              <div class="field">
                <label class="field-label" for="mm-insp-w">Box Width</label>
                <input id="mm-insp-w" type="number" class="input" min="110" max="700" step="10" placeholder="Auto" onchange="mmInspUpdateSize()" />
              </div>
              <div class="field">
                <label class="field-label" for="mm-insp-h">Box Height</label>
                <input id="mm-insp-h" type="number" class="input" min="38" max="420" step="6" placeholder="Auto" onchange="mmInspUpdateSize()" />
              </div>
              <div class="field" style="align-self:end;">
                <button type="button" class="btn btn-sm" style="width:100%;" onclick="mmResetSelectedSize()">Auto Size</button>
              </div>
            </div>
            <div class="field">
              <div style="display:flex; justify-content:space-between; align-items:center;">
                <label class="field-label" for="mm-insp-notes" style="margin:0;">Notes</label>
                <button type="button" class="btn btn-xs" onclick="mmOpenNotesModal(mmSelId)" title="Open notes in a resizable pop-up box">⤢ Pop-up</button>
              </div>
              <textarea id="mm-insp-notes" class="textarea" rows="2" oninput="mmInspUpdateNotes(this.value)"></textarea>
            </div>
            <div style="display:flex; flex-wrap:wrap; gap:5px;">
              <button type="button" class="btn btn-sm" id="mm-insp-final-btn" onclick="mmToggleFinalize()">Mark Finalized</button>
              <button type="button" class="btn btn-success btn-sm" onclick="mmSendSelectedToPlanner()">Send → Planner</button>
              <button type="button" class="btn btn-primary btn-sm" onclick="mmOpenAiPrompt('selected')">AI Prompt</button>
              <button type="button" class="btn btn-sm" onclick="mmMoveSibling(-1)" id="mm-insp-up">↑</button>
              <button type="button" class="btn btn-sm" onclick="mmMoveSibling(1)" id="mm-insp-down">↓</button>
              <button type="button" class="btn btn-danger btn-sm" id="mm-insp-del" onclick="mmDeleteSelected()">Delete</button>
            </div>
          </div>

          <div class="sidebar-sec">
            <div class="sec-head">
              <h3 class="sec-title">Tasks &amp; Send Queue</h3>
              <button type="button" class="btn btn-success btn-xs" onclick="mmSendAllFinalized()" title="Send all finalized tasks to planner">Send Finalized</button>
            </div>
            <div id="mm-checklist" class="mm-checklist"></div>
          </div>
        </aside>
      </div>
    </section>

    <!-- ==================== VIEW 2: DIAGRAMS (DRAWING DESIGN) ==================== -->
    <section id="view-diagrams" class="view-pane" hidden>
      <div class="dg-layout">
        <div class="panel dg-toolbar">
          <div>
            <strong>Drawing Design &amp; Flow Diagrams</strong>
            <div style="font-size:0.78rem; color:var(--muted);">Double-click any box to edit at <strong>full length &amp; breadth</strong>. Drag the bottom-right corner to resize.</div>
          </div>
          <div style="display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
            <button type="button" class="btn btn-sm files-mobile-toggle" onclick="fsToggleDrawer()" title="Open saved files">Files</button>
            <button type="button" class="btn btn-primary btn-sm" onclick="dgAddNode('block')">+ Block</button>
            <button type="button" class="btn btn-sm" onclick="dgAddNode('component')">+ Component</button>
            <button type="button" class="btn btn-sm" onclick="dgAddNode('decision')">+ Decision</button>
            <button type="button" class="btn btn-sm" onclick="dgAddNode('database')">+ Data Store</button>
            <button type="button" class="btn btn-sm" id="dg-btn-connect" onclick="dgToggleConnect()">Connect</button>
            <button type="button" class="btn btn-sm" onclick="dgStartInlineEdit()">Edit Box Text</button>
            <button type="button" class="btn btn-sm" id="dg-undo-btn" onclick="dgUndo()" disabled title="Undo (Ctrl+Z)">↶</button>
            <button type="button" class="btn btn-sm" id="dg-redo-btn" onclick="dgRedo()" disabled title="Redo (Ctrl+Y)">↷</button>
            <button type="button" class="btn btn-danger btn-sm" onclick="dgRemoveSelected()" title="Delete selected (Del)">Delete</button>
            <button type="button" class="btn btn-sm" onclick="dgExportJson()" title="Save design diagram as JSON with custom filename">Save .json</button>
            <button type="button" class="btn btn-sm" onclick="dgExportMermaid()" title="Save Mermaid flowchart with custom filename">Export .mmd</button>
            <button type="button" class="btn btn-sm" onclick="document.getElementById('dg-import-json').click()" title="Open saved diagram JSON">Open</button>
            <input type="file" id="dg-import-json" accept=".json" hidden onchange="dgImportJson(this)" />
          </div>
        </div>

        <div class="dg-grid">
          <aside class="panel files-panel" data-files-panel aria-label="Mind map and diagram files"></aside>
          <div class="panel dg-canvas-panel">
            <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap;">
              <strong style="font-size:0.86rem;">Canvas</strong>
              <span id="dg-status" style="font-size:0.78rem; color:#c8c2cc;">Add a box or double-click to edit</span>
            </div>
            <div class="dg-canvas-scroll">
              <div id="dg-canvas" class="dg-canvas">
                <svg id="dg-edges" class="dg-edges">
                  <defs>
                    <marker id="dg-arrow" markerWidth="10" markerHeight="8" refX="9" refY="4" orient="auto" markerUnits="userSpaceOnUse">
                      <path d="M0,0 L10,4 L0,8 z"></path>
                    </marker>
                  </defs>
                </svg>
                <div id="dg-nodes" class="dg-nodes"></div>
              </div>
            </div>
            <div id="dg-edge-list" class="dg-edge-list"></div>
          </div>

          <aside class="panel dg-side-panel">
            <h3 class="sec-title">Selected Drawing Box</h3>
            <div class="field">
              <label class="field-label" for="dg-insp-label">Box Label</label>
              <textarea id="dg-insp-label" class="textarea" rows="3" placeholder="Select a box…" oninput="dgInspUpdateLabel(this.value)" disabled></textarea>
            </div>
            <div class="row-2">
              <div class="field">
                <label class="field-label" for="dg-insp-shape">Shape</label>
                <select id="dg-insp-shape" class="select" onchange="dgInspUpdateShape(this.value)" disabled>
                  <option value="block">Block</option>
                  <option value="component">Component</option>
                  <option value="decision">Decision</option>
                  <option value="database">Data Store</option>
                </select>
              </div>
              <div class="field">
                <label class="field-label" for="dg-edge-label">Next Link Label</label>
                <input id="dg-edge-label" class="input" type="text" placeholder="Optional" />
              </div>
            </div>
            <div class="row-3">
              <div class="field">
                <label class="field-label" for="dg-insp-w">Width (px)</label>
                <input id="dg-insp-w" type="number" class="input" min="100" max="800" step="10" onchange="dgInspUpdateSize()" disabled />
              </div>
              <div class="field">
                <label class="field-label" for="dg-insp-h">Height (px)</label>
                <input id="dg-insp-h" type="number" class="input" min="44" max="500" step="8" onchange="dgInspUpdateSize()" disabled />
              </div>
              <div class="field" style="align-self:end;">
                <button type="button" class="btn btn-sm" style="width:100%;" onclick="dgResetSize()">Default</button>
              </div>
            </div>

            <div style="border-top:1px solid var(--border-subtle); padding-top:10px; display:grid; gap:6px;">
              <div class="sec-head">
                <strong style="font-size:0.84rem;">Mermaid Source</strong>
                <select id="dg-dir" class="select" style="width:120px; min-height:28px;" onchange="dgUpdateDir(this.value)">
                  <option value="LR">Left → Right</option>
                  <option value="TD">Top → Down</option>
                  <option value="RL">Right → Left</option>
                  <option value="BT">Bottom → Top</option>
                </select>
              </div>
              <textarea id="dg-mermaid" class="textarea dg-code" spellcheck="false"></textarea>
              <button type="button" class="btn btn-primary btn-sm" onclick="dgImportMermaid()">Draw from Code</button>
            </div>
          </aside>
        </div>
      </div>
    </section>

    <!-- ==================== VIEW 3: TIME PLANNER ==================== -->
    <section id="view-planner" class="view-pane" hidden>
      <div class="pl-top-strip">
        <div class="pl-clock-wrap">
          <svg class="pl-analog-svg" viewBox="0 0 160 160" aria-label="Live analog clock">
            <circle class="pl-clock-ring-bg" cx="80" cy="80" r="74"></circle>
            <circle id="pl-clock-day-arc" class="pl-clock-ring-prog" cx="80" cy="80" r="74" stroke-dasharray="464.96" stroke-dashoffset="464.96"></circle>
            <circle class="pl-clock-face" cx="80" cy="80" r="66"></circle>
            <g id="pl-clock-ticks"></g>
            <text class="pl-clock-num" x="80" y="29">12</text>
            <text class="pl-clock-num" x="131" y="80">3</text>
            <text class="pl-clock-num" x="80" y="131">6</text>
            <text class="pl-clock-num" x="29" y="80">9</text>
            <line id="pl-hand-hour" class="pl-hand-hour" x1="80" y1="80" x2="80" y2="45"></line>
            <line id="pl-hand-min" class="pl-hand-min" x1="80" y1="80" x2="80" y2="30"></line>
            <line id="pl-hand-sec" class="pl-hand-sec" x1="80" y1="92" x2="80" y2="24"></line>
            <circle class="pl-clock-hub" cx="80" cy="80" r="4.5"></circle>
          </svg>
          <div class="pl-digital-block">
            <div class="pl-digital-time" id="pl-kpi-clock">--:--:--</div>
            <div class="pl-digital-date" id="pl-kpi-date">--</div>
            <div class="pl-digital-tz" id="pl-kpi-tz">Local time</div>
            <div class="pl-day-pct" id="pl-kpi-day-pct">Day 0% complete</div>
          </div>
        </div>

        <div class="pl-day-sched">
          <div class="pl-day-sched-head">
            <div class="pl-day-sched-title">
              <span>Day Schedule</span>
              <span class="pl-day-sched-summary">
                <span class="pill pill-green" id="pl-kpi-tasks">0 / 0</span>
                <span class="pill pill-blue" id="pl-kpi-blocked">0.0 hrs</span>
                <span class="pill pill-amber" id="pl-kpi-rems">0 armed</span>
                <span id="pl-kpi-blocked-sub" hidden>0 of 48 slots reserved</span>
              </span>
            </div>
            <div class="pl-day-sched-actions">
              <button type="button" class="btn btn-xs btn-primary" onclick="focusOpen()" title="Open Pomodoro Focus Timer">⏱ Focus</button>
              <button type="button" class="btn btn-xs" onclick="plOpenSummary()" title="Open Daily / Weekly / Monthly Task Summary">📋 Summary</button>
              <button type="button" class="btn btn-xs" id="pl-sound-btn" onclick="plToggleSound()">Sound: On</button>
              <button type="button" class="btn btn-xs" onclick="plTestAlert()">Test Chime</button>
              <button type="button" class="btn btn-xs" onclick="plExportCsv()">CSV</button>
              <button type="button" class="btn btn-xs" onclick="plExportIcs()" title="Export scheduled tasks as .ics for Google Calendar, Apple Calendar, or Outlook">Export .ics</button>
            </div>
          </div>
          <div id="pl-day-cards" class="pl-day-cards"></div>
          <div style="font-size:0.74rem; color:var(--muted); display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
            <strong style="color:var(--text-secondary);">Now / Next:</strong>
            <span id="pl-kpi-now-title" style="font-weight:600; color:var(--text);">Clear schedule</span>
            <span>·</span>
            <span id="pl-kpi-next">No upcoming tasks today</span>
          </div>
        </div>
      </div>

      <details class="pl-analytics-strip" id="pl-analytics-details">
        <summary class="pl-analytics-summary">
          <span>📊 Focus &amp; Velocity Analytics</span>
          <span class="pl-analytics-badges">
            <span class="pill pill-green" id="pl-an-rate-pill">0% done</span>
            <span class="pill pill-blue" id="pl-an-focus-pill">0m focused today</span>
            <span class="pill pill-amber" id="pl-an-streak-pill">0d streak</span>
          </span>
        </summary>
        <div class="pl-analytics-body">
          <div class="pl-stat-box"><strong id="pl-an-rate">0%</strong><span>Completion Rate</span></div>
          <div class="pl-stat-box"><strong id="pl-an-focus-today">0m</strong><span>Focus Minutes Today</span></div>
          <div class="pl-stat-box"><strong id="pl-an-streak">0 days</strong><span>Active Streak</span></div>
          <div class="pl-stat-box"><strong id="pl-an-hrs-week">0.0h</strong><span>Planned Hours (All)</span></div>
          <div class="pl-chart-box">
            <div style="font-size:0.71rem; font-weight:700; color:var(--muted); margin-bottom:4px;">Hours by Category</div>
            <svg id="pl-an-chart" viewBox="0 0 320 96" aria-label="Planned hours by category chart"></svg>
          </div>
        </div>
      </details>

      <details class="pl-summary-panel" id="pl-summary-details">
        <summary class="pl-summary-summary">
          <span>📋 Task Summary Report (Date / Weekly / Monthly)</span>
          <span class="pl-analytics-badges">
            <span class="pill" id="pl-sum-range-pill">Today</span>
            <span class="pill pill-blue" id="pl-sum-open-pill">0 open</span>
            <span class="pill pill-green" id="pl-sum-done-pill">0 done</span>
            <span class="pill pill-red" id="pl-sum-over-pill">0 overdue</span>
          </span>
        </summary>
        <div class="pl-sum-body">
          <div class="pl-sum-toolbar">
            <div class="pl-sum-controls">
              <div class="segmented" role="tablist" aria-label="Summary period">
                <button type="button" class="seg-btn is-active" id="pl-sum-m-date" onclick="plSumSetMode('date')">Date</button>
                <button type="button" class="seg-btn" id="pl-sum-m-week" onclick="plSumSetMode('week')">Weekly</button>
                <button type="button" class="seg-btn" id="pl-sum-m-month" onclick="plSumSetMode('month')">Monthly</button>
                <button type="button" class="seg-btn" id="pl-sum-m-range" onclick="plSumSetMode('range')">Range</button>
              </div>
              <span class="pl-sum-nav-group" style="display:inline-flex; flex-wrap:wrap; align-items:center; gap:5px;">
                <button type="button" class="btn btn-xs" id="pl-sum-prev" onclick="plSumShift(-1)" title="Previous period">◀</button>
                <input id="pl-sum-date" type="date" class="input" style="width:146px; padding:4px 7px; font-size:0.78rem;" onchange="plSumOnDateChange()" aria-label="Summary reference date" />
                <span id="pl-sum-range-inputs" hidden style="display:inline-flex; gap:4px; align-items:center; flex-wrap:wrap;">
                  <input id="pl-sum-from" type="date" class="input" style="width:140px; padding:4px 7px; font-size:0.78rem;" onchange="plRenderSummary()" aria-label="From date" />
                  <span style="font-size:0.75rem; color:var(--muted);">to</span>
                  <input id="pl-sum-to" type="date" class="input" style="width:140px; padding:4px 7px; font-size:0.78rem;" onchange="plRenderSummary()" aria-label="To date" />
                </span>
                <button type="button" class="btn btn-xs" id="pl-sum-next" onclick="plSumShift(1)" title="Next period">▶</button>
                <button type="button" class="btn btn-xs" onclick="plSumJumpToday()">Today</button>
              </span>
            </div>
            <div class="pl-sum-controls">
              <label style="display:inline-flex; align-items:center; gap:5px; font-size:0.75rem; color:var(--muted); cursor:pointer;">
                <input type="checkbox" id="pl-sum-inc-backlog" onchange="plRenderSummary()" /> Include backlog
              </label>
              <button type="button" class="btn btn-xs" onclick="plSumCopyReport()" title="Copy formatted report for Slack, WhatsApp, or email">Copy Report</button>
              <button type="button" class="btn btn-xs" onclick="plSumExportCsv()" title="Export summary tasks as CSV">CSV</button>
              <button type="button" class="btn btn-xs" onclick="plSumExportMd()" title="Export summary report as Markdown">.md</button>
            </div>
          </div>

          <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap; font-size:0.78rem;">
            <strong id="pl-sum-heading" style="color:var(--text);">Selected Date</strong>
            <span id="pl-sum-backlog-note" style="color:var(--muted); font-size:0.73rem;"></span>
          </div>

          <div class="pl-sum-kpis">
            <div class="pl-sum-kpi"><strong id="pl-sum-k-total">0</strong><span>Total Tasks</span><small id="pl-sum-k-total-h">0.0h planned</small></div>
            <div class="pl-sum-kpi k-blue"><strong id="pl-sum-k-open">0</strong><span>Open (Active)</span><small id="pl-sum-k-open-h">0.0h left</small></div>
            <div class="pl-sum-kpi k-green"><strong id="pl-sum-k-done">0</strong><span>Completed</span><small id="pl-sum-k-rate">0% rate</small></div>
            <div class="pl-sum-kpi k-red"><strong id="pl-sum-k-over">0</strong><span>Overdue</span><small id="pl-sum-k-over-h">0.0h past due</small></div>
            <div class="pl-sum-kpi k-amber"><strong id="pl-sum-k-high">0</strong><span>High Priority</span><small id="pl-sum-k-high-sub">0 open / 0 done</small></div>
            <div class="pl-sum-kpi k-purple"><strong id="pl-sum-k-focus">0m</strong><span>Focus Logged</span><small id="pl-sum-k-focus-sub">0 session(s)</small></div>
          </div>

          <div class="pl-sum-progress" aria-label="Task status distribution">
            <i id="pl-sum-bar-done" style="width:0%; background:var(--green);" title="Completed"></i>
            <i id="pl-sum-bar-open" style="width:0%; background:var(--accent);" title="Open"></i>
            <i id="pl-sum-bar-over" style="width:0%; background:var(--red);" title="Overdue"></i>
          </div>

          <div class="pl-sum-charts-grid">
            <div class="pl-sum-box">
              <div class="pl-sum-box-title">
                <span id="pl-sum-chart-title">Status Breakdown</span>
                <span style="display:inline-flex; gap:8px; font-weight:600; font-size:0.69rem;">
                  <span><i class="cat-legend-dot" style="background:var(--green);"></i>Done</span>
                  <span><i class="cat-legend-dot" style="background:var(--accent);"></i>Open</span>
                  <span><i class="cat-legend-dot" style="background:var(--red);"></i>Overdue</span>
                </span>
              </div>
              <svg id="pl-sum-trend-svg" class="pl-sum-trend-svg" viewBox="0 0 420 155" aria-label="Task summary trend chart"></svg>
            </div>
            <div class="pl-sum-box">
              <div class="pl-sum-box-title"><span>By Category</span></div>
              <div id="pl-sum-cat-wrap"></div>
            </div>
          </div>

          <div class="pl-sum-list-head">
            <div class="segmented">
              <button type="button" class="seg-btn is-active" id="pl-sum-f-all" onclick="plSumSetFilter('all')">All</button>
              <button type="button" class="seg-btn" id="pl-sum-f-open" onclick="plSumSetFilter('open')">Open</button>
              <button type="button" class="seg-btn" id="pl-sum-f-done" onclick="plSumSetFilter('done')">Completed</button>
              <button type="button" class="seg-btn is-overdue-btn" id="pl-sum-f-overdue" onclick="plSumSetFilter('overdue')">Overdue</button>
              <button type="button" class="seg-btn" id="pl-sum-f-high" onclick="plSumSetFilter('high')">High</button>
            </div>
            <span id="pl-sum-list-count" style="font-size:0.74rem; color:var(--muted);">0 tasks</span>
          </div>
          <div id="pl-sum-list" class="pl-sum-list"></div>
        </div>
      </details>

      <div id="pl-alerts" class="pl-alerts" aria-live="assertive"></div>

      <div class="pl-grid">
        <!-- Left column: Add task, backlog, reminders, world clock -->
        <div class="pl-left">
          <div class="panel pl-card">
            <div class="sec-head">
              <div class="segmented">
                <button type="button" class="seg-btn is-active" id="pl-tab-todos" onclick="plSwitchLeft('todos')">Tasks</button>
                <button type="button" class="seg-btn" id="pl-tab-rems" onclick="plSwitchLeft('rems')">Reminders</button>
                <button type="button" class="seg-btn" id="pl-tab-time" onclick="plSwitchLeft('time')">Clocks &amp; TZ</button>
              </div>
              <button type="button" class="btn btn-xs" onclick="plLoadSample()">Sample Day</button>
            </div>

            <!-- Tasks Sub-tab -->
            <div id="pl-left-todos" style="display:grid; gap:10px;">
              <form onsubmit="plAddTodo(event)" style="display:grid; gap:8px; background:var(--surface-alt); padding:10px; border-radius:8px; border:1px solid var(--border-subtle);">
                <div class="field">
                  <label class="field-label" for="pl-new-title">New Task</label>
                  <input id="pl-new-title" class="input" required placeholder="e.g., Deep dive architecture review" />
                </div>
                <div class="row-2">
                  <div class="field">
                    <label class="field-label" for="pl-new-dur">Duration (30m step, no cap)</label>
                    <div class="dur-stepper">
                      <button type="button" class="btn btn-xs" onclick="plStepDuration('pl-new-dur', -1, 'pl-new-dur-custom')" title="Subtract 30 min">−30m</button>
                      <select id="pl-new-dur" class="select" onchange="plOnDurSelectChange('pl-new-dur', 'pl-new-dur-custom')">
                        <!-- Populated 30m to 5h + Custom -->
                      </select>
                      <button type="button" class="btn btn-xs" onclick="plStepDuration('pl-new-dur', 1, 'pl-new-dur-custom')" title="Add 30 min">+30m</button>
                    </div>
                    <div id="pl-new-dur-custom-wrap" class="dur-custom-wrap" hidden>
                      <input id="pl-new-dur-custom" type="number" class="input" min="30" step="30" value="330" />
                      <span style="font-size:0.76rem; color:var(--muted);">minutes (multiple of 30)</span>
                    </div>
                  </div>
                  <div class="field">
                    <label class="field-label" for="pl-new-slot">Start Slot (30m)</label>
                    <select id="pl-new-slot" class="select"></select>
                  </div>
                </div>
                <div class="row-3">
                  <div class="field">
                    <label class="field-label" for="pl-new-prio">Priority</label>
                    <select id="pl-new-prio" class="select">
                      <option value="normal">Normal</option>
                      <option value="high">High</option>
                      <option value="low">Low</option>
                    </select>
                  </div>
                  <div class="field">
                    <label class="field-label" for="pl-new-cat">Category</label>
                    <select id="pl-new-cat" class="select">
                      <option value="deep-work">Deep Work</option>
                      <option value="meeting">Meeting</option>
                      <option value="admin">Admin</option>
                      <option value="personal">Personal</option>
                    </select>
                  </div>
                  <div class="field">
                    <label class="field-label" for="pl-new-lead">Alert Lead</label>
                    <select id="pl-new-lead" class="select">
                      <option value="0">At start</option>
                      <option value="5">5m before</option>
                      <option value="10" selected>10m before</option>
                      <option value="15">15m before</option>
                      <option value="30">30m before</option>
                    </select>
                  </div>
                </div>
                <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap;">
                  <div style="display:flex; align-items:center; gap:10px; flex-wrap:wrap;">
                    <label style="display:inline-flex; align-items:center; gap:6px; font-size:0.82rem; cursor:pointer;">
                      <input type="checkbox" id="pl-new-rem" checked /> Reminder
                    </label>
                    <select id="pl-new-repeat" class="select" style="width:auto; padding:3px 7px; font-size:0.78rem;" title="Repeat schedule when completed" aria-label="Recurrence rule">
                      <option value="none">No repeat</option>
                      <option value="daily">↻ Daily</option>
                      <option value="weekdays">↻ Weekdays</option>
                      <option value="weekly">↻ Weekly</option>
                    </select>
                  </div>
                  <button type="submit" class="btn btn-primary btn-sm">+ Add Task</button>
                </div>
              </form>

              <div class="pl-smart-bar">
                <strong style="color:var(--text-secondary);">Smart:</strong>
                <button type="button" class="btn btn-xs btn-primary" onclick="plAutoScheduleBacklog()" title="Auto-pack unscheduled backlog tasks into open 30-min slots on the selected date">⚡ Auto-Plan Backlog</button>
                <button type="button" class="btn btn-xs" onclick="plRolloverOverdue()" title="Move all overdue tasks into the next open slots today">↪ Roll Over Overdue</button>
                <button type="button" class="btn btn-xs" onclick="focusOpen()" title="Launch Pomodoro Focus Timer">⏱ Focus Mode</button>
              </div>

              <div style="display:flex; flex-wrap:wrap; gap:6px; align-items:center; justify-content:space-between;">
                <div class="segmented">
                  <button type="button" class="seg-btn is-active" id="pl-flt-all" onclick="plSetFilter('all')">All</button>
                  <button type="button" class="seg-btn" id="pl-flt-open" onclick="plSetFilter('active')">Open</button>
                  <button type="button" class="seg-btn" id="pl-flt-sched" onclick="plSetFilter('scheduled')">Scheduled</button>
                  <button type="button" class="seg-btn" id="pl-flt-unsched" onclick="plSetFilter('unscheduled')">Backlog</button>
                  <button type="button" class="seg-btn is-overdue-btn" id="pl-flt-overdue" onclick="plSetFilter('overdue')">Overdue</button>
                  <button type="button" class="seg-btn" id="pl-flt-done" onclick="plSetFilter('done')">Done</button>
                </div>
                <button type="button" class="btn btn-xs btn-danger" onclick="plClearDone()">Clear Done</button>
              </div>
              <div style="display:grid; gap:6px;">
                <input id="pl-search" type="search" class="input" placeholder="Search by title, priority, or category…" oninput="plRenderTodos()" />
                <div class="row-2" style="gap:6px;">
                  <select id="pl-flt-prio" class="select" onchange="plRenderTodos()" aria-label="Filter by priority">
                    <option value="">All Priorities</option>
                    <option value="high">High Priority</option>
                    <option value="normal">Normal Priority</option>
                    <option value="low">Low Priority</option>
                  </select>
                  <select id="pl-flt-cat" class="select" onchange="plRenderTodos()" aria-label="Filter by category">
                    <option value="">All Categories</option>
                    <option value="deep-work">Deep Work</option>
                    <option value="meeting">Meeting</option>
                    <option value="admin">Admin</option>
                    <option value="personal">Personal</option>
                    <option value="overdue">Overdue</option>
                  </select>
                </div>
              </div>
              <div id="pl-todo-list" class="pl-todo-list"></div>
            </div>

            <!-- Reminders Sub-tab -->
            <div id="pl-left-rems" hidden style="display:grid; gap:8px;">
              <div class="row-2">
                <div class="field">
                  <label class="field-label" for="pl-tone">Chime Tone</label>
                  <select id="pl-tone" class="select" onchange="plUpdateSetting('tone', this.value)">
                    <option value="dual-chime">Dual Chime</option>
                    <option value="soft-bell">Soft Bell</option>
                    <option value="crisp-pulse">Crisp Pulse</option>
                    <option value="gentle-triad">Gentle Triad</option>
                  </select>
                </div>
                <div class="field">
                  <label class="field-label" for="pl-vol">Volume (<span id="pl-vol-lbl">65</span>%)</label>
                  <input id="pl-vol" type="range" min="0" max="100" step="5" value="65" oninput="plUpdateVol(this.value)" />
                </div>
              </div>
              <div id="pl-rem-queue" style="display:grid; gap:6px; max-height:420px; overflow-y:auto;"></div>
            </div>

            <!-- World Clock & TZ Sub-tab -->
            <div id="pl-left-time" hidden style="display:grid; gap:10px;">
              <div id="pl-wc-strip" class="wc-strip"></div>
              <form onsubmit="plConvertTz(event)" style="display:grid; gap:8px; background:var(--surface-alt); padding:10px; border-radius:8px;">
                <strong style="font-size:0.82rem;">Time Zone Converter</strong>
                <div class="row-2">
                  <input id="tz-date" type="date" class="input" required />
                  <input id="tz-time" type="time" class="input" required />
                </div>
                <div class="row-2">
                  <select id="tz-src" class="select">
                    <option value="Asia/Kolkata" selected>India (Kolkata)</option>
                    <option value="America/New_York">New York</option>
                    <option value="Europe/London">London</option>
                    <option value="UTC">UTC</option>
                    <option value="Asia/Singapore">Singapore</option>
                    <option value="Asia/Tokyo">Tokyo</option>
                  </select>
                  <select id="tz-dst" class="select">
                    <option value="America/New_York" selected>New York</option>
                    <option value="Europe/London">London</option>
                    <option value="UTC">UTC</option>
                    <option value="Asia/Kolkata">India (Kolkata)</option>
                    <option value="Asia/Singapore">Singapore</option>
                    <option value="Asia/Tokyo">Tokyo</option>
                  </select>
                </div>
                <button type="submit" class="btn btn-primary btn-sm">Convert</button>
                <div id="tz-result" style="font-size:0.82rem; font-weight:600; color:var(--accent);"></div>
              </form>
            </div>
          </div>
        </div>

        <!-- Right column: 30-min Calendar Grid -->
        <div class="panel" style="overflow:hidden;">
          <div class="pl-cal-toolbar">
            <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
              <button type="button" class="btn btn-sm" onclick="plShiftDate(-1)">◀</button>
              <input id="pl-date" type="date" class="input" style="width:155px;" onchange="plSetDate(this.value)" />
              <button type="button" class="btn btn-sm" onclick="plJumpToday()">Today</button>
              <button type="button" class="btn btn-sm" onclick="plShiftDate(1)">▶</button>
              <strong id="pl-day-heading" style="margin-left:6px; font-size:0.95rem;"></strong>
            </div>
            <select id="pl-range" class="select" style="width:190px;" onchange="plSetRange(this.value)">
              <option value="workday">Day Focus (06:00–22:00)</option>
              <option value="full">Full 24 Hours (00:00–23:30)</option>
            </select>
          </div>
          <div id="pl-pick-banner" class="pl-banner" style="margin:0 12px 8px;" hidden>
            <span id="pl-pick-text">Select any 30-min slot to schedule</span>
            <button type="button" class="btn btn-sm" onclick="plCancelPick()">Cancel</button>
          </div>
          <div id="pl-slots" class="pl-slots"></div>
        </div>
      </div>
    </section>

    <!-- ==================== VIEW 5: BATCH TRACKER ==================== -->
    <section id="view-batches" class="view-pane" hidden>
      <div class="bm-header">
        <div>
          <h2 style="margin:0; font-size:1.15rem;">Batch Clock Tracker</h2>
          <div style="font-size:0.8rem; color:var(--muted);">Pin batch start/end times on a 24-hour clock, flag delays or issues, and track requests, portfolios &amp; trades.</div>
        </div>
        <div style="display:flex; gap:6px; flex-wrap:wrap; align-items:center;">
          <span class="pill pill-blue" id="bt-live-clock" style="font-family:var(--font-mono);">--:-- AM</span>
          <button type="button" class="btn btn-primary btn-sm" onclick="btOpenModal()">+ Add Batch</button>
          <button type="button" class="btn btn-sm" onclick="btLoadSample()">Load Samples</button>
          <button type="button" class="btn btn-sm" onclick="btExportCsv()">Export CSV</button>
        </div>
      </div>

      <div class="bt-kpis">
        <div class="bt-kpi"><strong id="bt-kpi-total">0</strong><span>Total Batches</span></div>
        <div class="bt-kpi"><strong id="bt-kpi-running">0</strong><span>Running</span></div>
        <div class="bt-kpi kpi-green"><strong id="bt-kpi-done">0</strong><span>Completed</span></div>
        <div class="bt-kpi kpi-amber"><strong id="bt-kpi-delayed">0</strong><span>Delayed</span></div>
        <div class="bt-kpi kpi-red"><strong id="bt-kpi-issues">0</strong><span>With Issues</span></div>
        <div class="bt-kpi"><strong id="bt-kpi-vol">0</strong><span>Total Requests / Trades</span></div>
      </div>

      <div class="panel bt-timeline-panel">
        <div class="sec-head">
          <strong style="font-size:0.88rem;">24-Hour Pinned Clock Timeline (AM / PM)</strong>
          <div style="display:flex; gap:6px; flex-wrap:wrap; font-size:0.7rem;">
            <span class="pill">■ Scheduled</span>
            <span class="pill pill-blue">■ Running</span>
            <span class="pill pill-green">■ Completed</span>
            <span class="pill pill-amber">■ Delayed</span>
            <span class="pill pill-red">■ Issue</span>
            <span style="color:var(--red); font-weight:700;">│ Now</span>
          </div>
        </div>
        <div id="bt-timeline"></div>
      </div>

      <div class="bm-filter-bar">
        <div class="segmented">
          <button type="button" class="seg-btn is-active" id="bt-flt-all" onclick="btSetFilter('all')">All</button>
          <button type="button" class="seg-btn" id="bt-flt-pinned" onclick="btSetFilter('pinned')">Pinned</button>
          <button type="button" class="seg-btn" id="bt-flt-running" onclick="btSetFilter('running')">Running</button>
          <button type="button" class="seg-btn" id="bt-flt-delayed" onclick="btSetFilter('delayed')">Delayed</button>
          <button type="button" class="seg-btn" id="bt-flt-issue" onclick="btSetFilter('issue')">Issues</button>
          <button type="button" class="seg-btn" id="bt-flt-completed" onclick="btSetFilter('completed')">Completed</button>
        </div>
        <input id="bt-search" type="search" class="input" style="max-width:280px;" placeholder="Search batch name, issue, notes…" oninput="btRender()" />
      </div>

      <div id="bt-list" class="bt-list"></div>
    </section>

    <!-- ==================== VIEW 6: STOCK INFLECTION & CATALYST TRACKER ==================== -->
    <section id="view-catalysts" class="view-pane" hidden>
      <div class="cat-kpis">
        <div class="cat-kpi"><strong id="cat-kpi-total">0</strong><span>Tracked Companies</span></div>
        <div class="cat-kpi"><strong id="cat-kpi-pending">0</strong><span>Pending Checkpoints</span></div>
        <div class="cat-kpi k-green"><strong id="cat-kpi-verified">0</strong><span>Verified</span></div>
        <div class="cat-kpi k-amber"><strong id="cat-kpi-delayed">0</strong><span>Delayed</span></div>
        <div class="cat-kpi k-red"><strong id="cat-kpi-missed">0</strong><span>Missed</span></div>
      </div>

      <div id="cat-alerts-banner" class="cat-alerts-banner" hidden></div>

      <div class="panel" style="padding:14px 16px;">
        <div class="pr-toolbar">
          <div>
            <strong style="font-size:1rem;">Inflection &amp; Catalyst Tracker</strong>
            <div style="font-size:0.78rem; color:var(--muted);">Stored in dedicated SQLite database (<code>catalysts.db</code>) — isolated from bookmarks &amp; tasks.</div>
          </div>
          <div style="display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
            <div class="segmented" role="tablist" aria-label="Catalyst view mode">
              <button type="button" class="seg-btn is-active" id="cat-vm-cards" onclick="catSetViewMode('cards')">Cards</button>
              <button type="button" class="seg-btn" id="cat-vm-roadmap" onclick="catSetViewMode('roadmap')">Roadmap</button>
              <button type="button" class="seg-btn" id="cat-vm-matrix" onclick="catSetViewMode('matrix')">Matrix</button>
            </div>
            <button type="button" class="btn btn-primary btn-sm" onclick="catOpenCompanyModal()">+ Add Company</button>
            <button type="button" class="btn btn-sm" onclick="catDrawMindMap()" title="Generate a Mind Map from the currently visible companies">✦ Draw Mind Map</button>
            <button type="button" class="btn btn-sm" onclick="catExport('csv')" title="Download checkpoints as CSV">CSV</button>
            <button type="button" class="btn btn-sm" onclick="catExport('md')" title="Download portfolio brief as Markdown">Brief .md</button>
            <button type="button" class="btn btn-sm" onclick="catExport('json')" title="Download full JSON backup">Backup</button>
            <button type="button" class="btn btn-sm" onclick="document.getElementById('cat-import-file').click()" title="Import companies from a JSON backup">Import</button>
            <input type="file" id="cat-import-file" accept=".json,application/json" hidden onchange="catImportJson(event)" />
            <button type="button" class="btn btn-sm" onclick="catLoad()" title="Reload from catalysts.db">↻</button>
          </div>
        </div>

        <div class="cat-filters">
          <input id="cat-search" type="search" class="input" placeholder="Search company, ticker, catalyst, metric…" oninput="catRender()" />
          <select id="cat-flt-qtr" class="select" onchange="catRender()" aria-label="Filter by quarter">
            <option value="">All Quarters</option>
          </select>
          <select id="cat-flt-status" class="select" onchange="catRender()" aria-label="Filter by status">
            <option value="">All Statuses</option>
            <option value="On Track">On Track</option>
            <option value="Watching">Watching</option>
            <option value="Delayed">Delayed</option>
            <option value="Played Out">Played Out</option>
            <option value="Thesis Broken">Thesis Broken</option>
          </select>
          <select id="cat-sort" class="select" onchange="catRender()" aria-label="Sort companies">
            <option value="score">Score (High → Low)</option>
            <option value="name">Name (A–Z)</option>
          </select>
        </div>

        <div id="cat-list" class="cat-list"></div>
        <div id="cat-roadmap" class="cat-roadmap-wrap" hidden></div>
        <div id="cat-matrix" class="cat-matrix-card" hidden></div>
      </div>
    </section>

    <!-- ==================== VIEW 5: PROMPT LIBRARY ==================== -->
    <section id="view-prompts" class="view-pane" hidden>
      <div class="panel" style="padding:14px 16px;">
        <div class="pr-toolbar">
          <div>
            <strong style="font-size:1rem;">Prompt Library</strong>
            <div style="font-size:0.78rem; color:var(--muted);">Store, tag, search &amp; reuse AI prompts with <code>{{variables}}</code>. Synced to SQLite across desktop &amp; mobile.</div>
          </div>
          <div style="display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
            <button type="button" class="btn btn-primary btn-sm" onclick="prOpenModal()">+ New Prompt</button>
            <button type="button" class="btn btn-sm" onclick="prLoadStarters()" title="Add starter prompts">Load Starters</button>
            <button type="button" class="btn btn-sm" onclick="prExportJson()">Export .json</button>
            <button type="button" class="btn btn-sm" onclick="document.getElementById('pr-import-input').click()">Import .json</button>
            <input id="pr-import-input" type="file" accept=".json" hidden onchange="prImportJson(this)" />
          </div>
        </div>

        <div class="pr-filters">
          <input id="pr-search" type="search" class="input" placeholder="Search title, prompt text, tags, category…" oninput="prRender()" />
          <select id="pr-flt-cat" class="select" onchange="prRender()" aria-label="Filter by category">
            <option value="">All Categories</option>
          </select>
          <select id="pr-flt-model" class="select" onchange="prRender()" aria-label="Filter by AI model">
            <option value="">All Models</option>
            <option value="Gemini">Gemini</option>
            <option value="ChatGPT">ChatGPT</option>
            <option value="Claude">Claude</option>
            <option value="Any">Any</option>
          </select>
          <select id="pr-sort" class="select" onchange="prRender()" aria-label="Sort prompts">
            <option value="recent">Pinned &amp; Recent</option>
            <option value="used">Most Used</option>
            <option value="title">Title A–Z</option>
          </select>
          <label style="display:inline-flex; align-items:center; gap:6px; font-size:0.8rem; font-weight:600; cursor:pointer; white-space:nowrap;">
            <input id="pr-flt-pinned" type="checkbox" onchange="prRender()" /> Pinned only
          </label>
        </div>

        <div id="pr-tag-bar" class="pr-tag-bar"></div>
        <div id="pr-grid" class="pr-grid"></div>
      </div>
    </section>

    <!-- ==================== VIEW 4: TEAM BOOKMARKS ==================== -->
    <section id="view-bookmarks" class="view-pane" hidden>
      <div class="bm-header">
        <div>
          <h2 style="margin:0; font-size:1.15rem;">Team Bookmarks</h2>
          <div style="font-size:0.8rem; color:var(--muted);">Store multiple web links, Windows folders, or file paths per item — pick &amp; copy from the combo box.</div>
        </div>
        <div style="display:flex; align-items:center; gap:8px; background:var(--surface); border:1px solid var(--border); padding:5px 12px; border-radius:999px; font-size:0.78rem;">
          <span style="color:var(--muted);">Team Link:</span>
          <code id="bm-share-url" style="color:var(--accent); font-family:var(--font-mono); font-weight:600;">Loading…</code>
          <button type="button" class="btn btn-xs" onclick="bmCopyShare()">Copy</button>
        </div>
      </div>

      <div class="bm-controls">
        <input id="bm-search" type="search" class="input" placeholder="Search title, URL, folder path, category, tag, or author…" oninput="bmRender()" />
        <button type="button" class="btn btn-primary" onclick="bmOpenModal()">+ Add Bookmark</button>
        <button type="button" class="btn" onclick="bmOpenImport()">Import Chrome / Edge</button>
        <button type="button" class="btn" onclick="bmExportJson()">Export JSON</button>
      </div>

      <div class="bm-filter-bar">
        <div class="segmented">
          <button type="button" class="seg-btn is-active" id="bm-t-all" onclick="bmSetType('all')">All</button>
          <button type="button" class="seg-btn" id="bm-t-link" onclick="bmSetType('link')">Web Links</button>
          <button type="button" class="seg-btn" id="bm-t-folder" onclick="bmSetType('folder')">Folders</button>
          <button type="button" class="seg-btn" id="bm-t-file" onclick="bmSetType('file')">Files</button>
        </div>
        <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
          <div class="segmented">
            <button type="button" class="seg-btn is-active" id="bm-v-folders" onclick="bmSetView('folders')">Website Folders</button>
            <button type="button" class="seg-btn" id="bm-v-category" onclick="bmSetView('category')">Category</button>
            <button type="button" class="seg-btn" id="bm-v-grid" onclick="bmSetView('grid')">Cards</button>
          </div>
          <button type="button" class="btn btn-xs" onclick="bmExpandAll(true)">Expand All</button>
          <button type="button" class="btn btn-xs" onclick="bmExpandAll(false)">Collapse All</button>
        </div>
      </div>

      <div id="bm-container"></div>
    </section>
  </div>

  <!-- Add / Edit Multi-Target Bookmark Modal -->
  <dialog id="bm-modal">
    <h2 id="bm-modal-title">Add Bookmark</h2>
    <form onsubmit="bmSave(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="bm-id" />
      <div class="field">
        <label class="field-label" for="bm-title">Title *</label>
        <input id="bm-title" class="input" required placeholder="e.g., Release Portal &amp; Build Folders" />
      </div>

      <div class="bm-target-builder">
        <label class="field-label">Links / Folders / Files (add multiple for one bookmark item)</label>
        <div style="display:flex; flex-wrap:wrap; gap:6px; align-items:center;">
          <select id="bm-add-type" class="select" style="width:130px;">
            <option value="link">Web Link</option>
            <option value="folder">Windows Folder</option>
            <option value="file">File Path</option>
          </select>
          <input id="bm-add-label" class="input" style="width:130px;" placeholder="Label (opt.)" />
          <input id="bm-add-target" class="input" style="flex:1; min-width:190px;" placeholder="https://... or \\server\share or C:\Folder" onkeydown="if(event.key==='Enter'){event.preventDefault();bmAddDraftTarget();}" />
          <button type="button" class="btn btn-primary btn-sm" onclick="bmAddDraftTarget()">+ Add</button>
        </div>
        <div id="bm-draft-targets" class="bm-target-list"></div>
        <div style="font-size:0.72rem; color:var(--muted);">Tip: Press Enter or click <strong>+ Add</strong> to attach multiple links/folders. If you only type one path above and click Save, it is added automatically.</div>
      </div>

      <div class="row-2">
        <div class="field">
          <label class="field-label" for="bm-cat">Category</label>
          <input id="bm-cat" class="input" value="General" placeholder="e.g., Engineering, Docs" />
        </div>
        <div class="field">
          <label class="field-label" for="bm-added-by">Added By</label>
          <input id="bm-added-by" class="input" value="Team" />
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="bm-tags">Tags (comma-separated)</label>
        <input id="bm-tags" class="input" placeholder="release, wiki, prod" />
      </div>
      <div class="field">
        <label class="field-label" for="bm-desc">Description</label>
        <textarea id="bm-desc" class="textarea" rows="2" placeholder="Optional context…"></textarea>
      </div>
      <label style="display:inline-flex; align-items:center; gap:7px; font-size:0.84rem; cursor:pointer;">
        <input type="checkbox" id="bm-pinned" /> Pin this bookmark to top
      </label>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('bm-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Save Bookmark</button>
      </div>
    </form>
  </dialog>

  <!-- Browser Import Modal -->
  <dialog id="bm-import-modal" class="wide">
    <h2>Import Chrome / Edge Bookmarks</h2>
    <div style="background:var(--amber-soft); border:1px solid var(--amber); padding:8px 12px; border-radius:8px; font-size:0.82rem; margin-bottom:10px;">
      <strong>Permission Required:</strong> Scanning only previews bookmarks here. Nothing is saved until you select items and click <strong>Approve &amp; Add Selected</strong>.
    </div>
    <div id="bm-host-profiles" style="display:flex; flex-wrap:wrap; gap:6px; margin-bottom:10px;"></div>
    <div class="field" style="margin-bottom:10px;">
      <label class="field-label">Or choose exported Bookmarks JSON / HTML file</label>
      <input type="file" id="bm-import-file" accept=".html,.htm,.json,*" onchange="bmHandleImportFile(event)" />
    </div>
    <div id="bm-preview-wrap" hidden>
      <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; margin-bottom:8px; flex-wrap:wrap;">
        <div style="display:flex; gap:6px; align-items:center;">
          <input id="bm-preview-q" class="input" style="width:190px;" placeholder="Filter preview…" oninput="bmRenderPreview()" />
          <button type="button" class="btn btn-xs" onclick="bmToggleAllPreview(true)">Select New</button>
          <button type="button" class="btn btn-xs" onclick="bmToggleAllPreview(false)">Clear</button>
        </div>
        <span id="bm-preview-count" style="font-size:0.78rem; color:var(--muted);"></span>
      </div>
      <div id="bm-preview-list" class="preview-list"></div>
      <div class="row-2" style="margin-top:10px;">
        <div class="field"><label class="field-label">Added By</label><input id="bm-import-by" class="input" value="Team" /></div>
        <div class="field"><label class="field-label">Override Category (optional)</label><input id="bm-import-cat" class="input" placeholder="Keep browser folder names" /></div>
      </div>
    </div>
    <div class="modal-actions">
      <button type="button" class="btn" onclick="document.getElementById('bm-import-modal').close()">Cancel</button>
      <button type="button" id="bm-import-confirm" class="btn btn-success" onclick="bmConfirmImport()" disabled>Approve &amp; Add Selected (0)</button>
    </div>
  </dialog>

  <!-- New Mind Map Template Modal -->
  <dialog id="mm-new-modal">
    <h2>Create New Mind Map</h2>
    <form onsubmit="mmCreateFromModal(event)" style="display:grid; gap:10px;">
      <div class="field">
        <label class="field-label" for="mm-new-template">Choose Starter Template</label>
        <select id="mm-new-template" class="select">
          <option value="blank">Blank Canvas (start from scratch)</option>
          <option value="launch">Product Launch Brainstorm</option>
          <option value="sprint">Weekly Sprint Planner</option>
          <option value="sysdesign">System Design &amp; Architecture</option>
          <option value="goals">Goal Planning &amp; Action Steps</option>
        </select>
      </div>
      <div class="field">
        <label class="field-label" for="mm-new-title">Central Topic Title (optional)</label>
        <input id="mm-new-title" class="input" placeholder="Leave blank for template default" />
      </div>
      <div style="font-size:0.78rem; color:var(--muted);">Your previous mind map is pushed to Undo so you can press <strong>Ctrl+Z</strong> to go back anytime.</div>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('mm-new-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Create Mind Map</button>
      </div>
    </form>
  </dialog>

  <!-- Mind Map AI Prompt Builder Modal -->
  <dialog id="mm-ai-modal" style="width:min(680px, 94vw);">
    <h2>AI Prompt from Mind Map</h2>
    <div style="display:grid; gap:10px;">
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="mm-ai-scope">Include</label>
          <select id="mm-ai-scope" class="select" onchange="mmRefreshAiPrompt()">
            <option value="all">Entire mind map</option>
            <option value="selected">Selected branch only</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="mm-ai-mode">Goal</label>
          <select id="mm-ai-mode" class="select" onchange="mmRefreshAiPrompt()">
            <option value="research">Deep Research &amp; Facts</option>
            <option value="plan">Action Plan &amp; Next Steps</option>
            <option value="critique">Critique &amp; Find Gaps</option>
            <option value="expand">Expand Ideas &amp; Subtopics</option>
          </select>
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="mm-ai-focus">Extra Focus / Constraints (optional)</label>
        <input id="mm-ai-focus" class="input" placeholder="e.g., focus on costs, risks, timeline, or India-specific rules…" oninput="mmRefreshAiPrompt()" />
      </div>
      <div class="field">
        <label class="field-label" for="mm-ai-output">Ready-to-Paste Prompt</label>
        <textarea id="mm-ai-output" class="textarea" rows="13" style="font-family:var(--font-mono); font-size:0.78rem; line-height:1.45;"></textarea>
      </div>
      <div class="modal-actions" style="justify-content:space-between; flex-wrap:wrap; gap:8px;">
        <a href="https://gemini.google.com/app" target="_blank" rel="noopener" class="btn" style="text-decoration:none;">Open Gemini ↗</a>
        <div style="display:flex; gap:8px;">
          <button type="button" class="btn" onclick="document.getElementById('mm-ai-modal').close()">Close</button>
          <button type="button" class="btn" onclick="mmSaveAiPromptToLibrary()">Save to Library</button>
          <button type="button" class="btn btn-primary" onclick="mmCopyAiPrompt()">Copy Prompt</button>
        </div>
      </div>
    </div>
  </dialog>

  <!-- Task Execution Log & Reschedule Modal -->
  <dialog id="pl-log-modal" class="wide">
    <h2 id="pl-log-modal-title">Execution Log</h2>
    <div id="pl-log-meta" style="font-size:0.8rem; color:var(--muted); margin-top:-6px; margin-bottom:10px;"></div>
    <form onsubmit="plSaveLog(event)" style="display:grid; gap:10px; background:var(--surface-alt); border:1px solid var(--border-subtle); border-radius:9px; padding:12px; margin-bottom:12px;">
      <input type="hidden" id="pl-log-todo-id" />
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="pl-log-date">Execution Date *</label>
          <input id="pl-log-date" type="date" class="input" required />
        </div>
        <div class="field">
          <label class="field-label" for="pl-log-time">Execution Time *</label>
          <input id="pl-log-time" type="time" class="input" required />
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="pl-log-done">What Was Done / Outcome *</label>
        <textarea id="pl-log-done" class="textarea" rows="3" required placeholder="Summarize progress, findings, blockers, or execution outcome…"></textarea>
      </div>
      <div class="field">
        <label class="field-label" for="pl-log-next">Next Action Item</label>
        <textarea id="pl-log-next" class="textarea" rows="2" placeholder="What needs to happen in the next session?"></textarea>
      </div>
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="pl-log-next-date">Next Action Date</label>
          <input id="pl-log-next-date" type="date" class="input" onchange="document.getElementById('pl-log-reschedule').checked = !!this.value;" />
        </div>
        <div class="field">
          <label class="field-label" for="pl-log-next-slot">Next Start Slot (30m)</label>
          <select id="pl-log-next-slot" class="select"></select>
        </div>
        <div class="field">
          <label class="field-label" for="pl-log-next-dur">Next Duration</label>
          <select id="pl-log-next-dur" class="select"></select>
        </div>
      </div>
      <div style="display:flex; flex-wrap:wrap; gap:14px; align-items:center; justify-content:space-between;">
        <div style="display:flex; flex-wrap:wrap; gap:14px; align-items:center;">
          <label style="display:inline-flex; align-items:center; gap:6px; font-size:0.82rem; cursor:pointer;">
            <input type="checkbox" id="pl-log-reschedule" /> Reschedule task on next action date
          </label>
          <label style="display:inline-flex; align-items:center; gap:6px; font-size:0.82rem; cursor:pointer;">
            <input type="checkbox" id="pl-log-mark-done" /> Mark task Completed
          </label>
        </div>
        <button type="submit" class="btn btn-primary btn-sm">Save Log Entry</button>
      </div>
    </form>

    <div class="sec-head" style="margin-bottom:6px;">
      <strong style="font-size:0.88rem;">Execution History (Date &amp; Timewise)</strong>
      <span class="pill" id="pl-log-count-pill">0 entries</span>
    </div>
    <div id="pl-log-history" class="pl-log-list"></div>

    <div class="modal-actions">
      <button type="button" class="btn" onclick="document.getElementById('pl-log-modal').close()">Close</button>
    </div>
  </dialog>

  <!-- Add / Edit Batch Modal -->
  <dialog id="bt-modal">
    <h2 id="bt-modal-title">Add Batch</h2>
    <form onsubmit="btSave(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="bt-id" />
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="bt-name">Batch Name *</label>
          <input id="bt-name" class="input" required placeholder="e.g., EOD Risk Calculation" />
        </div>
        <div class="field">
          <label class="field-label" for="bt-tz">Time Zone</label>
          <select id="bt-tz" class="select">
            <option value="Local">Local</option>
            <option value="Asia/Kolkata">India (IST)</option>
            <option value="America/New_York">New York (ET)</option>
            <option value="Europe/London">London (GMT/BST)</option>
            <option value="UTC">UTC</option>
            <option value="Asia/Tokyo">Tokyo (JST)</option>
          </select>
        </div>
      </div>
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="bt-start">Pinned Start Time *</label>
          <input id="bt-start" type="time" class="input" required />
        </div>
        <div class="field">
          <label class="field-label" for="bt-end">Pinned End Time *</label>
          <input id="bt-end" type="time" class="input" required />
        </div>
      </div>
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="bt-actual-start">Actual Start</label>
          <input id="bt-actual-start" type="time" class="input" />
        </div>
        <div class="field">
          <label class="field-label" for="bt-actual-end">Actual End</label>
          <input id="bt-actual-end" type="time" class="input" />
        </div>
        <div class="field">
          <label class="field-label" for="bt-delay">Delay (min)</label>
          <input id="bt-delay" type="number" class="input" min="0" step="1" value="0" />
        </div>
      </div>
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="bt-status">Status</label>
          <select id="bt-status" class="select">
            <option value="scheduled">Scheduled</option>
            <option value="running">Running</option>
            <option value="completed">Completed (On Time)</option>
            <option value="delayed">Delayed</option>
            <option value="issue">Issue / Failed</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="bt-owner">Owner / Team</label>
          <input id="bt-owner" class="input" placeholder="e.g., Risk Eng" />
        </div>
      </div>
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="bt-requests">Requests (#)</label>
          <input id="bt-requests" type="number" class="input" min="0" step="1" value="0" />
        </div>
        <div class="field">
          <label class="field-label" for="bt-portfolios">Portfolios (#)</label>
          <input id="bt-portfolios" type="number" class="input" min="0" step="1" value="0" />
        </div>
        <div class="field">
          <label class="field-label" for="bt-trades">Trades (#)</label>
          <input id="bt-trades" type="number" class="input" min="0" step="1" value="0" />
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="bt-issue">Delay / Issue Details</label>
        <textarea id="bt-issue" class="textarea" rows="2" placeholder="Describe any delay reason, timeout, failed job, or rerun info…"></textarea>
      </div>
      <label style="display:inline-flex; align-items:center; gap:7px; font-size:0.84rem; cursor:pointer;">
        <input type="checkbox" id="bt-pinned" /> Pin batch to top
      </label>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('bt-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Save Batch</button>
      </div>
    </form>
  </dialog>

  <div id="ctx-menu" class="ctx-menu" role="menu"></div>
  <!-- Prompt Library: Create / Edit Modal -->
  <dialog id="pr-edit-modal" style="width:min(680px, 94vw);">
    <h2 id="pr-edit-title">New Prompt</h2>
    <form onsubmit="prSave(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="pr-id" />
      <div class="field">
        <label class="field-label" for="pr-title">Title *</label>
        <input id="pr-title" class="input" required placeholder="e.g., System Architecture Trade-off Review" />
      </div>
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="pr-cat">Category</label>
          <input id="pr-cat" class="input" list="pr-cat-list" placeholder="e.g., Architecture" />
          <datalist id="pr-cat-list">
            <option value="Architecture"></option>
            <option value="Coding"></option>
            <option value="Research"></option>
            <option value="Strategy"></option>
            <option value="Writing"></option>
            <option value="Productivity"></option>
            <option value="Investing"></option>
            <option value="General"></option>
          </datalist>
        </div>
        <div class="field">
          <label class="field-label" for="pr-model">Target AI</label>
          <select id="pr-model" class="select">
            <option value="Any">Any</option>
            <option value="Gemini">Gemini</option>
            <option value="ChatGPT">ChatGPT</option>
            <option value="Claude">Claude</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="pr-tags">Tags (comma-separated)</label>
          <input id="pr-tags" class="input" placeholder="design, review, c++" />
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="pr-body">Prompt Template * <span style="font-weight:400; color:var(--muted);">(use <code>{{variable}}</code> for quick-fill placeholders)</span></label>
        <textarea id="pr-body" class="textarea" rows="10" required style="font-family:var(--font-mono); font-size:0.8rem; line-height:1.45;" oninput="prUpdateVarHint()" placeholder="Act as a senior staff engineer. Review {{system}} for latency bottlenecks, failure modes, and concrete fixes..."></textarea>
        <div id="pr-var-hint" style="font-size:0.74rem; color:var(--muted);"></div>
      </div>
      <div class="field">
        <label class="field-label" for="pr-notes">Notes / Output Tips (optional)</label>
        <input id="pr-notes" class="input" placeholder="Best used with attached logs or spec doc…" />
      </div>
      <div class="modal-actions" style="justify-content:space-between; flex-wrap:wrap; gap:8px;">
        <label style="display:inline-flex; align-items:center; gap:6px; font-size:0.82rem; cursor:pointer;">
          <input id="pr-pinned" type="checkbox" /> Pin to top
        </label>
        <div style="display:flex; gap:8px;">
          <button type="button" class="btn" onclick="document.getElementById('pr-edit-modal').close()">Cancel</button>
          <button type="submit" class="btn btn-primary">Save Prompt</button>
        </div>
      </div>
    </form>
  </dialog>

  <!-- Prompt Library: Quick-Fill Variables Modal -->
  <dialog id="pr-fill-modal" style="width:min(680px, 94vw);">
    <h2 id="pr-fill-title">Fill Variables &amp; Copy</h2>
    <div style="display:grid; gap:10px;">
      <div id="pr-fill-inputs" style="display:grid; gap:8px;"></div>
      <div class="field">
        <label class="field-label" for="pr-fill-preview">Live Preview</label>
        <textarea id="pr-fill-preview" class="textarea" rows="10" readonly style="font-family:var(--font-mono); font-size:0.8rem; line-height:1.45;"></textarea>
      </div>
      <div class="modal-actions" style="justify-content:space-between; flex-wrap:wrap; gap:8px;">
        <a href="https://gemini.google.com/app" target="_blank" rel="noopener" class="btn" style="text-decoration:none;">Open Gemini ↗</a>
        <div style="display:flex; gap:8px;">
          <button type="button" class="btn" onclick="document.getElementById('pr-fill-modal').close()">Close</button>
          <button type="button" class="btn btn-primary" onclick="prCopyFilled()">Copy Prompt</button>
        </div>
      </div>
    </div>
  </dialog>

  <!-- Catalyst Tracker: Company Modal -->
  <dialog id="cat-company-modal" style="width:min(680px, 94vw);">
    <h2 id="cat-co-modal-title">Add Company</h2>
    <form onsubmit="catSaveCompany(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="cat-co-id" />
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="cat-co-name">Company Name *</label>
          <input id="cat-co-name" class="input" required placeholder="e.g., Laurus Labs" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-co-ticker">Ticker</label>
          <input id="cat-co-ticker" class="input" placeholder="e.g., LAURUSLABS" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-co-sector">Sector</label>
          <input id="cat-co-sector" class="input" placeholder="e.g., Pharma / CDMO" />
        </div>
      </div>
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="cat-co-score">Score (0–100)</label>
          <input id="cat-co-score" type="number" min="0" max="100" class="input" value="80" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-co-conv">Conviction</label>
          <select id="cat-co-conv" class="select">
            <option value="High">High</option>
            <option value="Medium">Medium</option>
            <option value="Watch">Watch</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="cat-co-status">Status</label>
          <select id="cat-co-status" class="select">
            <option value="On Track">On Track</option>
            <option value="Watching">Watching</option>
            <option value="Delayed">Delayed</option>
            <option value="Played Out">Played Out</option>
            <option value="Thesis Broken">Thesis Broken</option>
          </select>
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="cat-co-dated">Dated Catalysts &amp; Pipeline</label>
        <textarea id="cat-co-dated" class="textarea" rows="3"></textarea>
      </div>
      <div class="field">
        <label class="field-label" for="cat-co-cap">Capacity &amp; Margin Drivers</label>
        <textarea id="cat-co-cap" class="textarea" rows="3"></textarea>
      </div>
      <details class="cat-scorecard-box" id="cat-sc-details">
        <summary class="cat-scorecard-head" style="cursor:pointer;">
          <span>⚖️ Weighted Thesis Scorecard (auto-computes Score 0–100)</span>
          <span class="pill pill-blue" id="cat-sc-total">80 / 100</span>
        </summary>
        <div style="display:grid; gap:6px; margin-top:6px;">
          <div class="cat-sc-row"><span>Growth (25%)</span><input id="cat-sc-growth" type="range" min="0" max="100" value="80" oninput="catRecalcScorecard()" /><span class="cat-sc-val" id="cat-sc-growth-v">80</span></div>
          <div class="cat-sc-row"><span>Margin (20%)</span><input id="cat-sc-margin" type="range" min="0" max="100" value="80" oninput="catRecalcScorecard()" /><span class="cat-sc-val" id="cat-sc-margin-v">80</span></div>
          <div class="cat-sc-row"><span>Balance Sheet (15%)</span><input id="cat-sc-balance" type="range" min="0" max="100" value="80" oninput="catRecalcScorecard()" /><span class="cat-sc-val" id="cat-sc-balance-v">80</span></div>
          <div class="cat-sc-row"><span>Execution (25%)</span><input id="cat-sc-exec" type="range" min="0" max="100" value="80" oninput="catRecalcScorecard()" /><span class="cat-sc-val" id="cat-sc-exec-v">80</span></div>
          <div class="cat-sc-row"><span>Valuation (15%)</span><input id="cat-sc-val" type="range" min="0" max="100" value="80" oninput="catRecalcScorecard()" /><span class="cat-sc-val" id="cat-sc-val-v">80</span></div>
          <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; margin-top:2px;">
            <span style="font-size:0.72rem; color:var(--muted);">Moving any slider updates the Score field above.</span>
            <button type="button" class="btn btn-xs" onclick="catApplyScorecardToScore()">Apply Score</button>
          </div>
        </div>
      </details>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('cat-company-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Save Company</button>
      </div>
    </form>
  </dialog>

  <!-- Mind Map: Resizable Node Notes Modal -->
  <dialog id="mm-notes-modal">
    <div style="display:flex; flex-wrap:wrap; justify-content:space-between; align-items:center; gap:8px;">
      <h2 id="mm-notes-modal-title" style="margin:0; font-size:1rem; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; max-width:65%;">Node Notes</h2>
      <div style="display:flex; gap:4px; align-items:center;">
        <button type="button" class="btn btn-xs btn-primary" id="mm-nm-edit" onclick="mmSetNotesMode('edit')">Edit</button>
        <button type="button" class="btn btn-xs" id="mm-nm-split" onclick="mmSetNotesMode('split')">Split</button>
        <button type="button" class="btn btn-xs" id="mm-nm-preview" onclick="mmSetNotesMode('preview')">Preview</button>
      </div>
    </div>
    <input type="hidden" id="mm-notes-node-id" />
    <div id="mm-notes-grid" class="mode-edit">
      <div id="mm-notes-editor-wrap">
        <textarea id="mm-notes-input" class="textarea" placeholder="Add detailed notes (supports Markdown headings, lists, **bold**, and | tables |)…" oninput="mmUpdateNotesPreview()"></textarea>
      </div>
      <div id="mm-notes-preview-wrap">
        <div id="mm-notes-preview" class="cat-md"></div>
      </div>
    </div>
    <div class="modal-actions" style="margin-top:0; justify-content:space-between; align-items:center;">
      <span style="font-size:0.72rem; color:var(--muted);">Drag bottom-right corner to resize · Esc to close · Ctrl+Enter to save</span>
      <div style="display:flex; gap:6px;">
        <button type="button" class="btn" onclick="document.getElementById('mm-notes-modal').close()">Close</button>
        <button type="button" class="btn btn-primary" onclick="mmSaveNotesModal()">Save Notes</button>
      </div>
    </div>
  </dialog>

  <!-- Catalyst Tracker: Structured Research Notes Modal -->
  <dialog id="cat-notes-modal">
    <div style="display:flex; flex-wrap:wrap; justify-content:space-between; align-items:center; gap:8px; margin-bottom:8px;">
      <div style="display:flex; flex-wrap:wrap; align-items:center; gap:8px;">
        <h2 id="cat-notes-modal-title" style="margin:0;">Company Research Notes</h2>
        <span id="cat-notes-updated-badge" class="pill" style="display:none; font-size:0.71rem;"></span>
      </div>
      <div style="display:flex; gap:4px; align-items:center;">
        <button type="button" class="btn btn-xs" id="cat-nm-edit" onclick="catSetNotesMode('edit')">Edit</button>
        <button type="button" class="btn btn-xs btn-primary" id="cat-nm-split" onclick="catSetNotesMode('split')">Split</button>
        <button type="button" class="btn btn-xs" id="cat-nm-preview" onclick="catSetNotesMode('preview')">Preview</button>
      </div>
    </div>
    <input type="hidden" id="cat-notes-co-id" />
    <div class="cat-notes-toolbar">
      <div style="display:flex; flex-wrap:wrap; gap:5px; align-items:center;">
        <span style="font-size:0.72rem; color:var(--muted); font-weight:600;">Insert:</span>
        <button type="button" class="btn btn-xs" onclick="catInsertNotesTemplate('facts')">+ 10 Must-Know Facts</button>
        <button type="button" class="btn btn-xs" onclick="catInsertNotesTemplate('table')">+ Table</button>
        <button type="button" class="btn btn-xs" onclick="catInsertNotesTemplate('metrics')">+ Quarterly Grid</button>
        <button type="button" class="btn btn-xs" onclick="catInsertNotesTemplate('thesis')">+ Bull / Bear</button>
        <button type="button" class="btn btn-xs" onclick="catInsertNotesTemplate('checklist')">+ Next-Qtr Checklist</button>
      </div>
      <div style="display:flex; gap:5px;">
        <button type="button" class="btn btn-xs" onclick="catSyncChecklistFromNotes()" title="Create checkpoints from Next-Quarter Checklist (What to Watch First)">⚡ Sync Checklist</button>
        <button type="button" class="btn btn-xs" onclick="catCopyNotesMd()">Copy MD</button>
        <span style="font-size:0.72rem; color:var(--muted); align-self:center;">Supports Markdown headings, lists, **bold**, and | tables |</span>
      </div>
    </div>
    <div id="cat-notes-grid" class="cat-notes-grid-modal">
      <div id="cat-notes-editor-wrap">
        <textarea id="cat-notes-input" class="textarea" placeholder="Write formatted notes using Markdown — numbered lists for 10 Must-Know Facts, | tables | for metrics, ## headings, **bold**, > callouts…" oninput="catUpdateNotesPreview()"></textarea>
      </div>
      <div id="cat-notes-preview-wrap">
        <div id="cat-notes-preview" class="cat-md"></div>
      </div>
    </div>
    <div class="modal-actions" style="margin-top:10px;">
      <button type="button" class="btn" onclick="document.getElementById('cat-notes-modal').close()">Close</button>
      <button type="button" class="btn btn-primary" onclick="catSaveNotes()">Save Notes</button>
    </div>
  </dialog>

  <!-- Catalyst Tracker: Checkpoint Modal -->
  <dialog id="cat-item-modal" style="width:min(560px, 94vw);">
    <h2>Add Verification Checkpoint</h2>
    <form onsubmit="catSaveItem(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="cat-it-co-id" />
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="cat-it-qtr">Target Quarter *</label>
          <input id="cat-it-qtr" class="input" required placeholder="e.g., Q3 FY27" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-it-cat">Category</label>
          <select id="cat-it-cat" class="select">
            <option value="Capex">Capex</option>
            <option value="Pipeline">Pipeline</option>
            <option value="Margin">Margin</option>
            <option value="Cash Flow">Cash Flow</option>
            <option value="Debt">Debt</option>
            <option value="Guidance">Guidance</option>
            <option value="Regulatory">Regulatory</option>
          </select>
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="cat-it-title">Checkpoint / Milestone *</label>
        <input id="cat-it-title" class="input" required placeholder="e.g., Qualification of 500,000L Bio 4 plant" />
      </div>
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="cat-it-target">Target Metric</label>
          <input id="cat-it-target" class="input" placeholder="e.g., >30% EBITDA margin" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-it-due">Due Date (optional)</label>
          <input id="cat-it-due" type="date" class="input" />
        </div>
      </div>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('cat-item-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Add Checkpoint</button>
      </div>
    </form>
  </dialog>

  <!-- Catalyst Tracker: Quarterly Update Modal -->
  <dialog id="cat-update-modal" style="width:min(560px, 94vw);">
    <h2>Log Quarterly / Filing Update</h2>
    <form onsubmit="catSaveUpdate(event)" style="display:grid; gap:10px;">
      <input type="hidden" id="cat-up-co-id" />
      <div class="row-3">
        <div class="field">
          <label class="field-label" for="cat-up-qtr">Quarter</label>
          <input id="cat-up-qtr" class="input" placeholder="e.g., Q3 FY27" />
        </div>
        <div class="field">
          <label class="field-label" for="cat-up-date">Date</label>
          <input id="cat-up-date" type="date" class="input" required />
        </div>
        <div class="field">
          <label class="field-label" for="cat-up-verdict">Verdict</label>
          <select id="cat-up-verdict" class="select">
            <option value="Bullish">Bullish</option>
            <option value="On Track">On Track</option>
            <option value="Mixed">Mixed</option>
            <option value="Red Flag">Red Flag</option>
          </select>
        </div>
      </div>
      <div class="field">
        <label class="field-label" for="cat-up-summary">Update Summary *</label>
        <textarea id="cat-up-summary" class="textarea" rows="4" required placeholder="Numbers, concall commentary, thesis confirmation or risk…"></textarea>
      </div>
      <div class="modal-actions">
        <button type="button" class="btn" onclick="document.getElementById('cat-update-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">Save Update</button>
      </div>
    </form>
  </dialog>

  <!-- Focus Timer Modal (Pomodoro & Deep Work) -->
  <dialog id="focus-modal" style="width:min(440px, 94vw);">
    <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; margin-bottom:6px;">
      <h2 style="margin:0;">⏱ Focus Timer</h2>
      <span class="pill pill-green" id="focus-today-pill">0m today</span>
    </div>
    <div class="field" style="margin-bottom:8px;">
      <label class="field-label" for="focus-task-select">Attached Task (optional — auto-logs session)</label>
      <select id="focus-task-select" class="select" onchange="focusSelectTask(this.value)">
        <option value="">Free focus session</option>
      </select>
    </div>
    <div class="focus-preset-row">
      <button type="button" class="qa-chip is-active" id="focus-pre-25" onclick="focusSetPreset(25, 5, 'focus-pre-25')">25/5 Pomodoro</button>
      <button type="button" class="qa-chip" id="focus-pre-50" onclick="focusSetPreset(50, 10, 'focus-pre-50')">50/10 Deep Work</button>
      <button type="button" class="qa-chip" id="focus-pre-15" onclick="focusSetPreset(15, 3, 'focus-pre-15')">15m Sprint</button>
    </div>
    <div class="focus-ring-wrap">
      <svg viewBox="0 0 210 210">
        <circle cx="105" cy="105" r="92" fill="none" stroke="var(--border)" stroke-width="10"></circle>
        <circle id="focus-ring-prog" cx="105" cy="105" r="92" fill="none" stroke="var(--accent)" stroke-width="10" stroke-linecap="round" stroke-dasharray="578.05" stroke-dashoffset="0"></circle>
      </svg>
      <div class="focus-ring-center">
        <div class="focus-time-big" id="focus-time-display">25:00</div>
        <div class="focus-phase-lbl" id="focus-phase-label">Focus Phase</div>
      </div>
    </div>
    <div class="focus-controls">
      <button type="button" class="btn btn-primary" id="focus-toggle-btn" onclick="focusToggle()">▶ Start</button>
      <button type="button" class="btn" onclick="focusSwitchPhase()">Skip Phase</button>
      <button type="button" class="btn" onclick="focusReset()">Reset</button>
      <button type="button" class="btn" onclick="focusCompleteAndLog()">✓ Log &amp; Done</button>
    </div>
    <div class="modal-actions" style="justify-content:space-between; align-items:center;">
      <span style="font-size:0.74rem; color:var(--muted);" id="focus-session-count">0 sessions logged today</span>
      <button type="button" class="btn" onclick="document.getElementById('focus-modal').close()">Minimize</button>
    </div>
  </dialog>

  <!-- Persistent Focus Mini-Bar -->
  <div id="focus-minibar" class="focus-minibar" hidden>
    <span id="focus-mini-dot">⏱</span>
    <span class="focus-minibar-time" id="focus-mini-time">25:00</span>
    <span class="focus-minibar-title" id="focus-mini-title">Focus</span>
    <button type="button" class="btn btn-xs" style="padding:3px 8px;" onclick="focusToggle()" id="focus-mini-toggle">Pause</button>
    <button type="button" class="btn btn-xs btn-primary" style="padding:3px 8px;" onclick="focusOpen()">Open</button>
  </div>

  <!-- Universal Quick-Capture Modal (Mobile & Desktop shortcut Q) -->
  <dialog id="quick-add-modal" style="width:min(480px, 94vw);">
    <div style="display:flex; justify-content:space-between; align-items:center; gap:8px; margin-bottom:10px;">
      <h2 style="margin:0;">⚡ Quick Capture</h2>
      <div class="segmented">
        <button type="button" class="seg-btn is-active" id="qa-tab-task" onclick="qaSwitchTab('task')">Task</button>
        <button type="button" class="seg-btn" id="qa-tab-cat" onclick="qaSwitchTab('cat')">Catalyst</button>
      </div>
    </div>

    <form id="qa-form-task" onsubmit="qaSaveTask(event)" style="display:grid; gap:10px;">
      <div class="field">
        <label class="field-label" for="qa-task-title">Task Title *</label>
        <input id="qa-task-title" class="input" required placeholder="What needs to get done?" />
      </div>
      <div class="field">
        <label class="field-label">Duration</label>
        <div class="qa-chip-row">
          <button type="button" class="qa-chip is-active" data-slots="1" onclick="qaPickSlots(1)">30m</button>
          <button type="button" class="qa-chip" data-slots="2" onclick="qaPickSlots(2)">1h</button>
          <button type="button" class="qa-chip" data-slots="3" onclick="qaPickSlots(3)">1.5h</button>
          <button type="button" class="qa-chip" data-slots="4" onclick="qaPickSlots(4)">2h</button>
          <button type="button" class="qa-chip" data-slots="6" onclick="qaPickSlots(6)">3h</button>
        </div>
        <input type="hidden" id="qa-task-slots" value="1" />
      </div>
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="qa-task-prio">Priority</label>
          <select id="qa-task-prio" class="select">
            <option value="high">High</option>
            <option value="normal" selected>Normal</option>
            <option value="low">Low</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="qa-task-sched">Schedule</label>
          <select id="qa-task-sched" class="select">
            <option value="auto-today" selected>Next open slot today</option>
            <option value="backlog">Unscheduled backlog</option>
          </select>
        </div>
      </div>
      <div class="modal-actions" style="margin-top:4px;">
        <button type="button" class="btn" onclick="document.getElementById('quick-add-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">+ Save Task</button>
      </div>
    </form>

    <form id="qa-form-cat" hidden onsubmit="qaSaveCatalyst(event)" style="display:grid; gap:10px;">
      <div class="field">
        <label class="field-label" for="qa-cat-company">Company *</label>
        <select id="qa-cat-company" class="select" required></select>
      </div>
      <div class="row-2">
        <div class="field">
          <label class="field-label" for="qa-cat-kind">Entry Type</label>
          <select id="qa-cat-kind" class="select" onchange="qaToggleCatKind()">
            <option value="update" selected>Quarterly Update</option>
            <option value="item">Verification Checkpoint</option>
          </select>
        </div>
        <div class="field">
          <label class="field-label" for="qa-cat-qtr">Quarter</label>
          <input id="qa-cat-qtr" class="input" value="Q3 FY27" placeholder="e.g., Q3 FY27" />
        </div>
      </div>
      <div class="field" id="qa-cat-verdict-wrap">
        <label class="field-label" for="qa-cat-verdict">Verdict</label>
        <select id="qa-cat-verdict" class="select">
          <option value="Bullish">Bullish</option>
          <option value="On Track" selected>On Track</option>
          <option value="Mixed">Mixed</option>
          <option value="Red Flag">Red Flag</option>
        </select>
      </div>
      <div class="field">
        <label class="field-label" for="qa-cat-text" id="qa-cat-text-lbl">Update Summary *</label>
        <textarea id="qa-cat-text" class="textarea" rows="3" required placeholder="Quick concall takeaway, metric hit, or new checkpoint…"></textarea>
      </div>
      <div class="modal-actions" style="margin-top:4px;">
        <button type="button" class="btn" onclick="document.getElementById('quick-add-modal').close()">Cancel</button>
        <button type="submit" class="btn btn-primary">+ Save Entry</button>
      </div>
    </form>
  </dialog>

  <!-- Open on Phone / Mobile QR Pairing Modal -->
  <dialog id="phone-pair-modal" style="width:min(440px, 94vw);">
    <h2 style="margin-bottom:6px;">📱 Open on Mobile</h2>
    <p style="font-size:0.82rem; color:var(--muted); margin:0 0 12px;">
      Scan this QR code with your phone camera (on the same Wi-Fi/LAN) to open Task Studio &amp; Catalyst Manager immediately.
    </p>
    <div class="qr-box">
      <img id="phone-qr-img" src="/api/qr.svg" alt="QR code to open Task Studio on mobile" />
    </div>
    <div style="display:flex; gap:6px; margin-top:12px; align-items:center;">
      <input id="phone-share-url" class="input" readonly style="font-family:var(--font-mono); font-size:0.8rem;" />
      <button type="button" class="btn btn-primary btn-sm" onclick="copyText(document.getElementById('phone-share-url').value, 'Mobile URL copied!')">Copy</button>
    </div>
    <div style="margin-top:12px; padding:10px 12px; background:var(--surface-alt); border:1px solid var(--border-subtle); border-radius:8px; font-size:0.78rem; line-height:1.45;">
      <strong>Install as Phone App (PWA):</strong><br />
      • <strong>Android (Chrome):</strong> Tap <code>⋮</code> → <em>Add to Home screen</em> / <em>Install app</em><br />
      • <strong>iPhone (Safari):</strong> Tap <code>Share ↑</code> → <em>Add to Home Screen</em><br />
      <span style="color:var(--muted);">Shortcuts jump straight to Tasks, Catalysts, Mind Map, or Quick Add.</span>
    </div>
    <div class="modal-actions">
      <button type="button" class="btn" onclick="document.getElementById('phone-pair-modal').close()">Done</button>
    </div>
  </dialog>

  <!-- Universal Quick-Add Floating Action Button -->
  <button type="button" class="quick-fab" id="quick-fab" onclick="qaOpen()" title="Quick Add Task or Catalyst (Q)" aria-label="Quick Add">+</button>

  <!-- Fixed Mobile Bottom Navigation Bar (<=768px) -->
  <nav class="mobile-bottom-nav" id="mobile-bottom-nav" aria-label="Mobile navigation">
    <button type="button" class="mb-nav-btn" data-mview="planner" onclick="switchView('planner')">
      <span class="mb-ico">🗓</span><span>Tasks</span><span class="mb-nav-badge" id="mb-pl-badge" hidden>0</span>
    </button>
    <button type="button" class="mb-nav-btn" data-mview="catalysts" onclick="switchView('catalysts')">
      <span class="mb-ico">📈</span><span>Catalysts</span><span class="mb-nav-badge" id="mb-cat-badge" hidden>0</span>
    </button>
    <button type="button" class="mb-nav-btn" data-mview="mindmap" onclick="switchView('mindmap')">
      <span class="mb-ico">🧠</span><span>Mind Map</span>
    </button>
    <button type="button" class="mb-nav-btn" data-mview="batches" onclick="switchView('batches')">
      <span class="mb-ico">⏱</span><span>Batches</span>
    </button>
    <button type="button" class="mb-nav-btn" data-mview="more" onclick="toggleMobileMore(true)">
      <span class="mb-ico">⋯</span><span>More</span>
    </button>
  </nav>

  <!-- Mobile More Drawer Sheet -->
  <div id="mobile-more-sheet" class="mobile-more-sheet" hidden onclick="if(event.target===this) toggleMobileMore(false)">
    <div class="mobile-more-card">
      <div style="display:flex; justify-content:space-between; align-items:center;">
        <strong>More Sections &amp; Tools</strong>
        <button type="button" class="btn btn-xs" onclick="toggleMobileMore(false)">Close</button>
      </div>
      <div class="mobile-more-grid">
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); switchView('diagrams');">◇ Diagrams</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); switchView('prompts');">✦ Prompts</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); switchView('bookmarks');">🔖 Bookmarks</button>
        <button type="button" class="mobile-more-item" id="btn-install-more" hidden onclick="toggleMobileMore(false); installPwaApp();">📲 Install App</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); plOpenSummary();">📋 Task Summary</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); focusOpen();">⏱ Focus Timer</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); openPhoneModal();">📱 Phone QR</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); enableDesktopAlerts();">🔔 Alerts</button>
        <button type="button" class="mobile-more-item" onclick="toggleMobileMore(false); syncNow();">↻ Sync Now</button>
        <button type="button" class="mobile-more-item" onclick="cycleThemeMobile()">🎨 Theme</button>
      </div>
    </div>
  </div>

  <div id="toast" class="toast"></div>
  <div id="files-backdrop" class="files-backdrop" onclick="fsCloseDrawer()"></div>

  <script>
    (function () {
      'use strict';

      // ===================================================================
      // Utilities
      // ===================================================================
      const WORKSPACE_KEY = 'task-studio-unified-v2';
      let toastTimer = null;

      function uid(prefix) {
        return `${prefix}_${Date.now().toString(36)}_${Math.random().toString(36).slice(2, 7)}`;
      }
      function esc(s) {
        return String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
      }
      const ctxMenuEl = document.getElementById('ctx-menu');
      function hideCtxMenu() {
        ctxMenuEl.classList.remove('show');
        ctxMenuEl.innerHTML = '';
      }
      function showCtxMenu(x, y, items) {
        ctxMenuEl.innerHTML = '';
        for (const it of items) {
          if (it.sep) {
            const sep = document.createElement('div');
            sep.className = 'ctx-sep';
            ctxMenuEl.appendChild(sep);
            continue;
          }
          if (it.heading) {
            const hd = document.createElement('div');
            hd.className = 'ctx-label';
            hd.textContent = it.heading;
            ctxMenuEl.appendChild(hd);
            continue;
          }
          const btn = document.createElement('button');
          btn.type = 'button';
          if (it.danger) btn.className = 'ctx-danger';
          if (it.disabled) btn.disabled = true;
          btn.innerHTML = `<span>${esc(it.label)}</span>${it.hint ? `<span style="font-size:0.7rem;color:var(--muted);">${esc(it.hint)}</span>` : ''}`;
          btn.onclick = () => { hideCtxMenu(); it.action(); };
          ctxMenuEl.appendChild(btn);
        }
        ctxMenuEl.classList.add('show');
        const rect = ctxMenuEl.getBoundingClientRect();
        const lx = Math.min(window.innerWidth - rect.width - 8, Math.max(8, x));
        const ly = Math.min(window.innerHeight - rect.height - 8, Math.max(8, y));
        ctxMenuEl.style.left = `${lx}px`;
        ctxMenuEl.style.top = `${ly}px`;
      }
      window.addEventListener('click', e => { if (!ctxMenuEl.contains(e.target)) hideCtxMenu(); });
      window.addEventListener('keydown', e => { if (e.key === 'Escape') hideCtxMenu(); });
      window.addEventListener('scroll', hideCtxMenu, true);

      function showToast(msg) {
        const el = document.getElementById('toast');
        el.textContent = msg;
        el.classList.add('show');
        clearTimeout(toastTimer);
        toastTimer = setTimeout(() => el.classList.remove('show'), 2500);
      }
      function copyText(text, msg = 'Copied to clipboard!') {
        if (!text) return;
        if (navigator.clipboard && window.isSecureContext) {
          navigator.clipboard.writeText(text).then(() => showToast(msg));
        } else {
          const ta = document.createElement('textarea');
          ta.value = text;
          document.body.appendChild(ta);
          ta.select();
          document.execCommand('copy');
          ta.remove();
          showToast(msg);
        }
      }
      function formatDuration(slots) {
        const mins = Math.max(30, slots * 30);
        const h = Math.floor(mins / 60);
        const m = mins % 60;
        if (h === 0) return `${m}m`;
        if (m === 0) return `${h}h`;
        return `${h}h ${m}m`;
      }
      function todayStr() {
        const d = new Date();
        return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
      }
      function slotTime(s) {
        return formatSlot12(s);
      }
      function slotRange(s, span = 1) {
        const e = Math.min(48, s + span);
        return `${formatSlot12(s)}–${formatSlot12(e)}`;
      }
      function dateMs(dateStr, minsFromMidnight) {
        const [y, m, d] = dateStr.split('-').map(Number);
        return new Date(y, m - 1, d, 0, 0, 0, 0).getTime() + minsFromMidnight * 60000;
      }
      function currentSlotIdx() {
        const n = new Date();
        return Math.floor((n.getHours() * 60 + n.getMinutes()) / 30);
      }
      function friendlyDate(dateStr) {
        const [y, m, d] = dateStr.split('-').map(Number);
        return new Date(y, m - 1, d).toLocaleDateString('en-US', { weekday: 'short', month: 'short', day: 'numeric', year: 'numeric' });
      }
      function formatSlot12(s) {
        const total = Math.max(0, Math.min(48, s)) * 30;
        let h = Math.floor(total / 60) % 24;
        const m = total % 60;
        const ap = h >= 12 ? 'PM' : 'AM';
        h = h % 12 || 12;
        return `${h}:${String(m).padStart(2, '0')} ${ap}`;
      }
      function shortDateLabel(dateStr) {
        const [y, m, d] = dateStr.split('-').map(Number);
        const opts = y === new Date().getFullYear()
          ? { month: 'short', day: 'numeric' }
          : { month: 'short', day: 'numeric', year: 'numeric' };
        return new Date(y, m - 1, d).toLocaleDateString('en-US', opts);
      }
      function formatPlannerBadge(t) {
        if (!t || !t.scheduledDate) return { text: 'In Planner', tip: 'Sent to Time Planner (unscheduled)' };
        const startStr = formatSlot12(t.scheduledStartSlot);
        const endSlot = Math.min(48, (t.scheduledStartSlot || 0) + (t.slotsCount || 1));
        const endStr = endSlot === 48 ? '12:00 AM' : formatSlot12(endSlot);
        const dateShort = shortDateLabel(t.scheduledDate);
        return {
          text: `${dateShort}, ${startStr}`,
          tip: `Scheduled: ${friendlyDate(t.scheduledDate)} • ${startStr}–${endStr}`
        };
      }
      function inferType(target, explicit = '') {
        if (explicit === 'link' || explicit === 'folder' || explicit === 'file') return explicit;
        const t = (target || '').trim();
        if (/^https?:\/\//i.test(t)) return 'link';
        if (t.startsWith('\\\\') || /^[A-Za-z]:\\/.test(t)) {
          const base = t.replace(/[\\/]+$/, '').split(/[\\/]/).pop() || '';
          return base.includes('.') && !t.endsWith('\\') ? 'file' : 'folder';
        }
        return 'link';
      }

      // ===================================================================
      // Shared Unified State (Zero iframe overhead)
      // ===================================================================
      function createDefaultMindMap() {
        const r = uid('n'), b1 = uid('n'), b1a = uid('n'), b2 = uid('n'), b2a = uid('n');
        return {
          rootId: r,
          layoutMode: 'balanced',
          nodes: {
            [r]: { id: r, parentId: null, title: 'Project Brainstorm', kind: 'idea', done: false, finalized: false, priority: 'none', notes: 'Double-click any box to edit at full size. Drag corner to resize.', collapsed: false, children: [b1, b2] },
            [b1]: { id: b1, parentId: r, title: 'Ideas to Explore', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [b1a] },
            [b1a]: { id: b1a, parentId: b1, title: 'Outline core architecture options', kind: 'idea', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
            [b2]: { id: b2, parentId: r, title: 'Action Tasks', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [b2a] },
            [b2a]: { id: b2a, parentId: b2, title: 'Finalize design & send to Time Planner', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [] },
          }
        };
      }
      function createBlankMindMap() {
        const r = uid('n');
        return {
          rootId: r,
          layoutMode: 'balanced',
          nodes: { [r]: { id: r, parentId: null, title: 'Central Topic', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [] } }
        };
      }

      let ws = {
        activeView: 'mindmap',
        map: createDefaultMindMap(),
        diagram: {
          direction: 'LR',
          nodes: [
            { id: 'node_1', label: 'Brainstorm Ideas', shape: 'block', x: 60, y: 120, width: 190, height: 80 },
            { id: 'node_2', label: 'Task Ready?', shape: 'decision', x: 310, y: 110, width: 190, height: 100 },
            { id: 'node_3', label: 'Time Planner (30m blocks)', shape: 'component', x: 560, y: 120, width: 220, height: 80 }
          ],
          edges: [
            { id: uid('e'), from: 'node_1', to: 'node_2', label: '' },
            { id: uid('e'), from: 'node_2', to: 'node_3', label: 'Finalize' }
          ],
          mermaidCode: ''
        },
        batches: [],
        prompts: [],
        planner: {
          selectedDate: todayStr(),
          calendarRange: 'workday',
          leftTab: 'todos',
          filter: 'all',
          todos: [],
          blocks: {},
          alerts: [],
          settings: { soundEnabled: true, tone: 'dual-chime', volume: 0.65, defaultLead: 10, browserNotify: false }
        }
      };

      let saveTimer = null;
      let wsVersion = 0;
      let wsHydrated = false;
      let wsSaveInFlight = false;
      let wsHadLocalData = false;

      function setSyncPill(state, text, title) {
        const pill = document.getElementById('sync-pill');
        const label = document.getElementById('sync-pill-text');
        if (!pill || !label) return;
        pill.dataset.state = state;
        label.textContent = text;
        if (title) pill.title = title;
      }

      function serializeWs() {
        return {
          map: ws.map,
          diagram: ws.diagram,
          batches: ws.batches,
          prompts: ws.prompts,
          planner: ws.planner
        };
      }

      function applyWsPayload(parsed) {
        if (!parsed || typeof parsed !== 'object') return;
        if (parsed.map?.rootId && parsed.map?.nodes) ws.map = parsed.map;
        if (parsed.diagram?.nodes) ws.diagram = parsed.diagram;
        if (Array.isArray(parsed.batches)) ws.batches = parsed.batches;
        if (Array.isArray(parsed.prompts)) ws.prompts = parsed.prompts;
        if (parsed.planner) {
          ws.planner = {
            ...ws.planner,
            ...parsed.planner,
            settings: { ...ws.planner.settings, ...(parsed.planner.settings || {}) }
          };
        }
      }

      function writeLocalCache() {
        try { localStorage.setItem(WORKSPACE_KEY, JSON.stringify(serializeWs())); } catch (_) {}
      }

      function isUserActivelyEditing() {
        if (typeof mmEditId !== 'undefined' && mmEditId) return true;
        if (typeof dgEditId !== 'undefined' && dgEditId) return true;
        const el = document.activeElement;
        if (el && ['INPUT', 'TEXTAREA', 'SELECT'].includes(el.tagName)) return true;
        if (document.querySelector('dialog[open]')) return true;
        if (document.querySelector('.modal-backdrop.is-open, .modal.is-open')) return true;
        return false;
      }

      function renderAfterSync(fitMap) {
        const tzEl = document.getElementById('tz-date');
        if (tzEl && ws.planner?.selectedDate) tzEl.value = ws.planner.selectedDate;
        if (!ws.map?.nodes || !ws.map.nodes[mmSelId]) {
          mmSelId = ws.map?.rootId || null;
        }
        updateNavCounts();
        if (ws.activeView === 'mindmap') {
          mmRenderAll();
          if (fitMap) mmFitView();
        } else if (ws.activeView === 'diagrams') {
          dgRenderAll();
        } else if (ws.activeView === 'planner') {
          plRenderAll();
        } else if (ws.activeView === 'batches') {
          btRender();
        } else if (ws.activeView === 'prompts') {
          prRender();
        }
      }

      async function pushWsToServer() {
        if (!wsHydrated) return;
        wsSaveInFlight = true;
        setSyncPill('saving', 'Saving…', 'Saving workspace to SQLite…');
        try {
          const res = await fetch('/api/workspace', {
            method: 'PUT',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify(serializeWs())
          });
          if (!res.ok) throw new Error('HTTP ' + res.status);
          const out = await res.json();
          if (typeof out.version === 'number') wsVersion = out.version;
          writeLocalCache();
          setSyncPill('synced', `Synced v${wsVersion}`, `Saved to SQLite at ${out.updated_at || new Date().toLocaleTimeString()}`);
        } catch (_) {
          setSyncPill('offline', 'Local only', 'Could not reach SQLite server — changes cached locally.');
        } finally {
          wsSaveInFlight = false;
        }
      }

      function saveWs() {
        writeLocalCache();
        if (!wsHydrated) return;
        clearTimeout(saveTimer);
        saveTimer = setTimeout(() => {
          saveTimer = null;
          pushWsToServer();
        }, 180);
      }

      function loadWs() {
        wsHadLocalData = false;
        try {
          const raw = localStorage.getItem(WORKSPACE_KEY);
          if (raw) {
            applyWsPayload(JSON.parse(raw));
            wsHadLocalData = true;
          } else {
            // Seamlessly migrate legacy standalone app keys if present
            const oldMm = localStorage.getItem('todo-brainstorming-mind-map-state-v1');
            if (oldMm) {
              const p = JSON.parse(oldMm);
              if (p?.map?.rootId) { ws.map = p.map; wsHadLocalData = true; }
              if (p?.diagram?.nodes) { ws.diagram = p.diagram; wsHadLocalData = true; }
            }
            const oldPl = localStorage.getItem('todo-30-minute-time-blocker-reminders-state-v1');
            if (oldPl) {
              const p = JSON.parse(oldPl);
              if (Array.isArray(p?.todos)) { ws.planner.todos = p.todos; wsHadLocalData = true; }
              if (p?.blocks) { ws.planner.blocks = p.blocks; wsHadLocalData = true; }
            }
          }
        } catch (_) {}
      }

      async function loadWsFromServer() {
        try {
          const res = await fetch('/api/workspace', { cache: 'no-store' });
          if (!res.ok) throw new Error('HTTP ' + res.status);
          const payload = await res.json();
          if (payload.exists && payload.data) {
            applyWsPayload(payload.data);
            wsVersion = payload.version || 1;
            writeLocalCache();
            wsHydrated = true;
            renderAfterSync(true);
            setSyncPill('synced', `Synced v${wsVersion}`, `Loaded from SQLite (${payload.updated_at || ''})`);
          } else {
            wsHydrated = true;
            if (wsHadLocalData) {
              await pushWsToServer();
            } else {
              setSyncPill('synced', 'Synced v0', 'SQLite workspace ready — first change will save to server.');
            }
          }
        } catch (_) {
          wsHydrated = true;
          setSyncPill('offline', 'Offline', 'SQLite server unreachable — using local browser cache.');
        }
      }

      async function pollWsVersion(force) {
        if (!wsHydrated || wsSaveInFlight || saveTimer) return;
        if (!force && (document.hidden || isUserActivelyEditing())) return;
        try {
          const res = await fetch('/api/workspace/version', { cache: 'no-store' });
          if (!res.ok) return;
          const info = await res.json();
          if (info.exists && typeof info.version === 'number' && info.version > wsVersion) {
            const full = await fetch('/api/workspace', { cache: 'no-store' });
            if (!full.ok) return;
            const payload = await full.json();
            if (payload.exists && payload.data) {
              applyWsPayload(payload.data);
              wsVersion = payload.version || info.version;
              writeLocalCache();
              renderAfterSync(false);
              setSyncPill('synced', `Synced v${wsVersion}`, `Updated from SQLite (${payload.updated_at || ''})`);
              showToast(`Synced latest changes (v${wsVersion})`);
            }
          } else if (force && info.exists) {
            setSyncPill('synced', `Synced v${wsVersion}`, `Up to date (${info.updated_at || ''})`);
          }
        } catch (_) {}
      }

      window.syncNow = function () {
        if (saveTimer) {
          clearTimeout(saveTimer);
          saveTimer = null;
          pushWsToServer();
        } else {
          pollWsVersion(true);
        }
      };

      // Theme & Top Navigation
      window.setTheme = function (theme) {
        if (!['light', 'warm', 'dark'].includes(theme)) theme = 'light';
        document.documentElement.setAttribute('data-theme', theme);
        document.getElementById('themeSelect').value = theme;
        localStorage.setItem('tb_theme', theme);
        const mtc = document.getElementById('meta-theme-color');
        if (mtc) {
          mtc.setAttribute('content', theme === 'dark' ? '#090d14' : (theme === 'warm' ? '#2e261f' : '#0f172a'));
        }
      };

      window.switchView = function (view) {
        if (!['mindmap', 'diagrams', 'planner', 'batches', 'prompts', 'catalysts', 'bookmarks'].includes(view)) view = 'mindmap';
        ws.activeView = view;
        ['mindmap', 'diagrams', 'planner', 'batches', 'prompts', 'catalysts', 'bookmarks'].forEach(v => {
          document.getElementById(`view-${v}`).hidden = v !== view;
        });
        document.querySelectorAll('.nav-tab').forEach(btn => {
          btn.classList.toggle('is-active', btn.dataset.view === view);
        });
        document.querySelectorAll('.mb-nav-btn').forEach(btn => {
          const mv = btn.dataset.mview;
          btn.classList.toggle('is-active', mv === view || (mv === 'more' && ['diagrams', 'prompts', 'bookmarks'].includes(view)));
        });
        if (location.hash !== `#${view}`) history.replaceState(null, '', `#${view}`);
        if (view === 'mindmap') { mmRenderAll(); fsRenderPanels(); }
        if (view === 'diagrams') { dgRenderAll(); fsRenderPanels(); }
        if (view === 'planner') { plRenderAll(); }
        if (view === 'batches') { btRender(); }
        if (view === 'prompts') { prRender(); }
        if (view === 'catalysts') { catLoad(); }
        if (view === 'bookmarks') { bmRender(); }
        saveWs();
      };

      function updateNavCounts() {
        const mmTasks = Object.values(ws.map.nodes).filter(n => n.kind === 'todo' && !n.done).length;
        const plOpen = ws.planner.todos.filter(t => !t.done).length;
        const catCntVal = (catData || []).length;
        document.getElementById('nav-mm-count').textContent = String(mmTasks);
        document.getElementById('nav-dg-count').textContent = String(ws.diagram.nodes.length);
        document.getElementById('nav-pl-count').textContent = String(plOpen);
        document.getElementById('nav-bt-count').textContent = String((ws.batches || []).length);
        const prCnt = document.getElementById('nav-pr-count');
        if (prCnt) prCnt.textContent = String((ws.prompts || []).length);
        const catCnt = document.getElementById('nav-cat-count');
        if (catCnt) catCnt.textContent = String(catCntVal);
        document.getElementById('nav-bm-count').textContent = String(bookmarks.length);
        const mbPl = document.getElementById('mb-pl-badge');
        if (mbPl) { mbPl.textContent = String(plOpen); mbPl.hidden = plOpen === 0; }
        const mbCat = document.getElementById('mb-cat-badge');
        if (mbCat) { mbCat.textContent = String(catCntVal); mbCat.hidden = catCntVal === 0; }
      }

      window.enableDesktopAlerts = function () {
        if (typeof Notification === 'undefined') { showToast('Desktop notifications unavailable in this browser.'); return; }
        Notification.requestPermission().then(p => {
          ws.planner.settings.browserNotify = p === 'granted';
          document.getElementById('btn-desktop-alerts').textContent = p === 'granted' ? 'Alerts On' : 'Alerts Off';
          saveWs();
          showToast(p === 'granted' ? 'Desktop alerts enabled!' : 'Desktop alerts not permitted.');
        });
      };

      // ===================================================================
      // MODULE 1: MIND MAP (Resizable Boxes + Full-Box Inline Edit + Send)
      // ===================================================================
      let mmSelId = null;
      let mmEditId = null;
      let mmFilter = 'all';
      let mmSearch = '';
      let mmPanX = 0, mmPanY = 0, mmZoom = 1;
      let mmPanning = false, mmPanSX = 0, mmPanSY = 0;
      let mmDragId = null, mmDropId = null;
      let mmUndoStack = [], mmRedoStack = [];
      let mmPos = {};

      function mmClone() { return JSON.parse(JSON.stringify(ws.map)); }
      function mmPushUndo() {
        mmUndoStack.push({ map: mmClone(), sel: mmSelId });
        if (mmUndoStack.length > 40) mmUndoStack.shift();
        mmRedoStack = [];
        document.getElementById('mm-undo-btn').disabled = false;
        document.getElementById('mm-redo-btn').disabled = true;
      }
      window.mmUndo = function () {
        if (!mmUndoStack.length) return;
        mmRedoStack.push({ map: mmClone(), sel: mmSelId });
        const snap = mmUndoStack.pop();
        ws.map = snap.map;
        mmSelId = snap.sel && ws.map.nodes[snap.sel] ? snap.sel : ws.map.rootId;
        mmEditId = null;
        syncAllPlannerFromMap();
        document.getElementById('mm-undo-btn').disabled = !mmUndoStack.length;
        document.getElementById('mm-redo-btn').disabled = false;
        mmRenderAll(); saveWs();
      };
      window.mmRedo = function () {
        if (!mmRedoStack.length) return;
        mmUndoStack.push({ map: mmClone(), sel: mmSelId });
        const snap = mmRedoStack.pop();
        ws.map = snap.map;
        mmSelId = snap.sel && ws.map.nodes[snap.sel] ? snap.sel : ws.map.rootId;
        mmEditId = null;
        syncAllPlannerFromMap();
        document.getElementById('mm-undo-btn').disabled = false;
        document.getElementById('mm-redo-btn').disabled = !mmRedoStack.length;
        mmRenderAll(); saveWs();
      };

      function mmNode(id) { return ws.map.nodes[id] || null; }
      function syncPlannerFromNode(n) {
        if (!n) return false;
        let changed = false;
        ws.planner.todos.forEach(t => {
          if (t.sourceNodeId === n.id) {
            const wantDone = n.kind === 'todo' ? !!n.done : false;
            if (t.done !== wantDone) { t.done = wantDone; changed = true; }
            if (n.title && t.title !== n.title) { t.title = n.title; changed = true; }
          }
        });
        return changed;
      }
      function syncAllPlannerFromMap() {
        ws.planner.todos.forEach(t => {
          if (!t.sourceNodeId) return;
          const n = ws.map.nodes[t.sourceNodeId];
          if (n) {
            t.done = n.kind === 'todo' ? !!n.done : false;
            if (n.title) t.title = n.title;
          }
        });
      }
      function mmDepth(id) {
        let d = 0, c = mmNode(id);
        while (c && c.parentId && d < 50) { d++; c = mmNode(c.parentId); }
        return d;
      }
      function mmIsDesc(childId, ancId) {
        let c = mmNode(childId), g = 0;
        while (c && c.parentId && g++ < 80) {
          if (c.parentId === ancId) return true;
          c = mmNode(c.parentId);
        }
        return false;
      }
      function mmSubtreeStats(id) {
        const n = mmNode(id);
        if (!n) return { total: 0, done: 0 };
        let total = 0, done = 0;
        for (const cid of n.children) {
          const ch = mmNode(cid);
          if (!ch) continue;
          if (ch.kind === 'todo') { total++; if (ch.done) done++; }
          const sub = mmSubtreeStats(cid);
          total += sub.total; done += sub.done;
        }
        return { total, done };
      }
      function mmBreadcrumb(id) {
        const parts = [];
        let c = mmNode(id), g = 0;
        while (c && c.parentId && g++ < 30) {
          const p = mmNode(c.parentId);
          if (p && p.id !== ws.map.rootId) parts.unshift(p.title);
          c = p;
        }
        return parts.join(' › ');
      }
      function mmMeasure(node, depth) {
        const title = node.title || 'Untitled';
        const autoW = Math.max(depth === 0 ? 170 : 136, Math.min(depth === 0 ? 320 : 280, (depth === 0 ? 95 : 74) + Math.min(title.length, 32) * 7.2));
        const lines = Math.max(1, Math.ceil(title.length / 26));
        const linkedTask = ws.planner.todos.find(t => t.sourceNodeId === node.id);
        const hasBadges = node.finalized || !!linkedTask || (node.children.length > 0 && mmSubtreeStats(node.id).total > 0);
        const badgeMinW = linkedTask && linkedTask.scheduledDate ? 186 : 0;
        const autoH = (depth === 0 ? 52 : 42) + (lines - 1) * 18 + (hasBadges ? 18 : 0);
        const w = Number(node.customWidth) > 0 ? Math.max(110, Math.min(700, Number(node.customWidth))) : Math.round(Math.max(autoW, badgeMinW));
        const h = Number(node.customHeight) > 0 ? Math.max(38, Math.min(420, Number(node.customHeight))) : Math.round(autoH);
        return { w, h };
      }
      function mmSubH(id, depth) {
        const n = mmNode(id);
        if (!n) return 44;
        const sz = mmMeasure(n, depth);
        if (n.collapsed || !n.children.length) return sz.h;
        let sum = 0;
        n.children.forEach((cid, i) => { sum += mmSubH(cid, depth + 1) + (i > 0 ? 18 : 0); });
        return Math.max(sz.h, sum);
      }
      function mmLayoutSub(id, xAnchor, yCenter, side, depth, bIdx) {
        const n = mmNode(id);
        if (!n) return;
        const sz = mmMeasure(n, depth);
        const x = side === 'right' ? xAnchor : xAnchor - sz.w;
        const y = yCenter - sz.h / 2;
        mmPos[id] = { x, y, w: sz.w, h: sz.h, side, depth, bIdx };
        if (n.collapsed || !n.children.length) return;
        const hs = n.children.map(cid => mmSubH(cid, depth + 1));
        const total = hs.reduce((a, b) => a + b, 0) + Math.max(0, hs.length - 1) * 18;
        let curY = yCenter - total / 2;
        const nextAnchor = side === 'right' ? x + sz.w + 58 : x - 58;
        n.children.forEach((cid, i) => {
          mmLayoutSub(cid, nextAnchor, curY + hs[i] / 2, side, depth + 1, bIdx);
          curY += hs[i] + 18;
        });
      }
      function mmComputeLayout() {
        mmPos = {};
        const root = mmNode(ws.map.rootId);
        if (!root) return;
        const rsz = mmMeasure(root, 0);
        const rx = -rsz.w / 2, ry = -rsz.h / 2;
        mmPos[root.id] = { x: rx, y: ry, w: rsz.w, h: rsz.h, side: 'center', depth: 0, bIdx: 0 };
        if (root.collapsed || !root.children.length) return;
        const right = [], left = [];
        root.children.forEach((cid, i) => {
          if (ws.map.layoutMode === 'tree' || i % 2 === 0) right.push({ id: cid, idx: i });
          else left.push({ id: cid, idx: i });
        });
        const placeSide = (arr, side) => {
          if (!arr.length) return;
          const hs = arr.map(it => mmSubH(it.id, 1));
          const total = hs.reduce((a, b) => a + b, 0) + Math.max(0, hs.length - 1) * 24;
          let curY = -total / 2;
          const anchor = side === 'right' ? rx + rsz.w + 58 : rx - 58;
          arr.forEach((it, i) => {
            mmLayoutSub(it.id, anchor, curY + hs[i] / 2, side, 1, it.idx % 4);
            curY += hs[i] + 24;
          });
        };
        placeSide(right, 'right');
        placeSide(left, 'left');
      }
      function mmMatches(n) {
        if (!n) return false;
        const q = mmSearch.trim().toLowerCase();
        if (q && !(n.title + ' ' + (n.notes || '')).toLowerCase().includes(q)) return false;
        if (mmFilter === 'open') return n.kind === 'todo' && !n.done;
        if (mmFilter === 'final') return n.kind === 'todo' && !!n.finalized;
        if (mmFilter === 'idea') return n.kind === 'idea';
        return true;
      }
      function mmApplyTransform() {
        document.getElementById('mm-stage').style.transform = `translate(${mmPanX}px, ${mmPanY}px) scale(${mmZoom})`;
        document.getElementById('mm-zoom-label').textContent = `${Math.round(mmZoom * 100)}%`;
      }
      function mmRenderEdges() {
        let html = '';
        for (const id of Object.keys(mmPos)) {
          const n = mmNode(id);
          if (!n || !n.parentId || !mmPos[n.parentId]) continue;
          const cp = mmPos[id], pp = mmPos[n.parentId];
          const x1 = cp.side === 'left' ? pp.x : pp.x + pp.w;
          const y1 = pp.y + pp.h / 2;
          const x2 = cp.side === 'left' ? cp.x + cp.w : cp.x;
          const y2 = cp.y + cp.h / 2;
          const dx = Math.abs(x2 - x1) * 0.5;
          const c1x = cp.side === 'left' ? x1 - dx : x1 + dx;
          const c2x = cp.side === 'left' ? x2 + dx : x2 - dx;
          const dim = (mmFilter !== 'all' || mmSearch.trim()) && !mmMatches(n);
          html += `<path class="edge-path edge-b${cp.bIdx}${dim ? ' dimmed' : ''}" d="M${x1},${y1} C${c1x},${y1} ${c2x},${y2} ${x2},${y2}" />`;
        }
        document.getElementById('mm-edges').innerHTML = html;
      }
      function mmRenderNodes() {
        const container = document.getElementById('mm-nodes');
        container.innerHTML = '';
        const hasFilter = mmFilter !== 'all' || mmSearch.trim();
        const q = mmSearch.trim().toLowerCase();

        for (const id of Object.keys(mmPos)) {
          const n = mmNode(id), p = mmPos[id];
          const plannerTask = ws.planner.todos.find(t => t.sourceNodeId === id);
          const el = document.createElement('div');
          el.className = [
            'mm-node',
            `depth-${Math.min(p.depth, 2)}`,
            `b${p.bIdx}`,
            id === mmSelId ? 'is-selected' : '',
            mmEditId === id ? 'is-editing' : '',
            n.kind === 'todo' && n.done ? 'is-done' : '',
            hasFilter && !mmMatches(n) && id !== ws.map.rootId ? 'is-dimmed' : '',
            q && (n.title + ' ' + (n.notes || '')).toLowerCase().includes(q) ? 'is-search-match' : '',
            mmDropId === id ? 'is-drop-target' : ''
          ].filter(Boolean).join(' ');
          el.style.left = `${p.x}px`;
          el.style.top = `${p.y}px`;
          el.style.width = `${p.w}px`;
          el.style.height = `${p.h}px`;
          el.dataset.nodeId = id;

          if (mmEditId === id) {
            const ta = document.createElement('textarea');
            ta.className = 'mm-node-editor';
            ta.value = n.title;
            ta.onmousedown = e => e.stopPropagation();
            ta.onclick = e => e.stopPropagation();
            ta.onkeydown = e => {
              e.stopPropagation();
              if (e.key === 'Escape') {
                e.preventDefault();
                mmEditId = null;
                mmRenderAll();
                document.getElementById('mm-viewport')?.focus();
              } else if (e.key === 'Enter' && !e.shiftKey) {
                e.preventDefault();
                mmApplyTitle(id, ta.value.trim() || n.title);
                mmEditId = null;
                mmRenderAll();
                document.getElementById('mm-viewport')?.focus();
              } else if (e.key === 'Tab' && !e.shiftKey) {
                e.preventDefault();
                mmApplyTitle(id, ta.value.trim() || n.title);
                mmEditId = null;
                mmAddChild(id);
              }
            };
            ta.onblur = () => {
              if (mmEditId === id) {
                mmApplyTitle(id, ta.value.trim() || n.title);
                mmEditId = null;
                mmRenderAll();
              }
            };
            el.appendChild(ta);
            requestAnimationFrame(() => { ta.focus(); ta.select(); });
          } else {
            const inner = document.createElement('div');
            inner.className = 'mm-node-inner';
            if (n.kind === 'todo') {
              const chk = document.createElement('button');
              chk.type = 'button';
              chk.className = `mm-check${n.done ? ' is-done' : ''}`;
              chk.textContent = n.done ? '✓' : '';
              chk.onclick = e => { e.stopPropagation(); mmToggleDone(id); };
              inner.appendChild(chk);
            }
            const title = document.createElement('span');
            title.className = 'mm-node-title';
            title.textContent = n.title;
            inner.appendChild(title);
            if (n.priority && n.priority !== 'none') {
              const dot = document.createElement('span');
              dot.className = `prio-dot prio-${n.priority}`;
              inner.appendChild(dot);
            }
            if (n.children.length > 0 && p.depth > 0) {
              const col = document.createElement('button');
              col.type = 'button';
              col.className = 'collapse-btn';
              col.textContent = n.collapsed ? `+${n.children.length}` : '−';
              col.onclick = e => { e.stopPropagation(); n.collapsed = !n.collapsed; mmRenderAll(); saveWs(); };
              inner.appendChild(col);
            }
            el.appendChild(inner);

            const badges = document.createElement('div');
            badges.className = 'mm-node-badges';
            const st = mmSubtreeStats(id);
            if (n.children.length && st.total > 0) {
              badges.innerHTML += `<span class="mm-badge mm-badge-rollup">${st.done}/${st.total}</span>`;
            }
            if (n.finalized && n.kind === 'todo' && !plannerTask) {
              badges.innerHTML += `<span class="mm-badge mm-badge-final">Finalized</span>`;
            }
            if (plannerTask) {
              const b = formatPlannerBadge(plannerTask);
              badges.innerHTML += `<span class="mm-badge mm-badge-sent" title="${esc(b.tip)}">✓ ${esc(b.text)}</span>`;
            }
            if (n.notes && n.notes.trim()) {
              const nb = document.createElement('button');
              nb.type = 'button';
              nb.className = 'mm-badge mm-badge-notes';
              nb.title = 'Click to view/edit notes in pop-up';
              nb.textContent = 'Notes';
              nb.onmousedown = ev => ev.stopPropagation();
              nb.onclick = ev => { ev.stopPropagation(); mmSelId = id; mmOpenNotesModal(id); };
              badges.appendChild(nb);
            }
            el.appendChild(badges);

            // Drag to reparent
            if (id !== ws.map.rootId) {
              el.draggable = true;
              el.ondragstart = e => { mmDragId = id; e.dataTransfer?.setData('text/plain', id); };
              el.ondragend = () => { mmDragId = null; mmDropId = null; mmRenderCanvas(); };
            }
            el.ondragover = e => {
              if (!mmDragId || mmDragId === id || mmIsDesc(id, mmDragId)) return;
              e.preventDefault();
              if (mmDropId !== id) { mmDropId = id; el.classList.add('is-drop-target'); }
            };
            el.ondragleave = () => { if (mmDropId === id) { mmDropId = null; el.classList.remove('is-drop-target'); } };
            el.ondrop = e => {
              e.preventDefault();
              if (!mmDragId || mmDragId === id || mmIsDesc(id, mmDragId)) return;
              mmReparent(mmDragId, id);
              mmDragId = null; mmDropId = null;
            };
            el.onmousedown = e => e.stopPropagation();
            el.onclick = e => {
              e.stopPropagation();
              if (mmEditId && mmEditId !== id) mmEditId = null;
              mmSelId = id;
              mmRenderAll();
            };
            el.ondblclick = e => { e.stopPropagation(); mmSelId = id; mmEditId = id; mmRenderAll(); };
            el.oncontextmenu = e => {
              e.preventDefault();
              e.stopPropagation();
              mmSelId = id;
              mmRenderAll();
              const isRoot = id === ws.map.rootId;
              const sent = ws.planner.todos.find(t => t.sourceNodeId === id);
              showCtxMenu(e.clientX, e.clientY, [
                { heading: n.kind === 'todo' ? 'Task Options' : 'Idea Options' },
                { label: 'Edit Text (Full Box)', hint: 'F2', action: () => { mmEditId = id; mmRenderAll(); } },
                { label: n.notes && n.notes.trim() ? 'View / Edit Notes…' : 'Add Notes…', action: () => mmOpenNotesModal(id) },
                { label: 'Add Subtopic', hint: 'Tab', action: () => mmAddChild(id) },
                { label: 'Add Sibling', hint: 'Enter', disabled: isRoot, action: () => mmAddSibling() },
                { sep: true },
                { label: n.kind === 'todo' ? 'Convert to Idea' : 'Convert to Task', hint: 'T', action: () => mmToggleKind() },
                { label: n.done ? 'Mark Open' : 'Mark Done', hint: 'Space', action: () => mmToggleDone(id) },
                { label: n.finalized ? 'Unfinalize Task' : 'Mark Finalized', action: () => mmToggleFinalize() },
                { label: sent ? 'Open in Planner' : 'Send → Planner', action: () => mmSendTaskById(id, true) },
                { label: 'Generate AI Prompt…', action: () => { mmSelId = id; mmOpenAiPrompt('selected'); } },
                ...(sent ? [{ label: `Execution Log (${(sent.logs || []).length})…`, action: () => plOpenLogModal(sent.id) }] : []),
                { sep: true },
                { label: 'Auto Size Box', action: () => mmResetSelectedSize() },
                { label: 'Delete Box', hint: 'Del', danger: true, disabled: isRoot, action: () => mmDeleteSelected() }
              ]);
            };
          }

          // Corner resize handle for ideas & tasks
          const handle = document.createElement('div');
          handle.className = 'resize-handle';
          handle.title = 'Drag to resize box';
          handle.draggable = false;
          handle.onpointerdown = e => {
            e.stopPropagation();
            e.preventDefault();
            mmPushUndo();
            const startX = e.clientX, startY = e.clientY;
            const startW = p.w, startH = p.h;
            const onMove = me => {
              const nw = Math.max(110, Math.min(700, Math.round(startW + (me.clientX - startX) / mmZoom)));
              const nh = Math.max(38, Math.min(420, Math.round(startH + (me.clientY - startY) / mmZoom)));
              n.customWidth = nw;
              n.customHeight = nh;
              el.style.width = `${nw}px`;
              el.style.height = `${nh}px`;
              mmPos[id].w = nw;
              mmPos[id].h = nh;
              mmRenderEdges();
              if (mmSelId === id) {
                document.getElementById('mm-insp-w').value = nw;
                document.getElementById('mm-insp-h').value = nh;
              }
            };
            const onUp = () => {
              window.removeEventListener('pointermove', onMove);
              window.removeEventListener('pointerup', onUp);
              window.removeEventListener('pointercancel', onUp);
              mmRenderAll();
              saveWs();
            };
            window.addEventListener('pointermove', onMove);
            window.addEventListener('pointerup', onUp);
            window.addEventListener('pointercancel', onUp);
          };
          el.appendChild(handle);
          container.appendChild(el);
        }

        // Floating action bar on selected node
        const sp = mmPos[mmSelId], sn = mmNode(mmSelId);
        if (sp && sn && mmEditId !== mmSelId) {
          const bar = document.createElement('div');
          bar.className = 'mm-float-bar';
          bar.style.left = `${sp.x}px`;
          bar.style.top = `${sp.y + sp.h + 6}px`;
          bar.onmousedown = e => e.stopPropagation();
          bar.innerHTML = `
            <button type="button" onclick="mmAddChild()">+ Child</button>
            ${mmSelId !== ws.map.rootId ? `<button type="button" onclick="mmAddSibling()">+ Sibling</button>` : ''}
            <button type="button" onclick="mmStartEdit()">Edit</button>
            <button type="button" class="send-btn" onclick="mmSendSelectedToPlanner()">→ Planner</button>
            ${mmSelId !== ws.map.rootId ? `<button type="button" class="del-btn" onclick="mmDeleteSelected()">Del</button>` : ''}
          `;
          container.appendChild(bar);
        }
      }
      function mmRenderCanvas() {
        mmComputeLayout();
        mmRenderEdges();
        mmRenderNodes();
        mmApplyTransform();
      }
      function mmRenderSidebar() {
        const all = Object.values(ws.map.nodes);
        const todos = all.filter(n => n.kind === 'todo');
        const done = todos.filter(n => n.done).length;
        const ideas = all.filter(n => n.kind === 'idea' && n.id !== ws.map.rootId).length;
        const pct = todos.length ? Math.round((done / todos.length) * 100) : 0;
        document.getElementById('mm-stat-done').textContent = done;
        document.getElementById('mm-stat-open').textContent = todos.length - done;
        document.getElementById('mm-stat-ideas').textContent = ideas;
        document.getElementById('mm-prog-pill').textContent = `${pct}%`;
        document.getElementById('mm-prog-fill').style.width = `${pct}%`;

        const sel = mmNode(mmSelId) || mmNode(ws.map.rootId);
        if (sel) {
          const depth = mmDepth(sel.id);
          document.getElementById('mm-insp-depth').textContent = depth === 0 ? 'Root' : depth === 1 ? 'Branch' : `Level ${depth}`;
          const ti = document.getElementById('mm-insp-title');
          if (document.activeElement !== ti) ti.value = sel.title;
          document.getElementById('mm-insp-kind').value = sel.kind;
          document.getElementById('mm-insp-prio').value = sel.priority || 'none';
          const ni = document.getElementById('mm-insp-notes');
          if (document.activeElement !== ni) ni.value = sel.notes || '';
          const sz = mmMeasure(sel, depth);
          document.getElementById('mm-insp-w').value = sel.customWidth || sz.w;
          document.getElementById('mm-insp-h').value = sel.customHeight || sz.h;
          const isRoot = sel.id === ws.map.rootId;
          document.getElementById('mm-insp-up').disabled = isRoot;
          document.getElementById('mm-insp-down').disabled = isRoot;
          document.getElementById('mm-insp-del').disabled = isRoot;
          document.getElementById('mm-insp-final-btn').textContent = sel.finalized ? 'Unfinalize' : 'Mark Finalized';
        }

        const list = document.getElementById('mm-checklist');
        if (!todos.length) {
          list.innerHTML = `<div style="font-size:0.8rem; color:var(--muted); padding:8px;">No tasks yet. Select any idea and press <strong>T</strong> to turn it into a task.</div>`;
        } else {
          const sorted = todos.slice().sort((a, b) => (a.done - b.done) || ((b.finalized ? 1 : 0) - (a.finalized ? 1 : 0)));
          list.innerHTML = sorted.map(t => {
            const sent = ws.planner.todos.find(p => p.sourceNodeId === t.id);
            const crumb = mmBreadcrumb(t.id);
            return `
              <div class="mm-chk-row${t.done ? ' is-done' : ''}${t.id === mmSelId ? ' is-selected' : ''}" onclick="mmSelect('${t.id}', true)">
                <button type="button" class="mm-check${t.done ? ' is-done' : ''}" onclick="event.stopPropagation(); mmToggleDone('${t.id}')">${t.done ? '✓' : ''}</button>
                <div class="mm-chk-body">
                  <div class="mm-chk-title">${esc(t.title)}</div>
                  <div class="mm-chk-meta">
                    ${crumb ? `<span>${esc(crumb)}</span>` : ''}
                    ${t.finalized && !sent ? `<span class="pill pill-amber">Finalized</span>` : ''}
                    ${sent ? `<span class="pill pill-green">${sent.scheduledDate ? esc(slotTime(sent.scheduledStartSlot)) : 'In Planner'}</span>` : ''}
                  </div>
                </div>
                <button type="button" class="btn btn-xs ${sent ? '' : 'btn-success'}" onclick="event.stopPropagation(); mmSendTaskById('${t.id}')">${sent ? 'Open' : 'Send'}</button>
              </div>
            `;
          }).join('');
        }
      }
      function mmRenderAll() {
        if (!mmSelId || !ws.map.nodes[mmSelId]) mmSelId = ws.map.rootId;
        mmRenderCanvas();
        mmRenderSidebar();
        updateNavCounts();
      }
      function mmApplyTitle(id, val) {
        const n = mmNode(id);
        if (!n || !val || n.title === val) return;
        mmPushUndo();
        n.title = val;
        syncPlannerFromNode(n);
        saveWs();
      }
      window.mmSelect = function (id, center) {
        if (!mmNode(id)) return;
        mmSelId = id;
        if (center) {
          let c = mmNode(id);
          while (c && c.parentId) { const p = mmNode(c.parentId); if (p) p.collapsed = false; c = p; }
          mmComputeLayout();
          const vp = document.getElementById('mm-viewport').getBoundingClientRect();
          const pos = mmPos[id];
          if (pos && vp.width) {
            mmPanX = vp.width / 2 - (pos.x + pos.w / 2) * mmZoom;
            mmPanY = vp.height / 2 - (pos.y + pos.h / 2) * mmZoom;
          }
        }
        mmRenderAll();
      };
      window.mmStartEdit = function () { if (mmSelId) { mmEditId = mmSelId; mmRenderAll(); } };
      window.mmAddChild = function (parentId) {
        const pid = parentId || mmSelId || ws.map.rootId;
        const p = mmNode(pid);
        if (!p) return;
        mmPushUndo();
        p.collapsed = false;
        const id = uid('n');
        ws.map.nodes[id] = {
          id, parentId: pid, title: 'New subtopic',
          kind: p.kind === 'todo' ? 'todo' : (pid === ws.map.rootId ? 'idea' : 'todo'),
          done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: []
        };
        p.children.push(id);
        mmSelId = id; mmEditId = id;
        mmRenderAll(); saveWs();
      };
      window.mmAddSibling = function () {
        const cur = mmNode(mmSelId);
        if (!cur || !cur.parentId) { mmAddChild(ws.map.rootId); return; }
        const p = mmNode(cur.parentId);
        mmPushUndo();
        const id = uid('n');
        ws.map.nodes[id] = {
          id, parentId: p.id, title: 'New topic', kind: cur.kind,
          done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: []
        };
        p.children.splice(p.children.indexOf(cur.id) + 1, 0, id);
        mmSelId = id; mmEditId = id;
        mmRenderAll(); saveWs();
      };
      window.mmToggleKind = function () {
        const n = mmNode(mmSelId); if (!n) return;
        mmPushUndo();
        n.kind = n.kind === 'todo' ? 'idea' : 'todo';
        if (n.kind === 'idea') { n.done = false; n.finalized = false; }
        syncPlannerFromNode(n);
        mmRenderAll(); saveWs();
      };
      window.mmToggleDone = function (id) {
        const n = mmNode(id || mmSelId); if (!n) return;
        mmPushUndo();
        n.kind = 'todo';
        n.done = !n.done;
        const synced = syncPlannerFromNode(n);
        mmRenderAll(); saveWs();
        if (synced) showToast(n.done ? 'Task completed (synced with Time Planner)' : 'Task reopened (synced with Time Planner)');
      };
      window.mmToggleFinalize = function () {
        const n = mmNode(mmSelId); if (!n) return;
        mmPushUndo();
        n.kind = 'todo';
        n.finalized = !n.finalized;
        mmRenderAll(); saveWs();
        showToast(n.finalized ? 'Task marked finalized!' : 'Unfinalized');
      };
      window.mmSendTaskById = function (nodeId, switchToPlanner = true) {
        const n = mmNode(nodeId);
        if (!n) return;
        if (n.kind !== 'todo') { n.kind = 'todo'; }
        n.finalized = true;
        let existing = ws.planner.todos.find(t => t.sourceNodeId === n.id);
        if (!existing) {
          existing = {
            id: uid('td'),
            title: n.title,
            priority: n.priority === 'high' || n.priority === 'low' ? n.priority : 'normal',
            category: 'deep-work',
            slotsCount: 1,
            done: !!n.done,
            scheduledDate: null,
            scheduledStartSlot: null,
            dueDate: ws.planner.selectedDate,
            reminder: { enabled: true, leadMinutes: ws.planner.settings.defaultLead, customTime: '', snoozedUntil: null, firedKey: null },
            sourceNodeId: n.id,
            sourceContext: mmBreadcrumb(n.id),
            sourceNotes: n.notes || '',
            createdAt: Date.now()
          };
          ws.planner.todos.unshift(existing);
        } else {
          existing.title = n.title;
          existing.done = n.kind === 'todo' ? !!n.done : false;
        }
        saveWs();
        updateNavCounts();
        if (switchToPlanner) {
          ws.planner.leftTab = 'todos';
          plPickTodoId = existing.scheduledDate ? null : existing.id;
          switchView('planner');
          showToast(existing.scheduledDate ? `"${n.title}" is already scheduled.` : `Sent "${n.title}" — click any 30m slot to schedule!`);
        } else {
          mmRenderAll();
        }
      };
      window.mmSendSelectedToPlanner = function () { mmSendTaskById(mmSelId, true); };
      window.mmSendAllFinalized = function () {
        const list = Object.values(ws.map.nodes).filter(n => n.kind === 'todo' && n.finalized && !n.done);
        if (!list.length) { showToast('Mark tasks "Finalized" first, then click Send Finalized.'); return; }
        let added = 0;
        for (const n of list) {
          if (!ws.planner.todos.some(t => t.sourceNodeId === n.id)) {
            mmSendTaskById(n.id, false);
            added++;
          }
        }
        switchView('planner');
        showToast(added ? `Sent ${added} finalized task(s) to Time Planner!` : 'All finalized tasks are already in Planner.');
      };
      window.mmReparent = function (nodeId, newParentId) {
        const n = mmNode(nodeId), np = mmNode(newParentId);
        if (!n || !np || n.parentId === newParentId) return;
        mmPushUndo();
        const op = mmNode(n.parentId);
        if (op) op.children = op.children.filter(x => x !== nodeId);
        n.parentId = newParentId;
        np.collapsed = false;
        np.children.push(nodeId);
        mmRenderAll(); saveWs();
      };
      window.mmDeleteSelected = function () {
        if (!mmSelId || mmSelId === ws.map.rootId) return;
        mmPushUndo();
        const n = mmNode(mmSelId);
        const p = mmNode(n.parentId);
        if (p) p.children = p.children.filter(x => x !== mmSelId);
        const delRec = id => { const x = mmNode(id); if (!x) return; x.children.forEach(delRec); delete ws.map.nodes[id]; };
        delRec(mmSelId);
        mmSelId = p ? p.id : ws.map.rootId;
        mmEditId = null;
        mmRenderAll(); saveWs();
      };
      window.mmMoveSibling = function (dir) {
        const n = mmNode(mmSelId); if (!n || !n.parentId) return;
        const p = mmNode(n.parentId);
        const i = p.children.indexOf(mmSelId), j = i + dir;
        if (j < 0 || j >= p.children.length) return;
        mmPushUndo();
        [p.children[i], p.children[j]] = [p.children[j], p.children[i]];
        mmRenderAll(); saveWs();
      };
      window.mmInspUpdateTitle = function (val) { const n = mmNode(mmSelId); if (n) { n.title = val || 'Untitled'; syncPlannerFromNode(n); mmRenderCanvas(); mmRenderSidebar(); saveWs(); } };
      window.mmInspUpdateKind = function (val) { const n = mmNode(mmSelId); if (n) { n.kind = val; if (val === 'idea') { n.done = false; n.finalized = false; } syncPlannerFromNode(n); mmRenderAll(); saveWs(); } };
      window.mmInspUpdatePrio = function (val) { const n = mmNode(mmSelId); if (n) { n.priority = val; mmRenderAll(); saveWs(); } };
      window.mmInspUpdateNotes = function (val) {
        const n = mmNode(mmSelId);
        if (!n) return;
        n.notes = val;
        saveWs();
      };

      let mmNotesMode = 'edit';
      window.mmSetNotesMode = function (mode) {
        mmNotesMode = mode;
        const grid = document.getElementById('mm-notes-grid');
        if (grid) {
          grid.classList.remove('mode-edit', 'mode-split', 'mode-preview');
          grid.classList.add(`mode-${mode}`);
        }
        ['edit', 'split', 'preview'].forEach(m => {
          const btn = document.getElementById(`mm-nm-${m}`);
          if (btn) btn.classList.toggle('btn-primary', m === mode);
        });
        if (mode !== 'edit') mmUpdateNotesPreview();
      };

      window.mmUpdateNotesPreview = function () {
        const ta = document.getElementById('mm-notes-input');
        const pv = document.getElementById('mm-notes-preview');
        if (!ta || !pv) return;
        if (typeof catRenderMarkdown === 'function') {
          pv.innerHTML = catRenderMarkdown(ta.value);
        } else {
          pv.textContent = ta.value || '';
        }
      };

      window.mmOpenNotesModal = function (nodeId) {
        const n = mmNode(nodeId || mmSelId);
        if (!n) return;
        document.getElementById('mm-notes-node-id').value = n.id;
        document.getElementById('mm-notes-modal-title').textContent = `Notes — ${n.title || 'Untitled'}`;
        document.getElementById('mm-notes-input').value = n.notes || '';
        mmSetNotesMode(n.notes && n.notes.trim() ? 'preview' : 'edit');
        mmUpdateNotesPreview();
        const dlg = document.getElementById('mm-notes-modal');
        dlg.showModal();
        if (mmNotesMode !== 'preview') {
          setTimeout(() => document.getElementById('mm-notes-input')?.focus(), 20);
        }
      };

      window.mmSaveNotesModal = function () {
        const id = document.getElementById('mm-notes-node-id').value;
        const n = mmNode(id);
        if (!n) return;
        mmPushUndo();
        n.notes = document.getElementById('mm-notes-input').value;
        const ni = document.getElementById('mm-insp-notes');
        if (ni && mmSelId === id) ni.value = n.notes;
        document.getElementById('mm-notes-modal').close();
        mmRenderAll();
        saveWs();
        showToast('Mind map node notes saved');
      };

      // Reliable Escape close for Notes pop-up dialogs (even when textarea is focused)
      window.addEventListener('keydown', e => {
        if (e.key === 'Escape') {
          for (const dlgId of ['mm-notes-modal', 'cat-notes-modal']) {
            const dlg = document.getElementById(dlgId);
            if (dlg && dlg.open) {
              e.preventDefault();
              e.stopPropagation();
              dlg.close();
              return;
            }
          }
        }
        if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') {
          const mmDlg = document.getElementById('mm-notes-modal');
          if (mmDlg && mmDlg.open) {
            e.preventDefault();
            mmSaveNotesModal();
          }
        }
      }, true);
      window.mmInspUpdateSize = function () {
        const n = mmNode(mmSelId); if (!n) return;
        const w = Number(document.getElementById('mm-insp-w').value);
        const h = Number(document.getElementById('mm-insp-h').value);
        if (w >= 110) n.customWidth = Math.min(700, w);
        if (h >= 38) n.customHeight = Math.min(420, h);
        mmRenderCanvas(); saveWs();
      };
      window.mmResetSelectedSize = function () {
        const n = mmNode(mmSelId); if (!n) return;
        delete n.customWidth; delete n.customHeight;
        mmRenderAll(); saveWs();
      };
      window.mmSetLayout = function (mode) {
        ws.map.layoutMode = mode;
        document.getElementById('mm-lay-balanced').classList.toggle('is-active', mode === 'balanced');
        document.getElementById('mm-lay-tree').classList.toggle('is-active', mode === 'tree');
        mmRenderAll(); mmFitView(); saveWs();
      };
      window.mmSetFilter = function (f) {
        mmFilter = f;
        ['all', 'open', 'final', 'idea'].forEach(k => document.getElementById(`mm-flt-${k}`).classList.toggle('is-active', k === f));
        mmRenderCanvas();
      };
      window.mmSetSearch = function (q) { mmSearch = q || ''; mmRenderCanvas(); };
      window.mmAdjustZoom = function (d) {
        const vp = document.getElementById('mm-viewport').getBoundingClientRect();
        const nz = Math.max(0.35, Math.min(2.2, +(mmZoom + d).toFixed(2)));
        const r = nz / mmZoom;
        mmPanX = vp.width / 2 - (vp.width / 2 - mmPanX) * r;
        mmPanY = vp.height / 2 - (vp.height / 2 - mmPanY) * r;
        mmZoom = nz;
        mmApplyTransform();
      };
      window.mmFitView = function () {
        const vp = document.getElementById('mm-viewport').getBoundingClientRect();
        if (!vp.width) return;
        mmComputeLayout();
        const ps = Object.values(mmPos);
        if (!ps.length) return;
        const minX = Math.min(...ps.map(p => p.x)), minY = Math.min(...ps.map(p => p.y));
        const maxX = Math.max(...ps.map(p => p.x + p.w)), maxY = Math.max(...ps.map(p => p.y + p.h));
        const fz = Math.min(1.05, Math.max(0.45, Math.min((vp.width - 100) / Math.max(200, maxX - minX), (vp.height - 100) / Math.max(150, maxY - minY))));
        mmZoom = +fz.toFixed(2);
        mmPanX = vp.width / 2 - ((minX + maxX) / 2) * mmZoom;
        mmPanY = vp.height / 2 - ((minY + maxY) / 2) * mmZoom;
        mmApplyTransform();
      };
      function mmBuildTemplate(tpl, customTitle) {
        const r = uid('n');
        if (tpl === 'blank') {
          return {
            rootId: r, layoutMode: 'balanced',
            nodes: { [r]: { id: r, parentId: null, title: customTitle || 'Central Topic', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [] } }
          };
        }
        if (tpl === 'launch') {
          const a = uid('n'), a1 = uid('n'), b = uid('n'), b1 = uid('n');
          return { rootId: r, layoutMode: 'balanced', nodes: {
            [r]: { id: r, parentId: null, title: customTitle || 'Product Launch', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b] },
            [a]: { id: a, parentId: r, title: 'Positioning', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a1] },
            [a1]: { id: a1, parentId: a, title: 'Draft launch announcement', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Engineering', kind: 'todo', done: false, finalized: false, priority: 'high', notes: '', collapsed: false, children: [b1] },
            [b1]: { id: b1, parentId: b, title: 'Run load & failover test', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [] },
          }};
        }
        if (tpl === 'sprint') {
          const a = uid('n'), a1 = uid('n'), b = uid('n');
          return { rootId: r, layoutMode: 'tree', nodes: {
            [r]: { id: r, parentId: null, title: customTitle || 'Weekly Sprint', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b] },
            [a]: { id: a, parentId: r, title: 'Must-Ship PRs', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [a1] },
            [a1]: { id: a1, parentId: a, title: 'Review edge cases & merge', kind: 'todo', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Research Spike', kind: 'idea', done: false, finalized: false, priority: 'low', notes: '', collapsed: false, children: [] },
          }};
        }
        if (tpl === 'sysdesign') {
          const a = uid('n'), b = uid('n'), c = uid('n'), d = uid('n');
          return { rootId: r, layoutMode: 'balanced', nodes: {
            [r]: { id: r, parentId: null, title: customTitle || 'System Design', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b, c, d] },
            [a]: { id: a, parentId: r, title: 'Requirements & SLAs', kind: 'idea', done: false, finalized: false, priority: 'high', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Architecture & Data Flow', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [] },
            [c]: { id: c, parentId: r, title: 'Storage & Caching', kind: 'todo', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
            [d]: { id: d, parentId: r, title: 'Risks & Rollout Plan', kind: 'todo', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
          }};
        }
        if (tpl === 'goals') {
          const a = uid('n'), b = uid('n'), c = uid('n');
          return { rootId: r, layoutMode: 'tree', nodes: {
            [r]: { id: r, parentId: null, title: customTitle || 'Goal Plan', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b, c] },
            [a]: { id: a, parentId: r, title: 'Core Objectives', kind: 'idea', done: false, finalized: false, priority: 'high', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Key Milestones', kind: 'todo', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
            [c]: { id: c, parentId: r, title: 'Next Actions', kind: 'todo', done: false, finalized: false, priority: 'high', notes: '', collapsed: false, children: [] },
          }};
        }
        return createBlankMindMap();
      }
      window.mmOpenNewModal = function () {
        document.getElementById('mm-new-title').value = '';
        document.getElementById('mm-new-template').value = 'blank';
        document.getElementById('mm-new-modal').showModal();
      };
      window.mmCreateFromModal = function (e) {
        e.preventDefault();
        const tpl = document.getElementById('mm-new-template').value;
        const customTitle = document.getElementById('mm-new-title').value.trim();
        mmPushUndo();
        ws.map = mmBuildTemplate(tpl, customTitle);
        mmSelId = ws.map.rootId;
        mmEditId = null;
        document.getElementById('mm-new-modal').close();
        mmRenderAll();
        mmFitView();
        saveWs();
        showToast('New mind map created! (Ctrl+Z to restore previous)');
      };

      window.mmLoadPreset = function (sel) {
        const v = sel.value; if (!v) return;
        mmPushUndo();
        if (v === 'blank') ws.map = createBlankMindMap();
        else if (v === 'launch') {
          const r = uid('n'), a = uid('n'), a1 = uid('n'), b = uid('n'), b1 = uid('n');
          ws.map = { rootId: r, layoutMode: 'balanced', nodes: {
            [r]: { id: r, parentId: null, title: 'Product Launch', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b] },
            [a]: { id: a, parentId: r, title: 'Positioning', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a1] },
            [a1]: { id: a1, parentId: a, title: 'Draft launch announcement', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Engineering', kind: 'todo', done: false, finalized: false, priority: 'high', notes: '', collapsed: false, children: [b1] },
            [b1]: { id: b1, parentId: b, title: 'Run load & failover test', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [] },
          }};
        } else if (v === 'sprint') {
          const r = uid('n'), a = uid('n'), a1 = uid('n'), b = uid('n');
          ws.map = { rootId: r, layoutMode: 'tree', nodes: {
            [r]: { id: r, parentId: null, title: 'Weekly Sprint', kind: 'idea', done: false, finalized: false, priority: 'none', notes: '', collapsed: false, children: [a, b] },
            [a]: { id: a, parentId: r, title: 'Must-Ship PRs', kind: 'todo', done: false, finalized: true, priority: 'high', notes: '', collapsed: false, children: [a1] },
            [a1]: { id: a1, parentId: a, title: 'Review edge cases & merge', kind: 'todo', done: false, finalized: false, priority: 'medium', notes: '', collapsed: false, children: [] },
            [b]: { id: b, parentId: r, title: 'Research Spike', kind: 'idea', done: false, finalized: false, priority: 'low', notes: '', collapsed: false, children: [] },
          }};
        }
        sel.value = ''; mmSelId = ws.map.rootId; mmEditId = null;
        mmRenderAll(); mmFitView(); saveWs();
      };
      function slugFileName(raw, fallback) {
        const s = String(raw || '').trim().toLowerCase().replace(/[^a-z0-9-_ ]+/g, '').replace(/\s+/g, '-').replace(/-+/g, '-').replace(/^-|-$/g, '');
        return s || fallback;
      }
      function promptSaveFileName(label, defaultBase, ext) {
        const raw = window.prompt(label, `${defaultBase}${ext}`);
        if (raw === null) return null;
        let name = raw.trim().replace(/[<>:"/\\|?*]+/g, '-').replace(/\s+/g, ' ');
        if (!name) name = defaultBase;
        if (!name.toLowerCase().endsWith(ext.toLowerCase())) name += ext;
        return name;
      }
      function mmSerializeOutlineForAi(rootId) {
        const lines = [];
        const walk = (id, d) => {
          const n = mmNode(id); if (!n) return;
          const indent = '  '.repeat(d);
          const parts = [];
          if (n.kind === 'todo') parts.push(n.done ? '[Done]' : '[Task]');
          if (n.priority && n.priority !== 'none') parts.push(`priority:${n.priority}`);
          if (n.finalized) parts.push('finalized');
          const pt = ws.planner.todos.find(t => t.sourceNodeId === n.id);
          if (pt && pt.scheduledDate) {
            const b = formatPlannerBadge(pt);
            parts.push(`scheduled:${b.text}`);
          }
          const tag = parts.length ? ` (${parts.join(', ')})` : '';
          lines.push(`${indent}${d === 0 ? '' : '- '}${n.title}${tag}`);
          if (n.notes && n.notes.trim()) {
            lines.push(`${indent}  Notes: ${n.notes.trim().replace(/\s+/g, ' ')}`);
          }
          n.children.forEach(cid => walk(cid, d + 1));
        };
        walk(rootId, 0);
        return lines.join('\n');
      }
      window.mmRefreshAiPrompt = function () {
        const scope = document.getElementById('mm-ai-scope')?.value || 'all';
        const mode = document.getElementById('mm-ai-mode')?.value || 'research';
        const focus = (document.getElementById('mm-ai-focus')?.value || '').trim();
        const startId = (scope === 'selected' && mmSelId && mmNode(mmSelId)) ? mmSelId : ws.map.rootId;
        const startNode = mmNode(startId);
        if (!startNode) return;
        const crumb = startId !== ws.map.rootId ? mmBreadcrumb(startId) : '';
        const outline = mmSerializeOutlineForAi(startId);

        const modeInstructions = {
          research: [
            '1. Give concrete, verified facts, key benchmarks, and practical specifics for each major branch.',
            '2. Highlight important trade-offs, hidden risks, or constraints I have not listed yet.',
            '3. Separate established facts from assumptions or estimates that need verification.'
          ].join('\n'),
          plan: [
            '1. Convert this brainstorm into a prioritized, step-by-step execution plan.',
            '2. Suggest realistic duration estimates (in 30-min increments), sequencing, and dependencies.',
            '3. Call out the top 3 quick wins to schedule first and any blockers to resolve early.'
          ].join('\n'),
          critique: [
            '1. Act as a sharp, pragmatic reviewer—challenge weak assumptions and vague tasks.',
            '2. Identify missing questions, blind spots, edge cases, and failure modes.',
            '3. Recommend what to cut, simplify, or clarify before executing.'
          ].join('\n'),
          expand: [
            '1. Suggest concrete subtopics, options, and actionable tasks to add under each branch.',
            '2. Keep suggestions specific and non-generic, formatted as a concise indented Markdown outline I can import back into my mind map.',
            '3. Mark actionable items with `- [ ]` checkboxes.'
          ].join('\n')
        };

        const promptParts = [
          `I'm brainstorming the following topic in my mind map and want precise, actionable guidance.`,
          crumb ? `Context path: ${crumb} › ${startNode.title}` : `Topic: ${startNode.title}`,
          '',
          'Mind map outline:',
          outline,
          ''
        ];
        if (focus) {
          promptParts.push(`Specific focus / constraints: ${focus}`, '');
        }
        promptParts.push(
          'Please:',
          modeInstructions[mode] || modeInstructions.research,
          '',
          'Keep your response structured, concrete, and concise—skip generic filler. If a critical detail is missing that would change your recommendation, ask up to 3 focused questions at the end.'
        );
        document.getElementById('mm-ai-output').value = promptParts.join('\n');
      };
      window.mmOpenAiPrompt = function (defaultScope) {
        const dlg = document.getElementById('mm-ai-modal');
        if (!dlg) return;
        const scope = defaultScope || (mmSelId && mmSelId !== ws.map.rootId ? 'selected' : 'all');
        document.getElementById('mm-ai-scope').value = scope;
        mmRefreshAiPrompt();
        dlg.showModal();
      };
      window.mmCopyAiPrompt = function () {
        const txt = document.getElementById('mm-ai-output')?.value || '';
        if (!txt.trim()) return;
        copyText(txt, 'AI prompt copied — paste into Gemini!');
      };

      let mmCurrentFile = '';
      let dgCurrentFile = '';
      let wsFiles = { mindmaps: [], diagrams: [] };

      function mmBuildMarkdown() {
        const lines = [];
        const walk = (id, d) => {
          const n = mmNode(id); if (!n) return;
          const meta = ` <!-- mm:id=${n.id}${n.finalized ? '|final=1' : ''} -->`;
          if (d === 0) lines.push(`# ${n.title}${meta}\n`);
          else lines.push(`${'  '.repeat(d - 1)}- ${n.kind === 'todo' ? (n.done ? '[x] ' : '[ ] ') : ''}${n.title}${n.priority !== 'none' ? ` [${n.priority}]` : ''}${meta}`);
          n.children.forEach(c => walk(c, d + 1));
        };
        walk(ws.map.rootId, 0);
        return lines.join('\n');
      }
      function mmLoadFromMarkdown(text, fileName) {
        const lines = String(text || '').replace(/\r\n?/g, '\n').split('\n').filter(l => l.trim());
        if (!lines.length) { showToast('Markdown file is empty'); return; }
        const extractMeta = (s) => {
          const mm = s.match(/\s*<!--\s*mm:id=([a-zA-Z0-9_-]+)(?:\|final=(1))?\s*-->\s*$/);
          return mm ? { clean: s.slice(0, mm.index).trim(), id: mm[1], finalized: mm[2] === '1' } : { clean: s.trim(), id: null, finalized: false };
        };
        const nodes = {};
        const rMeta = extractMeta(lines[0].replace(/^#+\s*/, ''));
        const rootId = (rMeta.id && !nodes[rMeta.id]) ? rMeta.id : uid('n');
        const rootTitle = rMeta.clean || 'Imported Map';
        nodes[rootId] = { id: rootId, parentId: null, title: rootTitle, kind: 'idea', done: false, finalized: rMeta.finalized, priority: 'none', notes: '', collapsed: false, children: [] };
        const stack = { 0: rootId };
        for (let i = 1; i < lines.length; i++) {
          const m = lines[i].match(/^(\s*)(?:[-*+]|\d+\.)\s+(.*)$/);
          if (!m) continue;
          const depth = Math.floor(m[1].length / 2) + 1;
          const meta = extractMeta(m[2]);
          let txt = meta.clean, kind = 'idea', done = false, priority = 'none';
          const cb = txt.match(/^\[([ xX])\]\s+(.*)$/);
          if (cb) { kind = 'todo'; done = cb[1].toLowerCase() === 'x'; txt = cb[2]; }
          const pm = txt.match(/\s+\[(high|medium|low)\]$/i);
          if (pm) { priority = pm[1].toLowerCase(); txt = txt.slice(0, pm.index).trim(); }
          let pd = depth - 1;
          while (pd > 0 && !stack[pd]) pd--;
          const pid = stack[pd] || rootId;
          const id = (meta.id && !nodes[meta.id]) ? meta.id : uid('n');
          nodes[id] = { id, parentId: pid, title: txt, kind, done, finalized: meta.finalized, priority, notes: '', collapsed: false, children: [] };
          nodes[pid].children.push(id);
          stack[depth] = id;
        }
        const linked = relinkMapWithPlanner(nodes);
        mmPushUndo();
        ws.map = { rootId, layoutMode: 'balanced', nodes };
        mmSelId = rootId;
        mmCurrentFile = fileName || '';
        mmRenderAll(); mmFitView(); saveWs();
        fsRenderPanels();
        showToast(linked ? `Opened ${fileName} (synced ${linked} task(s) with Time Planner)` : `Opened ${fileName}`);
      }
      async function fsSaveServerFile(kind, name, content) {
        try {
          const res = await fetch('/api/files/save', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({ kind, name, content })
          });
          if (!res.ok) return false;
          await fsLoadFiles();
          return true;
        } catch (_) {
          return false;
        }
      }
      window.fsLoadFiles = async function () {
        try {
          const res = await fetch('/api/files');
          if (!res.ok) return;
          const data = await res.json();
          wsFiles = {
            mindmaps: Array.isArray(data.mindmaps) ? data.mindmaps : [],
            diagrams: Array.isArray(data.diagrams) ? data.diagrams : []
          };
          fsRenderPanels();
        } catch (_) {}
      };
      window.fsRenderPanels = function () {
        const panels = document.querySelectorAll('[data-files-panel]');
        if (!panels.length) return;
        const mmRows = wsFiles.mindmaps.length
          ? wsFiles.mindmaps.map(f => {
              const active = mmCurrentFile === f.name && ws.activeView === 'mindmap';
              return `<div class="file-row${active ? ' is-active' : ''}" title="${esc(f.name)}" onclick="fsOpenMindMap('${esc(f.name)}','${esc(f.loc)}')">
                <span style="font-size:0.8rem;">🧠</span>
                <span class="file-row-name">${esc(f.name)}</span>
                ${f.loc === 'root' ? '<span class="file-row-badge">root</span>' : ''}
                <button type="button" class="file-row-del" title="Delete file" onclick="fsDeleteFile('mindmap','${esc(f.name)}','${esc(f.loc)}',event)">×</button>
              </div>`;
            }).join('')
          : `<div class="files-empty">No .md files yet. Click <strong>Save</strong> to save current map.</div>`;

        const dgRows = wsFiles.diagrams.length
          ? wsFiles.diagrams.map(f => {
              const active = dgCurrentFile === f.name && ws.activeView === 'diagrams';
              return `<div class="file-row${active ? ' is-active' : ''}" title="${esc(f.name)}" onclick="fsOpenDiagram('${esc(f.name)}','${esc(f.loc)}')">
                <span style="font-size:0.8rem;">📐</span>
                <span class="file-row-name">${esc(f.name)}</span>
                <button type="button" class="file-row-del" title="Delete file" onclick="fsDeleteFile('diagram','${esc(f.name)}','${esc(f.loc)}',event)">×</button>
              </div>`;
            }).join('')
          : `<div class="files-empty">No diagram files yet. Click <strong>Save</strong> in Diagrams.</div>`;

        const html = `
          <div class="files-head">
            <strong style="font-size:0.84rem;">Files</strong>
            <div style="display:flex; gap:4px; align-items:center;">
              <button type="button" class="btn btn-xs" onclick="fsLoadFiles()" title="Refresh file list">↻</button>
              <button type="button" class="btn btn-xs files-close-btn" onclick="fsCloseDrawer()" title="Close files">×</button>
            </div>
          </div>
          <div class="files-body">
            <div class="files-sec">
              <div class="files-sec-head">
                <span class="files-sec-title">Mind Maps (.md)</span>
                <button type="button" class="btn btn-xs btn-primary" onclick="fsSaveCurrentMindMap()">Save</button>
              </div>
              <div class="files-list">${mmRows}</div>
            </div>
            <div class="files-sec">
              <div class="files-sec-head">
                <span class="files-sec-title">Diagrams</span>
                <button type="button" class="btn btn-xs" onclick="fsSaveCurrentDiagram('.json')">Save</button>
              </div>
              <div class="files-list">${dgRows}</div>
            </div>
          </div>
        `;
        panels.forEach(p => { p.innerHTML = html; });
      };
      window.fsSaveCurrentMindMap = async function () {
        const root = mmNode(ws.map.rootId);
        const defBase = mmCurrentFile ? mmCurrentFile.replace(/\.(md|markdown|txt)$/i, '') : slugFileName(root?.title, 'mindmap');
        const fname = promptSaveFileName('Save mind map to library (.md):', defBase, '.md');
        if (!fname) return;
        const ok = await fsSaveServerFile('mindmap', fname, mmBuildMarkdown());
        if (ok) { mmCurrentFile = fname; fsRenderPanels(); showToast(`Saved "${fname}" to Mind Maps`); }
        else showToast('Could not save file to server');
      };
      window.fsSaveCurrentDiagram = async function (ext = '.json') {
        const defBase = dgCurrentFile ? dgCurrentFile.replace(/\.(json|mmd)$/i, '') : 'design-diagram';
        const fname = promptSaveFileName(`Save diagram to library (${ext}):`, defBase, ext);
        if (!fname) return;
        dgSyncCode();
        const content = ext === '.mmd' ? (ws.diagram.mermaidCode || dgSerialize()) : JSON.stringify(ws.diagram, null, 2);
        const ok = await fsSaveServerFile('diagram', fname, content);
        if (ok) { dgCurrentFile = fname; fsRenderPanels(); showToast(`Saved "${fname}" to Diagrams`); }
        else showToast('Could not save diagram to server');
      };
      window.fsOpenMindMap = async function (name, loc = 'folder') {
        try {
          const res = await fetch(`/api/files/read?kind=mindmap&name=${encodeURIComponent(name)}&loc=${encodeURIComponent(loc)}`);
          if (!res.ok) { showToast('Could not open mind map file'); return; }
          const data = await res.json();
          if (ws.activeView !== 'mindmap') switchView('mindmap');
          mmLoadFromMarkdown(data.content || '', data.name || name);
        } catch (_) {
          showToast('Could not open mind map file');
        }
      };
      window.fsOpenDiagram = async function (name, loc = 'folder') {
        try {
          const res = await fetch(`/api/files/read?kind=diagram&name=${encodeURIComponent(name)}&loc=${encodeURIComponent(loc)}`);
          if (!res.ok) { showToast('Could not open diagram file'); return; }
          const data = await res.json();
          if (ws.activeView !== 'diagrams') switchView('diagrams');
          if (name.toLowerCase().endsWith('.mmd')) {
            document.getElementById('dg-mermaid').value = data.content || '';
            dgImportMermaid();
            dgCurrentFile = data.name || name;
            fsRenderPanels();
            showToast(`Opened "${dgCurrentFile}"`);
          } else {
            const parsed = JSON.parse(data.content || '{}');
            if (!parsed || !Array.isArray(parsed.nodes) || !Array.isArray(parsed.edges)) {
              showToast('Invalid diagram JSON file');
              return;
            }
            dgPushUndo();
            ws.diagram = {
              direction: parsed.direction || 'LR',
              nodes: parsed.nodes,
              edges: parsed.edges,
              mermaidCode: parsed.mermaidCode || ''
            };
            dgSelId = ws.diagram.nodes[0]?.id || null;
            dgEditId = null;
            dgCurrentFile = data.name || name;
            dgSyncCode(); dgRenderAll(); saveWs();
            fsRenderPanels();
            showToast(`Opened "${dgCurrentFile}"`);
          }
        } catch (_) {
          showToast('Could not open diagram file');
        }
      };
      window.fsDeleteFile = async function (kind, name, loc, evt) {
        if (evt) evt.stopPropagation();
        if (!confirm(`Delete "${name}" from ${kind === 'mindmap' ? 'Mind Maps' : 'Diagrams'}?`)) return;
        try {
          const res = await fetch(`/api/files?kind=${encodeURIComponent(kind)}&name=${encodeURIComponent(name)}&loc=${encodeURIComponent(loc)}`, { method: 'DELETE' });
          if (res.ok) {
            if (kind === 'mindmap' && mmCurrentFile === name) mmCurrentFile = '';
            if (kind === 'diagram' && dgCurrentFile === name) dgCurrentFile = '';
            await fsLoadFiles();
            showToast(`Deleted "${name}"`);
          }
        } catch (_) {
          showToast('Delete failed');
        }
      };

      window.mmExportMd = function () {
        const root = mmNode(ws.map.rootId);
        const defBase = mmCurrentFile ? mmCurrentFile.replace(/\.(md|markdown|txt)$/i, '') : slugFileName(root?.title, 'mindmap');
        const fname = promptSaveFileName('Save mind map as (.md):', defBase, '.md');
        if (!fname) return;
        const content = mmBuildMarkdown();
        fsSaveServerFile('mindmap', fname, content);
        mmCurrentFile = fname;
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([content], { type: 'text/markdown' }));
        a.download = fname;
        a.click();
        showToast(`Saved "${fname}"`);
      };
      function relinkMapWithPlanner(nodes) {
        let linked = 0;
        const byTitle = new Map();
        for (const n of Object.values(nodes)) {
          const key = String(n.title || '').trim().toLowerCase();
          if (key && !byTitle.has(key)) byTitle.set(key, n);
        }
        for (const t of ws.planner.todos) {
          let target = (t.sourceNodeId && nodes[t.sourceNodeId]) ? nodes[t.sourceNodeId] : null;
          if (!target && t.title) {
            const key = String(t.title).trim().toLowerCase();
            target = byTitle.get(key) || null;
          }
          if (target) {
            t.sourceNodeId = target.id;
            target.kind = 'todo';
            target.done = !!t.done;
            target.finalized = true;
            linked++;
          }
        }
        return linked;
      }
      window.mmImportMd = async function (input) {
        const file = input.files?.[0]; if (!file) return;
        const text = await file.text();
        input.value = '';
        mmLoadFromMarkdown(text, file.name);
        fsSaveServerFile('mindmap', file.name, text);
      };

      // Mind map canvas pan/zoom/keyboard
      const mmVp = document.getElementById('mm-viewport');
      mmVp.addEventListener('contextmenu', e => {
        if (e.target.closest('.mm-node')) return;
        e.preventDefault();
        showCtxMenu(e.clientX, e.clientY, [
          { heading: 'Mind Map Canvas' },
          { label: 'New Mind Map…', action: () => mmOpenNewModal() },
          { label: 'Add Subtopic to Selected', action: () => mmAddChild() },
          { label: 'Fit to View', action: () => mmFitView() },
          { label: 'Undo', hint: 'Ctrl+Z', disabled: !mmUndoStack.length, action: () => mmUndo() }
        ]);
      });
      mmVp.addEventListener('mousedown', e => {
        if (mmEditId) { mmEditId = null; mmRenderAll(); }
        mmPanning = true;
        mmPanSX = e.clientX - mmPanX;
        mmPanSY = e.clientY - mmPanY;
      });
      window.addEventListener('mousemove', e => {
        if (!mmPanning) return;
        mmPanX = e.clientX - mmPanSX;
        mmPanY = e.clientY - mmPanSY;
        mmApplyTransform();
      });
      window.addEventListener('mouseup', () => { mmPanning = false; });
      mmVp.addEventListener('wheel', e => {
        e.preventDefault();
        const r = mmVp.getBoundingClientRect();
        const mx = e.clientX - r.left, my = e.clientY - r.top;
        const nz = Math.max(0.35, Math.min(2.2, +(mmZoom + (e.deltaY < 0 ? 0.08 : -0.08)).toFixed(2)));
        const k = nz / mmZoom;
        mmPanX = mx - (mx - mmPanX) * k;
        mmPanY = my - (my - mmPanY) * k;
        mmZoom = nz;
        mmApplyTransform();
      }, { passive: false });

      // Touch pan (1 finger) & pinch-zoom (2 fingers) on Mind Map
      let mmTouchMode = null, mmTouchSX = 0, mmTouchSY = 0, mmPinchDist = 0, mmPinchZoom = 1;
      mmVp.addEventListener('touchstart', e => {
        if (e.target.closest('.resize-handle, button, input, textarea, select')) return;
        if (e.touches.length === 1) {
          mmTouchMode = 'pan';
          mmTouchSX = e.touches[0].clientX - mmPanX;
          mmTouchSY = e.touches[0].clientY - mmPanY;
        } else if (e.touches.length === 2) {
          mmTouchMode = 'pinch';
          const dx = e.touches[1].clientX - e.touches[0].clientX;
          const dy = e.touches[1].clientY - e.touches[0].clientY;
          mmPinchDist = Math.hypot(dx, dy) || 1;
          mmPinchZoom = mmZoom;
        }
      }, { passive: true });
      mmVp.addEventListener('touchmove', e => {
        if (mmTouchMode === 'pan' && e.touches.length === 1) {
          e.preventDefault();
          mmPanX = e.touches[0].clientX - mmTouchSX;
          mmPanY = e.touches[0].clientY - mmTouchSY;
          mmApplyTransform();
        } else if (mmTouchMode === 'pinch' && e.touches.length === 2) {
          e.preventDefault();
          const r = mmVp.getBoundingClientRect();
          const t0 = e.touches[0], t1 = e.touches[1];
          const mx = (t0.clientX + t1.clientX) / 2 - r.left;
          const my = (t0.clientY + t1.clientY) / 2 - r.top;
          const dist = Math.hypot(t1.clientX - t0.clientX, t1.clientY - t0.clientY) || 1;
          const nz = Math.max(0.35, Math.min(2.2, +(mmPinchZoom * (dist / mmPinchDist)).toFixed(2)));
          const k = nz / mmZoom;
          mmPanX = mx - (mx - mmPanX) * k;
          mmPanY = my - (my - mmPanY) * k;
          mmZoom = nz;
          mmApplyTransform();
        }
      }, { passive: false });
      mmVp.addEventListener('touchend', e => {
        if (e.touches.length === 0) mmTouchMode = null;
        else if (e.touches.length === 1) {
          mmTouchMode = 'pan';
          mmTouchSX = e.touches[0].clientX - mmPanX;
          mmTouchSY = e.touches[0].clientY - mmPanY;
        }
      });

      // Pinch-zoom support on Diagrams canvas
      const dgScroll = document.querySelector('.dg-canvas-scroll');
      const dgCanvasEl = document.getElementById('dg-canvas');
      if (dgScroll && dgCanvasEl) {
        let dgScale = 1, dgPinchDist = 0, dgPinchBase = 1;
        dgScroll.addEventListener('touchstart', e => {
          if (e.touches.length === 2) {
            dgPinchDist = Math.hypot(e.touches[1].clientX - e.touches[0].clientX, e.touches[1].clientY - e.touches[0].clientY) || 1;
            dgPinchBase = dgScale;
          }
        }, { passive: true });
        dgScroll.addEventListener('touchmove', e => {
          if (e.touches.length === 2) {
            e.preventDefault();
            const d = Math.hypot(e.touches[1].clientX - e.touches[0].clientX, e.touches[1].clientY - e.touches[0].clientY) || 1;
            dgScale = Math.max(0.45, Math.min(2.0, +(dgPinchBase * (d / dgPinchDist)).toFixed(2)));
            dgCanvasEl.style.transformOrigin = '0 0';
            dgCanvasEl.style.transform = `scale(${dgScale})`;
          }
        }, { passive: false });
      }

      // Slide-out Files drawer controls (mobile)
      window.fsToggleDrawer = function () {
        const panels = document.querySelectorAll('[data-files-panel]');
        const bd = document.getElementById('files-backdrop');
        const opening = !Array.from(panels).some(el => el.classList.contains('is-open'));
        panels.forEach(el => el.classList.toggle('is-open', opening));
        if (bd) bd.classList.toggle('is-open', opening);
      };
      window.fsCloseDrawer = function () {
        document.querySelectorAll('[data-files-panel]').forEach(el => el.classList.remove('is-open'));
        const bd = document.getElementById('files-backdrop');
        if (bd) bd.classList.remove('is-open');
      };
      function mmCenterOf(p) { return { cx: p.x + p.w / 2, cy: p.y + p.h / 2 }; }
      function mmEnsureVisible(id) {
        const vpEl = document.getElementById('mm-viewport');
        const pos = mmPos[id];
        if (!vpEl || !pos) return;
        const vp = vpEl.getBoundingClientRect();
        if (!vp.width || !vp.height) return;
        const pad = 48;
        const sx1 = pos.x * mmZoom + mmPanX;
        const sy1 = pos.y * mmZoom + mmPanY;
        const sx2 = (pos.x + pos.w) * mmZoom + mmPanX;
        const sy2 = (pos.y + pos.h) * mmZoom + mmPanY;
        let moved = false;
        if (sx1 < pad) { mmPanX += (pad - sx1); moved = true; }
        else if (sx2 > vp.width - pad) { mmPanX -= (sx2 - (vp.width - pad)); moved = true; }
        if (sy1 < pad) { mmPanY += (pad - sy1); moved = true; }
        else if (sy2 > vp.height - pad) { mmPanY -= (sy2 - (vp.height - pad)); moved = true; }
        if (moved) mmApplyTransform();
      }
      function mmPickVerticalSpatial(curId, dir) {
        const curPos = mmPos[curId];
        if (!curPos) return null;
        const { cx, cy } = mmCenterOf(curPos);
        let bestId = null, bestScore = Infinity;
        for (const [id, p] of Object.entries(mmPos)) {
          if (id === curId) continue;
          const c = mmCenterOf(p);
          const dy = dir === 'up' ? cy - c.cy : c.cy - cy;
          if (dy <= 6) continue;
          const dx = Math.abs(c.cx - cx);
          const sidePenalty = (curPos.side !== 'center' && p.side !== curPos.side) ? 600 : 0;
          const depthPenalty = Math.abs(p.depth - curPos.depth) * 140;
          const score = dy + dx * 0.8 + depthPenalty + sidePenalty;
          if (score < bestScore) { bestScore = score; bestId = id; }
        }
        return bestId;
      }
      window.mmNavigateArrow = function (key) {
        if (!ws.map.rootId) return;
        const curId = mmSelId && mmNode(mmSelId) ? mmSelId : ws.map.rootId;
        const cur = mmNode(curId);
        if (!cur) return;
        if (!mmPos[curId]) mmComputeLayout();
        const curPos = mmPos[curId];
        if (!curPos) return;
        let nextId = null;
        let expanded = false;

        const pickClosestChild = (childIds) => {
          const { cy } = mmCenterOf(curPos);
          let best = childIds[0] || null, bestDist = Infinity;
          for (const cid of childIds) {
            const p = mmPos[cid];
            if (!p) continue;
            const d = Math.abs((p.y + p.h / 2) - cy);
            if (d < bestDist) { bestDist = d; best = cid; }
          }
          return best;
        };

        if (key === 'ArrowRight' || key === 'ArrowLeft') {
          if (curPos.side === 'center') {
            const wantSide = key === 'ArrowRight' ? 'right' : 'left';
            const sideKids = cur.children.filter(cid => mmPos[cid] && mmPos[cid].side === wantSide);
            if (sideKids.length) nextId = pickClosestChild(sideKids);
            else if (cur.collapsed && cur.children.length) {
              cur.collapsed = false;
              expanded = true;
              mmComputeLayout();
              const refreshed = cur.children.filter(cid => mmPos[cid] && mmPos[cid].side === wantSide);
              nextId = pickClosestChild(refreshed.length ? refreshed : cur.children);
            }
          } else {
            const towardChildren = (curPos.side === 'right' && key === 'ArrowRight') || (curPos.side === 'left' && key === 'ArrowLeft');
            if (towardChildren) {
              if (cur.children.length) {
                if (cur.collapsed) {
                  cur.collapsed = false;
                  expanded = true;
                  mmComputeLayout();
                }
                nextId = pickClosestChild(cur.children);
              }
            } else {
              if (cur.parentId && mmNode(cur.parentId)) nextId = cur.parentId;
            }
          }
        } else if (key === 'ArrowUp' || key === 'ArrowDown') {
          const dir = key === 'ArrowUp' ? 'up' : 'down';
          if (cur.parentId && mmNode(cur.parentId)) {
            const sibs = mmNode(cur.parentId).children
              .filter(cid => mmPos[cid] && (curPos.side === 'center' || mmPos[cid].side === curPos.side))
              .sort((a, b) => (mmPos[a].y + mmPos[a].h / 2) - (mmPos[b].y + mmPos[b].h / 2));
            const idx = sibs.indexOf(curId);
            if (dir === 'up' && idx > 0) nextId = sibs[idx - 1];
            else if (dir === 'down' && idx >= 0 && idx < sibs.length - 1) nextId = sibs[idx + 1];
          }
          if (!nextId) nextId = mmPickVerticalSpatial(curId, dir);
        }

        if (nextId && mmNode(nextId)) {
          mmSelId = nextId;
          mmRenderAll();
          mmEnsureVisible(nextId);
          if (expanded) saveWs();
        }
      };

      mmVp.addEventListener('keydown', e => {
        if (mmEditId) return;
        if (e.key === 'Tab' && !e.shiftKey) { e.preventDefault(); mmAddChild(); }
        else if (e.key === 'Enter') { e.preventDefault(); mmAddSibling(); }
        else if (e.key === ' ') { e.preventDefault(); mmToggleDone(); }
        else if (e.key === 't' || e.key === 'T') { e.preventDefault(); mmToggleKind(); }
        else if (e.key === 'F2') { e.preventDefault(); mmStartEdit(); }
        else if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); mmDeleteSelected(); }
        else if (['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key)) { e.preventDefault(); mmNavigateArrow(e.key); }
      });

      // ===================================================================
      // MODULE 2: DIAGRAMS (Full-Length & Breadth Inline Edit + Resize)
      // ===================================================================
      let dgSelId = null;
      let dgEditId = null;
      let dgConnectMode = false;
      let dgConnectSrc = null;
      let dgUndoStack = [], dgRedoStack = [];

      function dgClone() { return JSON.parse(JSON.stringify(ws.diagram)); }
      function dgUpdateUndoBtns() {
        const u = document.getElementById('dg-undo-btn');
        const r = document.getElementById('dg-redo-btn');
        if (u) u.disabled = !dgUndoStack.length;
        if (r) r.disabled = !dgRedoStack.length;
      }
      function dgPushUndo() {
        dgUndoStack.push({ diagram: dgClone(), sel: dgSelId });
        if (dgUndoStack.length > 60) dgUndoStack.shift();
        dgRedoStack = [];
        dgUpdateUndoBtns();
      }
      window.dgUndo = function () {
        if (!dgUndoStack.length) return;
        dgRedoStack.push({ diagram: dgClone(), sel: dgSelId });
        const snap = dgUndoStack.pop();
        ws.diagram = snap.diagram;
        dgSelId = snap.sel && ws.diagram.nodes.some(n => n.id === snap.sel) ? snap.sel : null;
        dgEditId = null;
        dgConnectMode = false;
        dgConnectSrc = null;
        dgUpdateUndoBtns();
        dgRenderAll();
        saveWs();
        showToast('Diagram undone');
      };
      window.dgRedo = function () {
        if (!dgRedoStack.length) return;
        dgUndoStack.push({ diagram: dgClone(), sel: dgSelId });
        const snap = dgRedoStack.pop();
        ws.diagram = snap.diagram;
        dgSelId = snap.sel && ws.diagram.nodes.some(n => n.id === snap.sel) ? snap.sel : null;
        dgEditId = null;
        dgUpdateUndoBtns();
        dgRenderAll();
        saveWs();
        showToast('Diagram redone');
      };
      window.dgDuplicateNode = function (id) {
        const orig = dgNode(id || dgSelId);
        if (!orig) return;
        dgPushUndo();
        let i = 1; while (ws.diagram.nodes.some(n => n.id === `node_${i}`)) i++;
        const copy = { ...JSON.parse(JSON.stringify(orig)), id: `node_${i}`, x: orig.x + 28, y: orig.y + 28 };
        ws.diagram.nodes.push(copy);
        dgSelId = copy.id;
        dgSyncCode(); dgRenderAll(); saveWs();
      };
      window.dgExportJson = function () {
        const defBase = dgCurrentFile ? dgCurrentFile.replace(/\.(json|mmd)$/i, '') : 'design-diagram';
        const fname = promptSaveFileName('Save design diagram as (.json):', defBase, '.json');
        if (!fname) return;
        dgSyncCode();
        const content = JSON.stringify(ws.diagram, null, 2);
        fsSaveServerFile('diagram', fname, content);
        dgCurrentFile = fname;
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([content], { type: 'application/json' }));
        a.download = fname;
        a.click();
        showToast(`Saved "${fname}"`);
      };
      window.dgExportMermaid = function () {
        const defBase = dgCurrentFile ? dgCurrentFile.replace(/\.(json|mmd)$/i, '') : 'design-diagram';
        const fname = promptSaveFileName('Export Mermaid diagram as (.mmd):', defBase, '.mmd');
        if (!fname) return;
        dgSyncCode();
        const content = ws.diagram.mermaidCode || dgSerialize();
        fsSaveServerFile('diagram', fname, content);
        dgCurrentFile = fname;
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([content], { type: 'text/plain' }));
        a.download = fname;
        a.click();
        showToast(`Saved "${fname}"`);
      };
      window.dgImportJson = async function (input) {
        const file = input.files?.[0]; if (!file) return;
        try {
          const parsed = JSON.parse(await file.text());
          if (!parsed || !Array.isArray(parsed.nodes) || !Array.isArray(parsed.edges)) {
            showToast('Invalid diagram JSON file');
            return;
          }
          dgPushUndo();
          ws.diagram = {
            direction: parsed.direction || 'LR',
            nodes: parsed.nodes,
            edges: parsed.edges,
            mermaidCode: parsed.mermaidCode || ''
          };
          dgSelId = ws.diagram.nodes[0]?.id || null;
          dgEditId = null;
          dgSyncCode(); dgRenderAll(); saveWs();
          showToast(`Opened "${file.name}"`);
        } catch (err) {
          showToast('Could not read diagram JSON');
        } finally {
          input.value = '';
        }
      };

      function dgNode(id) { return ws.diagram.nodes.find(n => n.id === id) || null; }
      function dgEnsureSize(n) {
        if (!Number.isFinite(n.width) || n.width < 100) n.width = 180;
        if (!Number.isFinite(n.height) || n.height < 44) n.height = n.shape === 'decision' ? 96 : 76;
      }
      function dgSerialize() {
        const lines = [`flowchart ${ws.diagram.direction}`];
        for (const n of ws.diagram.nodes) {
          const lbl = `"${String(n.label || '').replace(/"/g, '#quot;').replace(/\r?\n/g, '<br/>')}"`;
          const sh = n.shape === 'component' ? `[[${lbl}]]` : n.shape === 'decision' ? `{${lbl}}` : n.shape === 'database' ? `[(${lbl})]` : `[${lbl}]`;
          lines.push(`  ${n.id}${sh}`);
        }
        for (const e of ws.diagram.edges) {
          lines.push(`  ${e.from} ${e.label ? `-->|${e.label.replace(/\|/g, '/')}|` : '-->'} ${e.to}`);
        }
        return lines.join('\n');
      }
      function dgSyncCode() {
        ws.diagram.mermaidCode = dgSerialize();
        const el = document.getElementById('dg-mermaid');
        if (el && document.activeElement !== el) el.value = ws.diagram.mermaidCode;
      }
      function dgBoundaryScale(n, dx, dy) {
        dgEnsureSize(n);
        const hw = n.width / 2, hh = n.height / 2;
        const ax = Math.abs(dx), ay = Math.abs(dy);
        if (n.shape === 'decision') {
          const d = ax / hw + ay / hh;
          return d ? 1 / d : 0;
        }
        return Math.min(ax ? hw / ax : Infinity, ay ? hh / ay : Infinity);
      }
      function dgRenderEdges() {
        const svg = document.getElementById('dg-edges');
        const defs = svg.querySelector('defs');
        svg.innerHTML = '';
        if (defs) svg.appendChild(defs);
        for (const edge of ws.diagram.edges) {
          const f = dgNode(edge.from), t = dgNode(edge.to);
          if (!f || !t) continue;
          dgEnsureSize(f); dgEnsureSize(t);
          const fcx = f.x + f.width / 2, fcy = f.y + f.height / 2;
          const tcx = t.x + t.width / 2, tcy = t.y + t.height / 2;
          const dx = tcx - fcx, dy = tcy - fcy;
          const s1 = dgBoundaryScale(f, dx, dy), s2 = dgBoundaryScale(t, dx, dy);
          const x1 = fcx + dx * s1, y1 = fcy + dy * s1;
          const x2 = tcx - dx * s2, y2 = tcy - dy * s2;
          const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
          line.setAttribute('x1', x1); line.setAttribute('y1', y1);
          line.setAttribute('x2', x2); line.setAttribute('y2', y2);
          svg.appendChild(line);
          if (edge.label) {
            const tx = document.createElementNS('http://www.w3.org/2000/svg', 'text');
            tx.setAttribute('x', (x1 + x2) / 2); tx.setAttribute('y', (y1 + y2) / 2 - 6);
            tx.textContent = edge.label;
            svg.appendChild(tx);
          }
        }
      }
      function dgUpdateCanvasSize() {
        const c = document.getElementById('dg-canvas'), svg = document.getElementById('dg-edges');
        let mx = 0, my = 0;
        for (const n of ws.diagram.nodes) { dgEnsureSize(n); mx = Math.max(mx, n.x + n.width); my = Math.max(my, n.y + n.height); }
        const w = Math.max(920, mx + 80), h = Math.max(540, my + 80);
        c.style.width = `${w}px`; c.style.height = `${h}px`;
        svg.setAttribute('width', w); svg.setAttribute('height', h);
        svg.setAttribute('viewBox', `0 0 ${w} ${h}`);
      }
      function dgRenderAll() {
        document.getElementById('dg-dir').value = ws.diagram.direction;
        dgUpdateCanvasSize();
        dgRenderEdges();
        const container = document.getElementById('dg-nodes');
        container.innerHTML = '';

        for (const n of ws.diagram.nodes) {
          dgEnsureSize(n);
          const el = document.createElement('div');
          el.className = `dg-node dg-node-${n.shape}${n.id === dgSelId ? ' is-selected' : ''}${n.id === dgConnectSrc ? ' is-connect-src' : ''}`;
          el.style.left = `${n.x}px`; el.style.top = `${n.y}px`;
          el.style.width = `${n.width}px`; el.style.height = `${n.height}px`;
          el.dataset.nodeId = n.id;

          if (dgEditId === n.id) {
            // FULL LENGTH & BREADTH textarea overlay — never shrunk or rotated
            const ta = document.createElement('textarea');
            ta.className = 'dg-node-editor';
            ta.value = n.label;
            ta.onpointerdown = e => e.stopPropagation();
            ta.onkeydown = e => {
              if (e.key === 'Escape') { e.preventDefault(); dgEditId = null; dgRenderAll(); }
              else if (e.key === 'Enter' && (e.ctrlKey || e.metaKey || !e.shiftKey)) {
                e.preventDefault();
                if (ta.value !== n.label) dgPushUndo();
                n.label = ta.value;
                dgEditId = null;
                dgSyncCode(); dgRenderAll(); saveWs();
              }
            };
            ta.onblur = () => {
              if (dgEditId === n.id) {
                if (ta.value !== n.label) dgPushUndo();
                n.label = ta.value;
                dgEditId = null;
                dgSyncCode(); dgRenderAll(); saveWs();
              }
            };
            el.appendChild(ta);
            requestAnimationFrame(() => { ta.focus(); ta.select(); });
          } else {
            const face = document.createElement('div');
            face.className = 'dg-node-face';
            if (n.shape === 'decision') {
              const inner = document.createElement('div');
              inner.className = 'dg-node-face-inner';
              inner.textContent = n.label;
              face.appendChild(inner);
            } else {
              face.textContent = n.label;
            }
            el.appendChild(face);

            el.onpointerdown = e => {
              if (e.button !== 0 || e.target.classList.contains('resize-handle')) return;
              if (dgConnectMode) {
                e.preventDefault();
                dgClickConnect(n.id);
                return;
              }
              dgSelId = n.id;
              dgUpdateInspector();
              document.querySelectorAll('.dg-node').forEach(x => x.classList.toggle('is-selected', x.dataset.nodeId === n.id));
              const sx = e.clientX, sy = e.clientY, nx = n.x, ny = n.y;
              let moved = false;
              const mv = me => {
                const dx = me.clientX - sx, dy = me.clientY - sy;
                if (!moved && Math.abs(dx) + Math.abs(dy) > 3) { moved = true; dgPushUndo(); }
                if (!moved) return;
                n.x = Math.max(0, nx + dx); n.y = Math.max(0, ny + dy);
                el.style.left = `${n.x}px`; el.style.top = `${n.y}px`;
                dgUpdateCanvasSize(); dgRenderEdges();
              };
              const up = () => {
                window.removeEventListener('pointermove', mv);
                window.removeEventListener('pointerup', up);
                if (moved) saveWs();
              };
              window.addEventListener('pointermove', mv);
              window.addEventListener('pointerup', up);
            };
            el.ondblclick = e => { e.stopPropagation(); dgSelId = n.id; dgEditId = n.id; dgRenderAll(); };
            el.oncontextmenu = e => {
              e.preventDefault();
              e.stopPropagation();
              dgSelId = n.id;
              dgUpdateInspector();
              document.querySelectorAll('.dg-node').forEach(x => x.classList.toggle('is-selected', x.dataset.nodeId === n.id));
              showCtxMenu(e.clientX, e.clientY, [
                { heading: 'Diagram Box' },
                { label: 'Edit Text (Full Box)', hint: 'Dbl-Click', action: () => { dgEditId = n.id; dgRenderAll(); } },
                { label: 'Connect from Here', action: () => { dgConnectMode = true; dgConnectSrc = n.id; dgRenderAll(); } },
                { label: 'Duplicate Box', action: () => dgDuplicateNode(n.id) },
                { sep: true },
                { label: 'Shape: Block', action: () => { dgPushUndo(); n.shape = 'block'; dgSyncCode(); dgRenderAll(); saveWs(); } },
                { label: 'Shape: Component', action: () => { dgPushUndo(); n.shape = 'component'; dgSyncCode(); dgRenderAll(); saveWs(); } },
                { label: 'Shape: Decision', action: () => { dgPushUndo(); n.shape = 'decision'; dgSyncCode(); dgRenderAll(); saveWs(); } },
                { label: 'Shape: Data Store', action: () => { dgPushUndo(); n.shape = 'database'; dgSyncCode(); dgRenderAll(); saveWs(); } },
                { sep: true },
                { label: 'Reset Size', action: () => dgResetSize() },
                { label: 'Undo Last Action', hint: 'Ctrl+Z', disabled: !dgUndoStack.length, action: () => dgUndo() },
                { label: 'Delete Box', hint: 'Del', danger: true, action: () => dgRemoveSelected() }
              ]);
            };
          }

          // Resize handle
          const rh = document.createElement('div');
          rh.className = 'resize-handle';
          rh.title = 'Drag to resize box';
          rh.onpointerdown = e => {
            e.stopPropagation(); e.preventDefault();
            dgPushUndo();
            const sx = e.clientX, sy = e.clientY, sw = n.width, sh = n.height;
            const mv = me => {
              n.width = Math.max(100, Math.min(800, Math.round(sw + (me.clientX - sx))));
              n.height = Math.max(44, Math.min(500, Math.round(sh + (me.clientY - sy))));
              el.style.width = `${n.width}px`; el.style.height = `${n.height}px`;
              dgUpdateCanvasSize(); dgRenderEdges();
              if (dgSelId === n.id) {
                document.getElementById('dg-insp-w').value = n.width;
                document.getElementById('dg-insp-h').value = n.height;
              }
            };
            const up = () => { window.removeEventListener('pointermove', mv); window.removeEventListener('pointerup', up); saveWs(); };
            window.addEventListener('pointermove', mv); window.addEventListener('pointerup', up);
          };
          el.appendChild(rh);
          container.appendChild(el);
        }

        // Edge chips
        const edgeList = document.getElementById('dg-edge-list');
        edgeList.innerHTML = ws.diagram.edges.map(edge => {
          const f = dgNode(edge.from), t = dgNode(edge.to);
          if (!f || !t) return '';
          return `<span class="dg-edge-chip">${esc(f.label)} → ${esc(t.label)}${edge.label ? ` (${esc(edge.label)})` : ''} <button type="button" onclick="dgRemoveEdge('${edge.id}')">×</button></span>`;
        }).join('');

        dgUpdateInspector();
        dgUpdateUndoBtns();
        dgSyncCode();
        updateNavCounts();
      }
      document.getElementById('dg-canvas').addEventListener('contextmenu', e => {
        if (e.target.closest('.dg-node')) return;
        e.preventDefault();
        showCtxMenu(e.clientX, e.clientY, [
          { heading: 'Diagram Canvas' },
          { label: '+ Add Block', action: () => dgAddNode('block') },
          { label: '+ Add Component', action: () => dgAddNode('component') },
          { label: '+ Add Decision', action: () => dgAddNode('decision') },
          { label: '+ Add Data Store', action: () => dgAddNode('database') },
          { sep: true },
          { label: 'Undo Last Action', hint: 'Ctrl+Z', disabled: !dgUndoStack.length, action: () => dgUndo() },
          { label: 'Redo', hint: 'Ctrl+Y', disabled: !dgRedoStack.length, action: () => dgRedo() }
        ]);
      });
      function dgUpdateInspector() {
        const sel = dgNode(dgSelId);
        const li = document.getElementById('dg-insp-label');
        const sh = document.getElementById('dg-insp-shape');
        const wi = document.getElementById('dg-insp-w');
        const hi = document.getElementById('dg-insp-h');
        li.disabled = !sel; sh.disabled = !sel; wi.disabled = !sel; hi.disabled = !sel;
        if (sel) {
          dgEnsureSize(sel);
          if (document.activeElement !== li) li.value = sel.label;
          sh.value = sel.shape;
          wi.value = sel.width;
          hi.value = sel.height;
        } else {
          li.value = ''; wi.value = ''; hi.value = '';
        }
        document.getElementById('dg-btn-connect').textContent = dgConnectMode ? 'Cancel Connect' : 'Connect';
        document.getElementById('dg-status').textContent = dgConnectMode
          ? (dgConnectSrc ? 'Click target box to finish link' : 'Click source box')
          : (sel ? `Selected: ${sel.label} (${sel.width}×${sel.height})` : 'Double-click any box to edit full size');
      }
      function dgClickConnect(id) {
        if (!dgConnectSrc) { dgConnectSrc = id; dgRenderAll(); return; }
        if (dgConnectSrc === id) { showToast('Choose a different target box.'); return; }
        const lbl = document.getElementById('dg-edge-label').value.trim();
        dgPushUndo();
        ws.diagram.edges.push({ id: uid('e'), from: dgConnectSrc, to: id, label: lbl });
        document.getElementById('dg-edge-label').value = '';
        dgConnectMode = false; dgConnectSrc = null; dgSelId = id;
        dgSyncCode(); dgRenderAll(); saveWs();
      }
      window.dgAddNode = function (shape) {
        let i = 1; while (ws.diagram.nodes.some(n => n.id === `node_${i}`)) i++;
        const lbls = { block: 'Software Block', component: 'Component', decision: 'Decision?', database: 'Data Store' };
        dgPushUndo();
        const n = { id: `node_${i}`, label: lbls[shape] || 'Box', shape, x: 50 + (ws.diagram.nodes.length % 3) * 235, y: 50 + Math.floor(ws.diagram.nodes.length / 3) * 140, width: 190, height: shape === 'decision' ? 100 : 80 };
        ws.diagram.nodes.push(n);
        dgSelId = n.id; dgEditId = n.id;
        dgSyncCode(); dgRenderAll(); saveWs();
      };
      window.dgStartInlineEdit = function () { if (dgSelId) { dgEditId = dgSelId; dgRenderAll(); } else showToast('Select a box first.'); };
      window.dgToggleConnect = function () { dgConnectMode = !dgConnectMode; dgConnectSrc = dgConnectMode ? dgSelId : null; dgRenderAll(); };
      window.dgRemoveSelected = function () {
        if (!dgSelId) return;
        dgPushUndo();
        ws.diagram.nodes = ws.diagram.nodes.filter(n => n.id !== dgSelId);
        ws.diagram.edges = ws.diagram.edges.filter(e => e.from !== dgSelId && e.to !== dgSelId);
        dgSelId = null; dgEditId = null; dgConnectSrc = null; dgConnectMode = false;
        dgSyncCode(); dgRenderAll(); saveWs();
      };
      window.dgRemoveEdge = function (id) { dgPushUndo(); ws.diagram.edges = ws.diagram.edges.filter(e => e.id !== id); dgSyncCode(); dgRenderAll(); saveWs(); };
      window.dgInspUpdateLabel = function (val) { const n = dgNode(dgSelId); if (!n) return; n.label = val; dgSyncCode(); dgRenderAll(); saveWs(); };
      window.dgInspUpdateShape = function (val) { const n = dgNode(dgSelId); if (!n) return; dgPushUndo(); n.shape = val; dgSyncCode(); dgRenderAll(); saveWs(); };
      window.dgInspUpdateSize = function () {
        const n = dgNode(dgSelId); if (!n) return;
        dgPushUndo();
        const w = Number(document.getElementById('dg-insp-w').value);
        const h = Number(document.getElementById('dg-insp-h').value);
        if (w >= 100) n.width = Math.min(800, w);
        if (h >= 44) n.height = Math.min(500, h);
        dgRenderAll(); saveWs();
      };
      window.dgResetSize = function () { const n = dgNode(dgSelId); if (!n) return; dgPushUndo(); n.width = 180; n.height = n.shape === 'decision' ? 96 : 76; dgRenderAll(); saveWs(); };
      window.dgUpdateDir = function (dir) { dgPushUndo(); ws.diagram.direction = dir; dgSyncCode(); dgRenderAll(); saveWs(); };
      window.dgImportMermaid = function () {
        const src = document.getElementById('dg-mermaid').value;
        const lines = src.replace(/\r\n?/g, '\n').split('\n');
        const hdr = lines.find(l => /^\s*(?:flowchart|graph)\s+(TB|TD|BT|RL|LR)/i.test(l));
        if (!hdr) { showToast('Start with e.g. flowchart LR'); return; }
        const dir = hdr.match(/(TB|TD|BT|RL|LR)/i)[1].toUpperCase();
        const nmap = new Map(), edges = [];
        const parseTok = tok => {
          const m = tok.trim().replace(/;$/, '').match(/^([A-Za-z][A-Za-z0-9_-]*)([\s\S]*)$/);
          if (!m) return null;
          let shape = 'block', label = m[1], r = m[2].trim();
          if (/^\[\[.*\]\]$/.test(r)) { shape = 'component'; label = r.slice(2, -2); }
          else if (/^\[\(.*\)\]$/.test(r)) { shape = 'database'; label = r.slice(2, -2); }
          else if (/^\{.*\}$/.test(r)) { shape = 'decision'; label = r.slice(1, -1); }
          else if (/^\[.*\]$/.test(r)) { shape = 'block'; label = r.slice(1, -1); }
          label = label.trim().replace(/^["']|["']$/g, '').replace(/<br\s*\/?>/gi, '\n');
          return { id: m[1], label: label || m[1], shape };
        };
        const ensure = t => {
          const p = parseTok(t); if (!p) return null;
          if (!nmap.has(p.id)) nmap.set(p.id, { ...p, x: 50 + (nmap.size % 3) * 235, y: 50 + Math.floor(nmap.size / 3) * 140, width: 190, height: p.shape === 'decision' ? 100 : 80 });
          else if (t.trim().length > p.id.length) Object.assign(nmap.get(p.id), p);
          return p.id;
        };
        for (const raw of lines) {
          const l = raw.trim();
          if (!l || l.startsWith('%%') || /^(?:flowchart|graph)\s/i.test(l) || /^(?:classDef|class|style)/i.test(l)) continue;
          const em = l.match(/^(.+?)\s*-->\s*(?:\|([^|]*)\|\s*)?(.+)$/);
          if (em) {
            const f = ensure(em[1]), t = ensure(em[3]);
            if (f && t) edges.push({ id: uid('e'), from: f, to: t, label: (em[2] || '').trim() });
          } else ensure(l);
        }
        if (!nmap.size) { showToast('No nodes found in Mermaid code.'); return; }
        dgPushUndo();
        ws.diagram = { direction: dir === 'TB' ? 'TD' : dir, nodes: Array.from(nmap.values()), edges, mermaidCode: src };
        dgSelId = null; dgEditId = null; dgRenderAll(); saveWs();
        showToast(`Drew ${nmap.size} box(es)!`);
      };

      // ===================================================================
      // MODULE 3: TIME PLANNER (30m Granularity, Unrestricted 30m to 5h+)
      // ===================================================================
      let plPickTodoId = null;
      let plEditTodoId = null;
      window.plDoneGroupOpen = false;
      let plEditSlotKey = null;
      let plDragTodoId = null;
      let audioCtx = null;

      function buildDurationOptions(selectedSlots = 1) {
        let html = '';
        for (let s = 1; s <= 10; s++) {
          html += `<option value="${s}"${selectedSlots === s ? ' selected' : ''}>${formatDuration(s)} (${s} slot${s > 1 ? 's' : ''})</option>`;
        }
        const isCustom = selectedSlots > 10;
        html += `<option value="custom"${isCustom ? ' selected' : ''}>Custom (5h+ / any)…</option>`;
        return html;
      }
      function readDurationSlots(selId, customInputId) {
        const sel = document.getElementById(selId);
        if (!sel) return 1;
        if (sel.value === 'custom') {
          const mins = Number(document.getElementById(customInputId)?.value || 330);
          return Math.max(1, Math.round(mins / 30));
        }
        return Math.max(1, Number(sel.value) || 1);
      }
      window.plOnDurSelectChange = function (selId, customInputId) {
        const sel = document.getElementById(selId);
        const wrap = document.getElementById(`${customInputId}-wrap`);
        if (wrap) wrap.hidden = sel.value !== 'custom';
      };
      window.plStepDuration = function (selId, delta, customInputId) {
        const cur = readDurationSlots(selId, customInputId);
        const next = Math.max(1, cur + delta);
        const sel = document.getElementById(selId);
        const wrap = document.getElementById(`${customInputId}-wrap`);
        const ci = document.getElementById(customInputId);
        if (next <= 10) {
          sel.value = String(next);
          if (wrap) wrap.hidden = true;
        } else {
          sel.value = 'custom';
          if (wrap) wrap.hidden = false;
          if (ci) ci.value = next * 30;
        }
      };

      function plFindTodo(id) { return ws.planner.todos.find(t => t.id === id) || null; }
      function plTodosAt(dateStr, s) {
        return ws.planner.todos.filter(t => t.scheduledDate === dateStr && t.scheduledStartSlot !== null && s >= t.scheduledStartSlot && s < t.scheduledStartSlot + (t.slotsCount || 1));
      }
      function plTodoAt(dateStr, s) {
        return plTodosAt(dateStr, s)[0] || null;
      }
      function plCanPlace(dateStr, start, span, ignoreId = null) {
        // Allow overlapping multiple tasks/blocks at the same time; only prevent running past midnight.
        return start >= 0 && start + span <= 48;
      }
      function plPlayChime() {
        if (!ws.planner.settings.soundEnabled) return;
        const AC = window.AudioContext || window.webkitAudioContext;
        if (!AC) return;
        if (!audioCtx) audioCtx = new AC();
        if (audioCtx.state === 'suspended') audioCtx.resume().catch(() => {});
        const v = Math.max(0.05, ws.planner.settings.volume || 0.65);
        const tone = ws.planner.settings.tone;
        const play = (f, o, d, type = 'sine') => {
          const t = audioCtx.currentTime + o;
          const osc = audioCtx.createOscillator(), g = audioCtx.createGain();
          osc.type = type; osc.frequency.setValueAtTime(f, t);
          g.gain.setValueAtTime(0.0001, t);
          g.gain.exponentialRampToValueAtTime(v * 0.35, t + 0.02);
          g.gain.exponentialRampToValueAtTime(0.0001, t + d);
          osc.connect(g); g.connect(audioCtx.destination);
          osc.start(t); osc.stop(t + d + 0.03);
        };
        if (tone === 'soft-bell') play(523.25, 0, 0.9);
        else if (tone === 'crisp-pulse') { play(880, 0, 0.12, 'triangle'); play(1174, 0.16, 0.25, 'triangle'); }
        else if (tone === 'gentle-triad') { play(523, 0, 0.5); play(659, 0.14, 0.5); play(784, 0.28, 0.65); }
        else { play(587.33, 0, 0.4); play(880, 0.16, 0.65); }
      }
      window.plToggleSound = function () {
        ws.planner.settings.soundEnabled = !ws.planner.settings.soundEnabled;
        document.getElementById('pl-sound-btn').textContent = ws.planner.settings.soundEnabled ? 'Sound: On' : 'Sound: Off';
        saveWs();
      };
      window.plUpdateSetting = function (k, v) { ws.planner.settings[k] = v; saveWs(); };
      window.plUpdateVol = function (v) { ws.planner.settings.volume = Number(v) / 100; document.getElementById('pl-vol-lbl').textContent = v; saveWs(); };
      window.plTestAlert = function () {
        plPlayChime();
        ws.planner.alerts.unshift({ id: uid('al'), title: 'Test Reminder — Audio & Banner OK', time: slotTime(currentSlotIdx()) });
        plRenderAlerts();
      };
      window.plDismissAlert = function (id) { ws.planner.alerts = ws.planner.alerts.filter(a => a.id !== id); plRenderAlerts(); saveWs(); };

      function plRenderAlerts() {
        document.getElementById('pl-alerts').innerHTML = ws.planner.alerts.map(a => `
          <div class="pl-alert">
            <div><strong>${esc(a.title)}</strong> <span style="font-size:0.78rem; color:var(--muted);">(${esc(a.time)})</span></div>
            <button type="button" class="btn btn-sm" onclick="plDismissAlert('${a.id}')">Dismiss</button>
          </div>
        `).join('');
      }
      // Build crisp 12-hour & 60-minute SVG dial ticks once
      (function initAnalogClockTicks() {
        const g = document.getElementById('pl-clock-ticks');
        if (!g || g.childElementCount) return;
        let svg = '';
        for (let i = 0; i < 60; i++) {
          const isHour = i % 5 === 0;
          const isMajor = i % 15 === 0;
          const ang = (i * 6 - 90) * Math.PI / 180;
          const rOut = 62;
          const rIn = isMajor ? 53 : (isHour ? 55 : 59);
          const x1 = (80 + rIn * Math.cos(ang)).toFixed(2);
          const y1 = (80 + rIn * Math.sin(ang)).toFixed(2);
          const x2 = (80 + rOut * Math.cos(ang)).toFixed(2);
          const y2 = (80 + rOut * Math.sin(ang)).toFixed(2);
          svg += `<line class="pl-clock-tick" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke-width="${isMajor ? 2.4 : (isHour ? 1.7 : 0.9)}" opacity="${isHour ? 0.9 : 0.45}"></line>`;
        }
        g.innerHTML = svg;
      })();

      function plUpdateAnalogHero(now) {
        const hrs = now.getHours();
        const mins = now.getMinutes();
        const secs = now.getSeconds();
        const secDeg = secs * 6;
        const minDeg = mins * 6 + secs * 0.1;
        const hrDeg = (hrs % 12) * 30 + mins * 0.5;
        const hh = document.getElementById('pl-hand-hour');
        const mh = document.getElementById('pl-hand-min');
        const sh = document.getElementById('pl-hand-sec');
        if (hh) hh.setAttribute('transform', `rotate(${hrDeg} 80 80)`);
        if (mh) mh.setAttribute('transform', `rotate(${minDeg} 80 80)`);
        if (sh) sh.setAttribute('transform', `rotate(${secDeg} 80 80)`);

        const frac = (hrs * 3600 + mins * 60 + secs) / 86400;
        const arc = document.getElementById('pl-clock-day-arc');
        const circ = 464.96;
        if (arc) arc.setAttribute('stroke-dashoffset', (circ * (1 - frac)).toFixed(2));
        const pctEl = document.getElementById('pl-kpi-day-pct');
        if (pctEl) pctEl.textContent = `Day ${Math.round(frac * 100)}% elapsed`;

        const dateEl = document.getElementById('pl-kpi-date');
        if (dateEl) {
          dateEl.textContent = new Intl.DateTimeFormat('en-US', {
            weekday: 'short', month: 'short', day: 'numeric', year: 'numeric'
          }).format(now);
        }
        const tzEl = document.getElementById('pl-kpi-tz');
        if (tzEl) {
          const tzName = Intl.DateTimeFormat().resolvedOptions().timeZone || 'Local';
          tzEl.textContent = tzName.replace(/_/g, ' ');
        }

        // Now / Next scheduled task spotlight
        const todayKey = todayStr();
        const curMin = hrs * 60 + mins;
        const todayTasks = (ws.planner?.todos || [])
          .filter(t => !t.done && t.scheduledDate === todayKey && typeof t.scheduledStartSlot === 'number')
          .sort((a, b) => a.scheduledStartSlot - b.scheduledStartSlot);
        const nowTitleEl = document.getElementById('pl-kpi-now-title');
        const nextSubEl = document.getElementById('pl-kpi-next');
        if (nowTitleEl && nextSubEl) {
          const active = todayTasks.find(t => {
            const s = t.scheduledStartSlot * 30;
            const e = s + (t.slotsCount || t.durationSlots || 1) * 30;
            return curMin >= s && curMin < e;
          });
          if (active) {
            const eMin = (active.scheduledStartSlot + (active.slotsCount || active.durationSlots || 1)) * 30;
            const left = Math.max(0, eMin - curMin);
            nowTitleEl.textContent = active.title;
            nextSubEl.textContent = `In progress · ${left}m remaining`;
          } else {
            const upcoming = todayTasks.find(t => t.scheduledStartSlot * 30 > curMin);
            if (upcoming) {
              const sMin = upcoming.scheduledStartSlot * 30;
              const diff = sMin - curMin;
              const eta = diff >= 60 ? `${Math.floor(diff / 60)}h ${diff % 60}m` : `${diff}m`;
              nowTitleEl.textContent = upcoming.title;
              nextSubEl.textContent = `Starts in ${eta} (${formatSlot12(upcoming.scheduledStartSlot)})`;
            } else {
              nowTitleEl.textContent = todayTasks.length ? 'All done for now' : 'Clear schedule';
              nextSubEl.textContent = 'No upcoming tasks today';
            }
          }
        }

        // Sync progress bars from KPI text
        const tDone = (ws.planner?.todos || []).filter(t => t.done).length;
        const tAll = (ws.planner?.todos || []).length;
        const tBar = document.getElementById('pl-kpi-tasks-bar');
        if (tBar) tBar.style.width = tAll ? `${Math.round((tDone / tAll) * 100)}%` : '0%';
        const selD = ws.planner?.selectedDate || todayKey;
        const bSlots = (ws.planner?.todos || [])
          .filter(t => t.scheduledDate === selD && typeof t.scheduledStartSlot === 'number')
          .reduce((acc, t) => acc + (t.slotsCount || t.durationSlots || 1), 0);
        const bBar = document.getElementById('pl-kpi-blocked-bar');
        if (bBar) bBar.style.width = `${Math.min(100, Math.round((bSlots / 48) * 100))}%`;
      }

      function plTickClock() {
        const now = new Date();
        document.getElementById('pl-kpi-clock').textContent = new Intl.DateTimeFormat('en-US', {
          hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: true
        }).format(now);
        plUpdateAnalogHero(now);
        const btClk = document.getElementById('bt-live-clock');
        if (btClk) btClk.textContent = new Intl.DateTimeFormat('en-US', { hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: true }).format(now);
        if (ws.activeView === 'batches') btUpdateNowLine();
        if (ws.activeView === 'planner' && ws.planner.leftTab === 'time') {
          function getLocalCountryLabel() {
            const tz = Intl.DateTimeFormat().resolvedOptions().timeZone || '';
            const map = {
              'Asia/Kolkata': 'India', 'Asia/Calcutta': 'India',
              'America/New_York': 'United States', 'America/Chicago': 'United States',
              'America/Denver': 'United States', 'America/Los_Angeles': 'United States',
              'Europe/London': 'United Kingdom', 'Europe/Dublin': 'Ireland',
              'Europe/Paris': 'France', 'Europe/Berlin': 'Germany',
              'Europe/Zurich': 'Switzerland', 'Europe/Amsterdam': 'Netherlands',
              'Asia/Singapore': 'Singapore', 'Asia/Tokyo': 'Japan',
              'Asia/Hong_Kong': 'Hong Kong', 'Asia/Shanghai': 'China',
              'Asia/Dubai': 'UAE', 'Australia/Sydney': 'Australia',
              'Australia/Melbourne': 'Australia', 'America/Toronto': 'Canada',
              'America/Vancouver': 'Canada', 'America/Sao_Paulo': 'Brazil',
              'Asia/Seoul': 'South Korea', 'Pacific/Auckland': 'New Zealand',
              'Africa/Johannesburg': 'South Africa'
            };
            const name = map[tz] || (tz.includes('/') ? tz.split('/').pop().replace(/_/g, ' ') : 'System');
            return `Local (${name})`;
          }
          const zones = [
            { name: getLocalCountryLabel(), tz: undefined },
            { name: 'New York', tz: 'America/New_York' },
            { name: 'London', tz: 'Europe/London' },
            { name: 'Tokyo', tz: 'Asia/Tokyo' },
          ];
          const cards = zones.map(z => {
            const base = z.tz ? { timeZone: z.tz } : {};
            const p24 = Object.fromEntries(new Intl.DateTimeFormat('en-US', { ...base, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hourCycle: 'h23' }).formatToParts(now).map(x => [x.type, x.value]));
            const sortKey = `${p24.year}-${p24.month}-${p24.day} ${p24.hour}:${p24.minute}`;
            const time12 = new Intl.DateTimeFormat('en-US', { ...base, hour: '2-digit', minute: '2-digit', hour12: true }).format(now);
            const [tNum, ampm] = time12.split(' ');
            const dateLbl = new Intl.DateTimeFormat('en-US', { ...base, weekday: 'short', month: 'short', day: 'numeric', year: 'numeric' }).format(now);
            const tzPart = new Intl.DateTimeFormat('en-US', { ...base, timeZoneName: 'short' }).formatToParts(now).find(x => x.type === 'timeZoneName')?.value || '';
            return { sortKey, html: `<div class="wc-card"><div class="wc-meta"><small>${z.name}</small><small>${esc(tzPart)}</small></div><strong>${esc(tNum)}<span class="wc-ampm">${esc(ampm || '')}</span></strong><span class="wc-date">${esc(dateLbl)}</span></div>` };
          });
          cards.sort((a, b) => a.sortKey.localeCompare(b.sortKey));
          document.getElementById('pl-wc-strip').innerHTML = cards.map(c => c.html).join('');
        }
        // Check today's reminders
        const today = todayStr();
        const nowMs = now.getTime();
        let fired = false;
        for (const t of ws.planner.todos) {
          if (t.done || !t.reminder?.enabled || t.scheduledDate !== today || t.scheduledStartSlot === null) continue;
          const trigMs = dateMs(today, t.scheduledStartSlot * 30) - (t.reminder.leadMinutes || 0) * 60000;
          const key = `${today}|${t.scheduledStartSlot}|${t.reminder.leadMinutes || 0}`;
          if (t.reminder.firedKey !== key && nowMs >= trigMs && nowMs <= trigMs + 20 * 60000) {
            t.reminder.firedKey = key;
            ws.planner.alerts.unshift({ id: uid('al'), title: t.title, time: slotTime(t.scheduledStartSlot) });
            if (ws.planner.settings.browserNotify && typeof Notification !== 'undefined' && Notification.permission === 'granted') {
              new Notification(`Reminder: ${t.title}`, { body: `Scheduled at ${slotTime(t.scheduledStartSlot)}` });
            }
            fired = true;
          }
        }
        if (fired) { plPlayChime(); plRenderAlerts(); saveWs(); }
      }
      window.plSwitchLeft = function (tab) {
        ws.planner.leftTab = tab;
        ['todos', 'rems', 'time'].forEach(k => {
          document.getElementById(`pl-tab-${k}`).classList.toggle('is-active', k === tab);
          document.getElementById(`pl-left-${k}`).hidden = k !== tab;
        });
        if (tab === 'time') plTickClock();
        if (tab === 'rems') plRenderRemQueue();
      };
      window.plAddTodo = function (e) {
        e.preventDefault();
        const title = document.getElementById('pl-new-title').value.trim();
        if (!title) return;
        const slotsCount = readDurationSlots('pl-new-dur', 'pl-new-dur-custom');
        const sv = document.getElementById('pl-new-slot').value;
        const startSlot = sv === '' ? null : Number(sv);
        if (startSlot !== null && !plCanPlace(ws.planner.selectedDate, startSlot, slotsCount)) {
          showToast(`Cannot fit ${formatDuration(slotsCount)} at ${slotTime(startSlot)} (runs past midnight).`);
          return;
        }
        const repeatRule = document.getElementById('pl-new-repeat')?.value || 'none';
        ws.planner.todos.unshift({
          id: uid('td'), title,
          priority: document.getElementById('pl-new-prio').value,
          category: document.getElementById('pl-new-cat').value,
          slotsCount, done: false,
          repeat: repeatRule,
          scheduledDate: startSlot !== null ? ws.planner.selectedDate : null,
          scheduledStartSlot: startSlot,
          dueDate: ws.planner.selectedDate,
          reminder: { enabled: document.getElementById('pl-new-rem').checked, leadMinutes: Number(document.getElementById('pl-new-lead').value), firedKey: null },
          createdAt: Date.now()
        });
        document.getElementById('pl-new-title').value = '';
        document.getElementById('pl-new-slot').value = '';
        const repEl = document.getElementById('pl-new-repeat');
        if (repEl) repEl.value = 'none';
        plRenderAll(); saveWs();
        showToast(`Added "${title}" (${formatDuration(slotsCount)})${repeatRule !== 'none' ? ' · ↻ ' + repeatRule : ''}`);
      };
      function plNextRecurDate(baseDateStr, rule) {
        const base = baseDateStr || todayStr();
        const [y, m, d] = String(base).split('-').map(Number);
        const dt = new Date(y, (m || 1) - 1, d || 1);
        if (rule === 'weekly') { dt.setDate(dt.getDate() + 7); }
        else if (rule === 'weekdays') {
          dt.setDate(dt.getDate() + 1);
          while (dt.getDay() === 0 || dt.getDay() === 6) dt.setDate(dt.getDate() + 1);
        } else {
          dt.setDate(dt.getDate() + 1);
        }
        return `${dt.getFullYear()}-${String(dt.getMonth() + 1).padStart(2, '0')}-${String(dt.getDate()).padStart(2, '0')}`;
      }
      function isTaskOverdue(t) {
        if (!t || t.done || !t.scheduledDate) return false;
        const today = todayStr();
        if (String(t.scheduledDate) < today) return true;
        if (String(t.scheduledDate) === today && t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined) {
          const now = new Date();
          const curMin = now.getHours() * 60 + now.getMinutes();
          const endMin = (Number(t.scheduledStartSlot) + Number(t.slotsCount || 1)) * 30;
          return endMin <= curMin;
        }
        return false;
      }
      window.plSetFilter = function (f) {
        ws.planner.filter = f;
        ['all', 'open', 'sched', 'unsched', 'overdue', 'done'].forEach(k => {
          const map = { open: 'active', sched: 'scheduled', unsched: 'unscheduled' };
          const el = document.getElementById(`pl-flt-${k}`);
          if (el) el.classList.toggle('is-active', (map[k] || k) === f);
        });
        plRenderTodos();
      };
      window.plToggleDone = function (id) {
        const t = plFindTodo(id); if (!t) return;
        t.done = !t.done;
        t.completedAt = t.done ? todayStr() : null;
        let synced = false;
        if (t.sourceNodeId && ws.map.nodes[t.sourceNodeId]) {
          ws.map.nodes[t.sourceNodeId].kind = 'todo';
          ws.map.nodes[t.sourceNodeId].done = t.done;
          synced = true;
        }
        let spawnedDate = '';
        if (t.done && t.repeat && t.repeat !== 'none' && !t._repeatSpawned) {
          const nxtDate = plNextRecurDate(t.scheduledDate || todayStr(), t.repeat);
          t._repeatSpawned = true;
          ws.planner.todos.unshift({
            id: uid('td'),
            title: t.title,
            priority: t.priority || 'normal',
            category: t.category || 'deep-work',
            slotsCount: t.slotsCount || 1,
            done: false,
            repeat: t.repeat,
            scheduledDate: nxtDate,
            scheduledStartSlot: t.scheduledStartSlot !== undefined ? t.scheduledStartSlot : null,
            dueDate: nxtDate,
            reminder: t.reminder ? { enabled: !!t.reminder.enabled, leadMinutes: t.reminder.leadMinutes || 10, firedKey: null } : { enabled: false, leadMinutes: 10, firedKey: null },
            createdAt: Date.now()
          });
          spawnedDate = nxtDate;
        }
        plRenderAll(); saveWs();
        if (spawnedDate) showToast(`Done! Next occurrence scheduled for ${shortDateLabel(spawnedDate)}`);
        else if (synced) showToast(t.done ? 'Task completed (synced with Mind Map)' : 'Task reopened (synced with Mind Map)');
      };
      window.plDeleteTodo = function (id) {
        ws.planner.todos = ws.planner.todos.filter(t => t.id !== id);
        if (plPickTodoId === id) plPickTodoId = null;
        plRenderAll(); saveWs();
      };
      window.plClearDone = function () { ws.planner.todos = ws.planner.todos.filter(t => !t.done); plRenderAll(); saveWs(); };
      window.plUnschedule = function (id) {
        const t = plFindTodo(id); if (!t) return;
        t.scheduledDate = null; t.scheduledStartSlot = null;
        plRenderAll(); saveWs();
      };
      window.plStartPick = function (id) { plPickTodoId = plPickTodoId === id ? null : id; plRenderAll(); };
      window.plCancelPick = function () { plPickTodoId = null; plRenderAll(); };
      window.plAssign = function (id, s) {
        const t = plFindTodo(id); if (!t) return;
        if (!plCanPlace(ws.planner.selectedDate, s, t.slotsCount || 1, t.id)) {
          showToast(`Cannot schedule ${formatDuration(t.slotsCount || 1)} starting ${slotTime(s)} (runs past midnight).`);
          return;
        }
        t.scheduledDate = ws.planner.selectedDate;
        t.scheduledStartSlot = s;
        if (t.reminder) t.reminder.firedKey = null;
        plPickTodoId = null;
        plRenderAll(); saveWs();
        showToast(`Scheduled "${t.title}" for ${slotRange(s, t.slotsCount || 1)}`);
      };
      function plFormatTime12(hhmm) {
        if (!hhmm || !hhmm.includes(':')) return hhmm || '';
        let [h, m] = hhmm.split(':').map(Number);
        const ap = h >= 12 ? 'PM' : 'AM';
        h = h % 12 || 12;
        return `${h}:${String(m).padStart(2, '0')} ${ap}`;
      }
      function plRenderLogHistory(t) {
        const logs = Array.isArray(t.logs) ? t.logs : [];
        document.getElementById('pl-log-count-pill').textContent = `${logs.length} entr${logs.length === 1 ? 'y' : 'ies'}`;
        const box = document.getElementById('pl-log-history');
        if (!logs.length) {
          box.innerHTML = `<div class="empty-box" style="padding:14px;">No execution logs yet. Record what was done and set the next action above.</div>`;
          return;
        }
        box.innerHTML = logs.map(lg => `
          <div class="pl-log-item">
            <div class="pl-log-item-head">
              <div style="display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                <strong>${esc(shortDateLabel(lg.date))} · ${esc(plFormatTime12(lg.time))}</strong>
                ${lg.slotRange ? `<span class="pill">Slot ${esc(lg.slotRange)}</span>` : ''}
                ${lg.rescheduledTo ? `<span class="pill pill-green">Rescheduled → ${esc(lg.rescheduledTo)}</span>` : ''}
              </div>
              <button type="button" class="btn btn-xs btn-danger" onclick="plDeleteLog('${t.id}', '${lg.id}')">Del</button>
            </div>
            <div><strong>Outcome:</strong> ${esc(lg.doneNotes).replace(/\n/g, '<br/>')}</div>
            ${(lg.nextAction || lg.nextDate) ? `<div class="pl-log-next"><strong>Next Action:</strong> ${esc(lg.nextAction || 'Continue execution')}${lg.nextDate ? ` · <strong>${esc(friendlyDate(lg.nextDate))}</strong>${lg.nextSlot !== null && lg.nextSlot !== undefined ? ` at ${esc(formatSlot12(lg.nextSlot))}` : ''}` : ''}</div>` : ''}
          </div>
        `).join('');
      }
      window.plOpenLogModal = function (todoId) {
        const t = plFindTodo(todoId);
        if (!t) return;
        if (!Array.isArray(t.logs)) t.logs = [];
        const now = new Date();
        const hhmm = `${String(now.getHours()).padStart(2, '0')}:${String(now.getMinutes()).padStart(2, '0')}`;
        document.getElementById('pl-log-todo-id').value = t.id;
        document.getElementById('pl-log-modal-title').textContent = `Execution Log — ${t.title}`;
        document.getElementById('pl-log-meta').textContent =
          `Status: ${t.done ? 'Completed' : 'Open'} · ` +
          (t.scheduledDate ? `Currently scheduled: ${friendlyDate(t.scheduledDate)} (${slotRange(t.scheduledStartSlot, t.slotsCount || 1)})` : 'Currently unscheduled');
        document.getElementById('pl-log-date').value = todayStr();
        document.getElementById('pl-log-time').value = hhmm;
        document.getElementById('pl-log-done').value = '';
        document.getElementById('pl-log-next').value = '';
        document.getElementById('pl-log-next-date').value = '';
        document.getElementById('pl-log-reschedule').checked = false;
        document.getElementById('pl-log-mark-done').checked = false;

        const nextSlotSel = document.getElementById('pl-log-next-slot');
        const defaultSlot = t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined ? t.scheduledStartSlot : Math.min(46, Math.max(16, currentSlotIdx()));
        nextSlotSel.innerHTML = Array.from({ length: 48 }, (_, s) => `<option value="${s}"${s === defaultSlot ? ' selected' : ''}>${formatSlot12(s)} (${slotRange(s, 1)})</option>`).join('');

        const nextDurSel = document.getElementById('pl-log-next-dur');
        nextDurSel.innerHTML = buildDurationOptions(Math.min(10, t.slotsCount || 1));

        plRenderLogHistory(t);
        document.getElementById('pl-log-modal').showModal();
      };
      window.plSaveLog = function (e) {
        e.preventDefault();
        const id = document.getElementById('pl-log-todo-id').value;
        const t = plFindTodo(id);
        if (!t) return;
        if (!Array.isArray(t.logs)) t.logs = [];

        const execDate = document.getElementById('pl-log-date').value || todayStr();
        const execTime = document.getElementById('pl-log-time').value || '09:00';
        const doneNotes = document.getElementById('pl-log-done').value.trim();
        if (!doneNotes) return;
        const nextAction = document.getElementById('pl-log-next').value.trim();
        const nextDate = document.getElementById('pl-log-next-date').value;
        const nextSlot = Number(document.getElementById('pl-log-next-slot').value);
        const nextDur = Math.max(1, Number(document.getElementById('pl-log-next-dur').value) || t.slotsCount || 1);
        const wantReschedule = document.getElementById('pl-log-reschedule').checked && !!nextDate;
        const markDone = document.getElementById('pl-log-mark-done').checked;

        let rescheduledTo = '';
        if (wantReschedule && !markDone) {
          if (!plCanPlace(nextDate, nextSlot, nextDur, t.id)) {
            showToast(`Cannot reschedule ${formatDuration(nextDur)} starting ${formatSlot12(nextSlot)} (runs past midnight).`);
            return;
          }
          t.scheduledDate = nextDate;
          t.scheduledStartSlot = nextSlot;
          t.slotsCount = nextDur;
          if (t.reminder) t.reminder.firedKey = null;
          ws.planner.selectedDate = nextDate;
          rescheduledTo = `${shortDateLabel(nextDate)}, ${formatSlot12(nextSlot)}`;
        }
        if (markDone) {
          t.done = true;
          if (t.sourceNodeId && ws.map.nodes[t.sourceNodeId]) {
            ws.map.nodes[t.sourceNodeId].kind = 'todo';
            ws.map.nodes[t.sourceNodeId].done = true;
          }
        }

        const entry = {
          id: uid('lg'),
          date: execDate,
          time: execTime,
          slotRange: t.scheduledDate ? slotRange(t.scheduledStartSlot, t.slotsCount || 1) : '',
          doneNotes,
          nextAction,
          nextDate: nextDate || '',
          nextSlot: nextDate ? nextSlot : null,
          rescheduledTo,
          createdAt: Date.now()
        };
        t.logs.unshift(entry);
        t.logs.sort((a, b) => `${b.date} ${b.time}`.localeCompare(`${a.date} ${a.time}`) || (b.createdAt - a.createdAt));

        saveWs();
        plRenderAll();
        if (ws.activeView === 'mindmap') mmRenderAll();
        document.getElementById('pl-log-done').value = '';
        document.getElementById('pl-log-next').value = '';
        document.getElementById('pl-log-next-date').value = '';
        document.getElementById('pl-log-reschedule').checked = false;
        document.getElementById('pl-log-meta').textContent =
          `Status: ${t.done ? 'Completed' : 'Open'} · ` +
          (t.scheduledDate ? `Currently scheduled: ${friendlyDate(t.scheduledDate)} (${slotRange(t.scheduledStartSlot, t.slotsCount || 1)})` : 'Currently unscheduled');
        plRenderLogHistory(t);
        showToast(rescheduledTo ? `Logged & rescheduled to ${rescheduledTo}` : (markDone ? 'Logged & marked completed!' : 'Execution log saved!'));
      };
      window.plDeleteLog = function (todoId, logId) {
        const t = plFindTodo(todoId);
        if (!t || !Array.isArray(t.logs)) return;
        t.logs = t.logs.filter(lg => lg.id !== logId);
        saveWs();
        plRenderLogHistory(t);
        plRenderAll();
      };

      window.plToggleEditTodo = function (id) { plEditTodoId = plEditTodoId === id ? null : id; plRenderTodos(); };
      window.plSaveEditTodo = function (id) {
        const t = plFindTodo(id); if (!t) return;
        const newDur = readDurationSlots(`pl-ed-dur-${id}`, `pl-ed-custom-${id}`);
        if (t.scheduledDate && t.scheduledStartSlot !== null && !plCanPlace(t.scheduledDate, t.scheduledStartSlot, newDur, t.id)) {
          showToast(`Cannot resize to ${formatDuration(newDur)} here (runs past midnight).`);
          return;
        }
        t.title = document.getElementById(`pl-ed-title-${id}`).value.trim() || t.title;
        t.slotsCount = newDur;
        t.priority = document.getElementById(`pl-ed-prio-${id}`).value;
        const catEl = document.getElementById(`pl-ed-cat-${id}`);
        if (catEl) t.category = catEl.value;
        const repEl = document.getElementById(`pl-ed-repeat-${id}`);
        if (repEl) t.repeat = repEl.value;
        t.reminder.leadMinutes = Number(document.getElementById(`pl-ed-lead-${id}`).value);
        if (t.sourceNodeId && ws.map.nodes[t.sourceNodeId]) {
          ws.map.nodes[t.sourceNodeId].title = t.title;
        }
        plEditTodoId = null;
        plRenderAll(); saveWs();
      };
      window.plRenderTodos = function () {
        const q = (document.getElementById('pl-search').value || '').trim().toLowerCase();
        const pf = (document.getElementById('pl-flt-prio')?.value || '').toLowerCase();
        const cf = (document.getElementById('pl-flt-cat')?.value || '').toLowerCase();
        const f = ws.planner.filter;
        const catLabels = { 'deep-work': 'Deep Work', meeting: 'Meeting', admin: 'Admin', personal: 'Personal' };
        const items = ws.planner.todos.filter(t => {
          const over = isTaskOverdue(t);
          if (f === 'active' && t.done) return false;
          if (f === 'done' && !t.done) return false;
          if (f === 'overdue' && !over) return false;
          if (f === 'scheduled' && !t.scheduledDate) return false;
          if (f === 'unscheduled' && t.scheduledDate) return false;
          const tPrio = String(t.priority || 'normal').toLowerCase();
          const tCat = String(t.category || '').toLowerCase();
          if (pf && tPrio !== pf) return false;
          if (cf === 'overdue' && !over) return false;
          if (cf && cf !== 'overdue' && tCat !== cf) return false;
          if (q) {
            const hay = `${t.title || ''} ${tPrio} ${tCat} ${catLabels[tCat] || ''} ${over ? 'overdue' : ''}`.toLowerCase();
            if (!hay.includes(q)) return false;
          }
          return true;
        }).sort((a, b) => {
          const aSched = !!(a.scheduledDate && a.scheduledStartSlot !== null && a.scheduledStartSlot !== undefined);
          const bSched = !!(b.scheduledDate && b.scheduledStartSlot !== null && b.scheduledStartSlot !== undefined);
          if (aSched && !bSched) return -1;
          if (!aSched && bSched) return 1;
          if (aSched && bSched) {
            const dc = String(a.scheduledDate).localeCompare(String(b.scheduledDate));
            if (dc !== 0) return dc;
            const sc = (a.scheduledStartSlot ?? 0) - (b.scheduledStartSlot ?? 0);
            if (sc !== 0) return sc;
            return String(a.title || '').localeCompare(String(b.title || ''));
          }
          return (b.createdAt || 0) - (a.createdAt || 0);
        });
        const box = document.getElementById('pl-todo-list');
        if (!items.length) { box.innerHTML = `<div class="empty-box" style="padding:16px;">No tasks match filter.</div>`; return; }
        function formatTaskDayTime(t, sc) {
          if (!t.scheduledDate || t.scheduledStartSlot === null || t.scheduledStartSlot === undefined) {
            return `<span class="pill">Unscheduled</span>`;
          }
          const [yy, mm, dd] = String(t.scheduledDate).split('-').map(Number);
          const dObj = (yy && mm && dd) ? new Date(yy, mm - 1, dd) : null;
          const dayLbl = dObj
            ? new Intl.DateTimeFormat('en-US', { weekday: 'short', month: 'short', day: 'numeric' }).format(dObj)
            : String(t.scheduledDate);
          const isToday = t.scheduledDate === todayStr();
          return `<span class="pill pill-green">${isToday ? 'Today · ' : ''}${esc(dayLbl)} · ${esc(slotRange(t.scheduledStartSlot, sc))}</span>`;
        }
        const renderTodoCard = t => {
          const isEd = plEditTodoId === t.id;
          const sc = t.slotsCount || 1;
          const over = isTaskOverdue(t);
          return `
            <div class="pl-todo${t.done ? ' is-done' : (over ? ' is-overdue' : '')}${plPickTodoId === t.id ? ' is-picking' : ''}" draggable="true" ondragstart="plDragTodo('${t.id}')">
              <div class="pl-todo-head">
                <input type="checkbox" ${t.done ? 'checked' : ''} onchange="plToggleDone('${t.id}')" />
                <div class="pl-todo-title" title="${esc(t.title)}">${esc(t.title)}</div>
                ${t.done ? `<span class="pl-done-badge">✓ Done</span>` : (over ? `<span class="pl-overdue-badge">Overdue</span>` : '')}
                <span class="pill pill-blue">${formatDuration(sc)}</span>
              </div>
              <div class="pl-todo-when">
                ${formatTaskDayTime(t, sc)}
                ${t.priority === 'high' ? `<span class="pill pill-red">High</span>` : (t.priority === 'low' ? `<span class="pill">Low</span>` : '')}
                ${t.category ? `<span class="pill">${esc(catLabels[t.category] || t.category)}</span>` : ''}
                ${t.sourceNodeId ? `<span class="pill pill-purple">MindMap</span>` : ''}
                ${(t.repeat && t.repeat !== 'none') ? `<span class="pill pill-teal">↻ ${esc(t.repeat)}</span>` : ''}
                ${(t.logs && t.logs.length) ? `<span class="pill pill-amber">${t.logs.length} log${t.logs.length > 1 ? 's' : ''}</span>` : ''}
              </div>
              ${(t.logs && t.logs.length) ? `<div class="pl-todo-latest" title="${esc(t.logs[0].doneNotes)}${t.logs[0].nextAction ? ' | Next: ' + esc(t.logs[0].nextAction) : ''}"><strong>Last:</strong> ${esc(t.logs[0].doneNotes).slice(0, 75)}${t.logs[0].doneNotes.length > 75 ? '…' : ''}${t.logs[0].nextAction ? ` · <strong>Next:</strong> ${esc(t.logs[0].nextAction)}` : ''}</div>` : ''}
              <div class="pl-todo-actions">
                <button type="button" class="btn btn-xs btn-primary" onclick="plStartPick('${t.id}')">${plPickTodoId === t.id ? 'Picking…' : (t.scheduledDate ? 'Move' : 'Schedule')}</button>
                <button type="button" class="btn btn-xs" onclick="focusOpen('${t.id}')" title="Start Pomodoro Focus timer for this task">⏱ Focus</button>
                <button type="button" class="btn btn-xs" onclick="plOpenLogModal('${t.id}')">Log${(t.logs && t.logs.length) ? ` (${t.logs.length})` : ''}</button>
                ${t.scheduledDate ? `<button type="button" class="btn btn-xs" onclick="plExportTaskIcs('${t.id}')" title="Download .ics for Google Calendar">.ics</button>` : ''}
                ${t.scheduledDate ? `<button type="button" class="btn btn-xs" onclick="plUnschedule('${t.id}')" title="Remove from slot">Unsched</button>` : ''}
                <button type="button" class="btn btn-xs" onclick="plToggleEditTodo('${t.id}')">${isEd ? 'Close' : 'Edit'}</button>
                <button type="button" class="btn btn-xs btn-danger" onclick="plDeleteTodo('${t.id}')">Del</button>
              </div>
              ${isEd ? `
                <div class="slot-inline-edit">
                  <input id="pl-ed-title-${t.id}" class="input" value="${esc(t.title)}" />
                  <div class="field">
                    <label class="field-label">Duration (30m step, unrestricted)</label>
                    <div class="dur-stepper">
                      <button type="button" class="btn btn-xs" onclick="plStepDuration('pl-ed-dur-${t.id}', -1, 'pl-ed-custom-${t.id}')">−30m</button>
                      <select id="pl-ed-dur-${t.id}" class="select" onchange="plOnDurSelectChange('pl-ed-dur-${t.id}', 'pl-ed-custom-${t.id}')">${buildDurationOptions(sc)}</select>
                      <button type="button" class="btn btn-xs" onclick="plStepDuration('pl-ed-dur-${t.id}', 1, 'pl-ed-custom-${t.id}')">+30m</button>
                    </div>
                    <div id="pl-ed-custom-${t.id}-wrap" class="dur-custom-wrap" ${sc > 10 ? '' : 'hidden'}>
                      <input id="pl-ed-custom-${t.id}" type="number" class="input" min="30" step="30" value="${Math.max(330, sc * 30)}" />
                      <span style="font-size:0.74rem; color:var(--muted);">min</span>
                    </div>
                  </div>
                  <div class="row-2">
                    <select id="pl-ed-prio-${t.id}" class="select">
                      <option value="high"${t.priority === 'high' ? ' selected' : ''}>High</option>
                      <option value="normal"${t.priority === 'normal' ? ' selected' : ''}>Normal</option>
                      <option value="low"${t.priority === 'low' ? ' selected' : ''}>Low</option>
                    </select>
                    <select id="pl-ed-cat-${t.id}" class="select">
                      <option value="deep-work"${t.category === 'deep-work' ? ' selected' : ''}>Deep Work</option>
                      <option value="meeting"${t.category === 'meeting' ? ' selected' : ''}>Meeting</option>
                      <option value="admin"${t.category === 'admin' ? ' selected' : ''}>Admin</option>
                      <option value="personal"${t.category === 'personal' ? ' selected' : ''}>Personal</option>
                    </select>
                  </div>
                  <div class="row-2">
                    <select id="pl-ed-lead-${t.id}" class="select">
                      ${[0,5,10,15,30].map(m => `<option value="${m}"${(t.reminder?.leadMinutes || 0) === m ? ' selected' : ''}>${m ? m + 'm before' : 'At start'}</option>`).join('')}
                    </select>
                    <select id="pl-ed-repeat-${t.id}" class="select" aria-label="Recurrence rule">
                      <option value="none"${(!t.repeat || t.repeat === 'none') ? ' selected' : ''}>No repeat</option>
                      <option value="daily"${t.repeat === 'daily' ? ' selected' : ''}>↻ Daily</option>
                      <option value="weekdays"${t.repeat === 'weekdays' ? ' selected' : ''}>↻ Weekdays</option>
                      <option value="weekly"${t.repeat === 'weekly' ? ' selected' : ''}>↻ Weekly</option>
                    </select>
                  </div>
                  <button type="button" class="btn btn-primary btn-xs" onclick="plSaveEditTodo('${t.id}')">Save</button>
                </div>
              ` : ''}
            </div>
          `;
        };
        const overdueItems = items.filter(t => isTaskOverdue(t));
        const activeItems = items.filter(t => !t.done && !isTaskOverdue(t));
        const doneItems = items.filter(t => t.done);
        let html = '';
        if (overdueItems.length) {
          if (f === 'overdue' || cf === 'overdue') {
            html += overdueItems.map(renderTodoCard).join('');
          } else {
            html += `<div class="pl-overdue-group">
              <div class="pl-overdue-group-head">
                <span>Overdue (${overdueItems.length})</span>
                <button type="button" class="btn btn-xs" style="background:var(--surface);" onclick="plRolloverOverdue()">↪ Roll Over to Today</button>
              </div>
              <div class="pl-overdue-group-body">${overdueItems.map(renderTodoCard).join('')}</div>
            </div>`;
          }
        }
        html += activeItems.map(renderTodoCard).join('');
        if (doneItems.length) {
          if (f === 'done' || !activeItems.length) {
            html += doneItems.map(renderTodoCard).join('');
          } else {
            html += `<details class="pl-done-group" ${window.plDoneGroupOpen ? 'open' : ''} ontoggle="window.plDoneGroupOpen = this.open">
              <summary>✓ Completed (${doneItems.length})</summary>
              <div class="pl-done-group-body">${doneItems.map(renderTodoCard).join('')}</div>
            </details>`;
          }
        }
        box.innerHTML = html;
      };
      window.plDragTodo = function (id) { plDragTodoId = id; };
      window.plOpenSlotEdit = function (s) { const k = `${ws.planner.selectedDate}|${s}`; plEditSlotKey = plEditSlotKey === k ? null : k; plRenderSlots(); };
      window.plSaveSlotBlock = function (s) {
        const title = document.getElementById(`sb-title-${s}`).value.trim() || 'Blocked Time';
        const cat = document.getElementById(`sb-cat-${s}`).value;
        const span = readDurationSlots(`sb-dur-${s}`, `sb-custom-${s}`);
        if (!plCanPlace(ws.planner.selectedDate, s, span)) { showToast(`Cannot block ${formatDuration(span)} at ${slotTime(s)}.`); return; }
        for (let i = s; i < s + span; i++) {
          ws.planner.blocks[`${ws.planner.selectedDate}|${i}`] = { date: ws.planner.selectedDate, slotIndex: i, title, category: cat };
        }
        plEditSlotKey = null;
        plRenderAll(); saveWs();
      };
      window.plClearBlock = function (s) { delete ws.planner.blocks[`${ws.planner.selectedDate}|${s}`]; plRenderAll(); saveWs(); };
      function plRenderSlots() {
        const d = ws.planner.selectedDate;
        document.getElementById('pl-date').value = d;
        document.getElementById('pl-range').value = ws.planner.calendarRange;
        document.getElementById('pl-day-heading').textContent = friendlyDate(d);
        const pb = document.getElementById('pl-pick-banner');
        if (plPickTodoId) {
          const pt = plFindTodo(plPickTodoId);
          pb.hidden = false;
          document.getElementById('pl-pick-text').textContent = `Pick a 30m slot for "${pt?.title || ''}" (${formatDuration(pt?.slotsCount || 1)})`;
        } else pb.hidden = true;

        const start = ws.planner.calendarRange === 'full' ? 0 : 12;
        const end = ws.planner.calendarRange === 'full' ? 48 : 44;
        const nowSlot = d === todayStr() ? currentSlotIdx() : -1;
        let html = '';
        for (let s = start; s < end; s++) {
          const key = `${d}|${s}`;
          const blk = ws.planner.blocks[key];
          const todos = plTodosAt(d, s);
          const allDone = todos.length > 0 && todos.every(t => t.done);
          const isEd = plEditSlotKey === key;
          let cls = `slot-row${s % 2 === 0 ? ' hour-start' : ''}${s === nowSlot ? ' is-now' : ''}`;
          if (todos.length) cls += ` is-todo${allDone ? ' is-done' : ''}`;
          else if (blk) cls += ` is-cat-${blk.category || 'deep-work'}`;
          else cls += ' is-open';

          html += `<div class="${cls}" ondragover="event.preventDefault(); this.classList.add('is-drop')" ondragleave="this.classList.remove('is-drop')" ondrop="event.preventDefault(); this.classList.remove('is-drop'); if(plDragTodoId){plAssign(plDragTodoId, ${s}); plDragTodoId=null;}">`;
          html += `<div class="slot-time"><span>${slotRange(s, 1)}</span>${todos.length > 1 ? `<small style="color:var(--accent);">${todos.length} tasks</small>` : (s === nowSlot ? '<small style="color:var(--red);">NOW</small>' : '')}</div>`;
          html += `<div class="slot-body">`;
          if (blk) {
            html += `<div class="slot-line"><div class="slot-title-wrap">${esc(blk.title)} <span class="pill">${esc(blk.category)}</span></div><button type="button" class="btn btn-xs btn-danger" onclick="plClearBlock(${s})">Unblock</button></div>`;
          }
          for (const todo of todos) {
            const isHead = todo.scheduledStartSlot === s;
            html += `<div class="slot-line"><div class="slot-title-wrap" style="${todo.done ? 'opacity:0.92;' : ''}">`;
            if (isHead) {
              html += `<input type="checkbox" ${todo.done ? 'checked' : ''} onchange="plToggleDone('${todo.id}')" /> <span>${esc(todo.title)}</span> <span class="pill pill-blue">${formatDuration(todo.slotsCount || 1)}</span>`;
            } else {
              html += `<span style="color:var(--muted); font-size:0.78rem;">↳ ${esc(todo.title)}</span>`;
            }
            html += `</div>${isHead ? `<div style="display:flex; gap:4px; align-items:center;"><button type="button" class="btn btn-xs" onclick="plOpenLogModal('${todo.id}')">Log${(todo.logs && todo.logs.length) ? ` (${todo.logs.length})` : ''}</button><button type="button" class="btn btn-xs" onclick="plUnschedule('${todo.id}')">Clear</button></div>` : ''}</div>`;
          }
          const fits = plPickTodoId ? plCanPlace(d, s, plFindTodo(plPickTodoId)?.slotsCount || 1, plPickTodoId) : false;
          const alreadyHere = plPickTodoId ? todos.some(t => t.id === plPickTodoId) : false;
          if (plPickTodoId && !alreadyHere) {
            html += `<div class="slot-line"><span style="font-size:0.76rem; color:var(--muted);">${fits ? (todos.length || blk ? 'Can stack / share this slot' : 'Open — fits here') : 'Runs past midnight'}</span>`;
            if (fits) html += `<button type="button" class="btn btn-xs btn-primary" onclick="plAssign('${plPickTodoId}', ${s})">${todos.length || blk ? 'Also Place Here' : 'Place Here'}</button>`;
            html += `</div>`;
          } else if (!todos.length && !blk && !plPickTodoId) {
            html += `<div class="slot-line"><span style="font-size:0.76rem; color:var(--muted);">Open 30m slot</span><button type="button" class="btn btn-xs" onclick="plOpenSlotEdit(${s})">+ Block</button></div>`;
          } else if (!blk && !plPickTodoId) {
            html += `<div class="slot-line" style="justify-content:flex-end;"><button type="button" class="btn btn-xs" onclick="plOpenSlotEdit(${s})">+ Block</button></div>`;
          }
          if (isEd) {
            html += `
              <div class="slot-inline-edit">
                <div class="row-2">
                  <input id="sb-title-${s}" class="input" placeholder="Block label (e.g., Deep Work)" value="${esc(blk?.title || '')}" />
                  <select id="sb-cat-${s}" class="select">
                    <option value="deep-work">Deep Work</option><option value="meeting">Meeting</option>
                    <option value="admin">Admin</option><option value="personal">Personal</option><option value="buffer">Buffer</option>
                  </select>
                </div>
                <div class="dur-stepper">
                  <button type="button" class="btn btn-xs" onclick="plStepDuration('sb-dur-${s}', -1, 'sb-custom-${s}')">−30m</button>
                  <select id="sb-dur-${s}" class="select" onchange="plOnDurSelectChange('sb-dur-${s}', 'sb-custom-${s}')">${buildDurationOptions(1)}</select>
                  <button type="button" class="btn btn-xs" onclick="plStepDuration('sb-dur-${s}', 1, 'sb-custom-${s}')">+30m</button>
                </div>
                <div id="sb-custom-${s}-wrap" class="dur-custom-wrap" hidden>
                  <input id="sb-custom-${s}" type="number" class="input" min="30" step="30" value="330" />
                  <span style="font-size:0.74rem; color:var(--muted);">minutes</span>
                </div>
                <div style="display:flex; gap:6px;">
                  <button type="button" class="btn btn-primary btn-xs" onclick="plSaveSlotBlock(${s})">Save Block</button>
                  <button type="button" class="btn btn-xs" onclick="plOpenSlotEdit(${s})">Cancel</button>
                </div>
              </div>
            `;
          }
          html += `</div></div>`;
        }
        document.getElementById('pl-slots').innerHTML = html;
      }
      function plRenderRemQueue() {
        const list = ws.planner.todos
          .filter(t => !t.done && t.scheduledDate === ws.planner.selectedDate)
          .sort((a, b) => (a.scheduledStartSlot ?? 0) - (b.scheduledStartSlot ?? 0) || String(a.title || '').localeCompare(String(b.title || '')));
        document.getElementById('pl-rem-queue').innerHTML = list.length ? list.map(t => `
          <div class="pl-todo" style="padding:8px;">
            <div style="display:flex; justify-content:space-between; gap:6px;">
              <strong>${esc(t.title)}</strong>
              <span class="pill pill-green">${slotTime(t.scheduledStartSlot)} (−${t.reminder?.leadMinutes || 0}m)</span>
            </div>
          </div>
        `).join('') : `<div style="font-size:0.8rem; color:var(--muted);">No scheduled reminders for ${ws.planner.selectedDate}.</div>`;
      }
      function plRenderAll() {
        const durSel = document.getElementById('pl-new-dur');
        if (durSel && !durSel.options.length) durSel.innerHTML = buildDurationOptions(1);
        const slotSel = document.getElementById('pl-new-slot');
        const prevSlot = slotSel.value;
        slotSel.innerHTML = `<option value="">Unscheduled (backlog)</option>` + Array.from({ length: 48 }, (_, s) => {
          const occ = ws.planner.blocks[`${ws.planner.selectedDate}|${s}`] || plTodoAt(ws.planner.selectedDate, s);
          return `<option value="${s}"${occ ? ' disabled' : ''}>${slotRange(s, 1)}${occ ? ' (busy)' : ''}</option>`;
        }).join('');
        slotSel.value = prevSlot;

        const total = ws.planner.todos.length, done = ws.planner.todos.filter(t => t.done).length;
        document.getElementById('pl-kpi-tasks').textContent = `${done} / ${total}`;
        let busy = 0;
        for (let s = 0; s < 48; s++) if (ws.planner.blocks[`${ws.planner.selectedDate}|${s}`] || plTodoAt(ws.planner.selectedDate, s)) busy++;
        document.getElementById('pl-kpi-blocked').textContent = `${(busy * 0.5).toFixed(1)} hrs`;
        document.getElementById('pl-kpi-blocked-sub').textContent = `${busy} of 48 slots reserved`;
        document.getElementById('pl-kpi-rems').textContent = `${ws.planner.todos.filter(t => !t.done && t.scheduledDate === ws.planner.selectedDate && t.reminder?.enabled).length} armed`;
        plRenderDaySchedule();
        plRenderAnalytics();

        plRenderAlerts();
        plRenderTodos();
        plRenderSlots();
        if (ws.planner.leftTab === 'rems') plRenderRemQueue();
        updateNavCounts();
      }

      // -------------------------------------------------------------------
      // Task Manager Feature 1: Focus Mode Timer (Pomodoro & Deep Work)
      // -------------------------------------------------------------------
      let focusState = {
        focusMins: 25,
        breakMins: 5,
        phase: 'focus',
        remainingSec: 25 * 60,
        totalSec: 25 * 60,
        running: false,
        taskId: '',
        timerId: null,
        startedAt: null,
      };
      function focusEnsureSessions() {
        if (!Array.isArray(ws.planner.focusSessions)) ws.planner.focusSessions = [];
        return ws.planner.focusSessions;
      }
      function focusTodayMinutes() {
        const today = todayStr();
        return focusEnsureSessions()
          .filter(s => s.date === today)
          .reduce((acc, s) => acc + Number(s.minutes || 0), 0);
      }
      function focusTodayCount() {
        const today = todayStr();
        return focusEnsureSessions().filter(s => s.date === today).length;
      }
      function focusFmt(sec) {
        const s = Math.max(0, Math.round(sec));
        return `${String(Math.floor(s / 60)).padStart(2, '0')}:${String(s % 60).padStart(2, '0')}`;
      }
      function focusUpdateUI() {
        const disp = focusFmt(focusState.remainingSec);
        const elTime = document.getElementById('focus-time-display');
        const elPhase = document.getElementById('focus-phase-label');
        const elRing = document.getElementById('focus-ring-prog');
        const elBtn = document.getElementById('focus-toggle-btn');
        const elMini = document.getElementById('focus-minibar');
        const elMiniTime = document.getElementById('focus-mini-time');
        const elMiniTitle = document.getElementById('focus-mini-title');
        const elMiniToggle = document.getElementById('focus-mini-toggle');
        const elTodayPill = document.getElementById('focus-today-pill');
        const elCount = document.getElementById('focus-session-count');
        const t = focusState.taskId ? plFindTodo(focusState.taskId) : null;

        if (elTime) elTime.textContent = disp;
        if (elPhase) elPhase.textContent = focusState.phase === 'focus' ? 'Focus Phase' : 'Break Phase';
        if (elRing) {
          const circ = 578.05;
          const pct = focusState.totalSec > 0 ? focusState.remainingSec / focusState.totalSec : 1;
          elRing.setAttribute('stroke-dashoffset', String(circ * (1 - pct)));
          elRing.setAttribute('stroke', focusState.phase === 'focus' ? 'var(--accent)' : 'var(--green)');
        }
        if (elBtn) elBtn.textContent = focusState.running ? '⏸ Pause' : '▶ Start';
        if (elTodayPill) elTodayPill.textContent = `${focusTodayMinutes()}m today`;
        if (elCount) elCount.textContent = `${focusTodayCount()} session(s) logged today`;
        if (elMini) {
          const modalOpen = !!document.getElementById('focus-modal')?.open;
          elMini.hidden = modalOpen || (!focusState.running && focusState.remainingSec === focusState.totalSec);
        }
        if (elMiniTime) elMiniTime.textContent = disp;
        if (elMiniTitle) elMiniTitle.textContent = t ? t.title : (focusState.phase === 'focus' ? 'Focus' : 'Break');
        if (elMiniToggle) elMiniToggle.textContent = focusState.running ? 'Pause' : 'Resume';
      }
      function focusLogSession(minutes, markDone = false) {
        const mins = Math.max(1, Math.round(minutes));
        const today = todayStr();
        const t = focusState.taskId ? plFindTodo(focusState.taskId) : null;
        focusEnsureSessions().unshift({
          id: uid('fs'),
          date: today,
          minutes: mins,
          taskId: t ? t.id : '',
          taskTitle: t ? t.title : 'Free focus',
          createdAt: Date.now(),
        });
        if (t) {
          if (!Array.isArray(t.logs)) t.logs = [];
          const now = new Date();
          const hhmm = `${String(now.getHours()).padStart(2, '0')}:${String(now.getMinutes()).padStart(2, '0')}`;
          t.logs.unshift({
            id: uid('lg'),
            date: today,
            time: hhmm,
            slotRange: t.scheduledDate ? slotRange(t.scheduledStartSlot, t.slotsCount || 1) : '',
            doneNotes: `⏱ Completed ${mins}m focus session`,
            nextAction: '',
            nextDate: '',
            nextSlot: null,
            rescheduledTo: '',
            createdAt: Date.now(),
          });
          if (markDone && !t.done) {
            plToggleDone(t.id);
          }
        }
        saveWs();
        plRenderAnalytics();
        plRenderTodos();
        focusUpdateUI();
      }
      window.focusOpen = function (taskId) {
        const sel = document.getElementById('focus-task-select');
        if (sel) {
          const openTodos = ws.planner.todos.filter(x => !x.done);
          sel.innerHTML = `<option value="">Free focus session</option>` +
            openTodos.map(x => `<option value="${esc(x.id)}">${esc(x.title)} (${formatDuration(x.slotsCount || 1)})</option>`).join('');
          if (taskId) focusState.taskId = taskId;
          sel.value = openTodos.some(x => x.id === focusState.taskId) ? focusState.taskId : '';
          focusState.taskId = sel.value;
        }
        document.getElementById('focus-modal')?.showModal();
        focusUpdateUI();
      };
      document.getElementById('focus-modal')?.addEventListener('close', focusUpdateUI);
      window.focusSelectTask = function (id) { focusState.taskId = id || ''; focusUpdateUI(); };
      window.focusSetPreset = function (fMins, bMins, activeId) {
        if (focusState.running) { clearInterval(focusState.timerId); focusState.running = false; }
        focusState.focusMins = fMins;
        focusState.breakMins = bMins;
        focusState.phase = 'focus';
        focusState.totalSec = fMins * 60;
        focusState.remainingSec = fMins * 60;
        ['focus-pre-25', 'focus-pre-50', 'focus-pre-15'].forEach(id => {
          document.getElementById(id)?.classList.toggle('is-active', id === activeId);
        });
        focusUpdateUI();
      };
      window.focusToggle = function () {
        if (focusState.running) {
          clearInterval(focusState.timerId);
          focusState.running = false;
          focusUpdateUI();
          return;
        }
        focusState.running = true;
        focusState.timerId = setInterval(() => {
          focusState.remainingSec = Math.max(0, focusState.remainingSec - 1);
          if (focusState.remainingSec <= 0) {
            clearInterval(focusState.timerId);
            focusState.running = false;
            plPlayChime();
            if (focusState.phase === 'focus') {
              focusLogSession(focusState.focusMins, false);
              showToast(`Focus session complete! Logged ${focusState.focusMins}m. Time for a ${focusState.breakMins}m break.`);
              focusState.phase = 'break';
              focusState.totalSec = focusState.breakMins * 60;
              focusState.remainingSec = focusState.breakMins * 60;
            } else {
              showToast('Break complete! Ready for the next focus block.');
              focusState.phase = 'focus';
              focusState.totalSec = focusState.focusMins * 60;
              focusState.remainingSec = focusState.focusMins * 60;
            }
          }
          focusUpdateUI();
        }, 1000);
        focusUpdateUI();
      };
      window.focusSwitchPhase = function () {
        if (focusState.running) { clearInterval(focusState.timerId); focusState.running = false; }
        focusState.phase = focusState.phase === 'focus' ? 'break' : 'focus';
        const mins = focusState.phase === 'focus' ? focusState.focusMins : focusState.breakMins;
        focusState.totalSec = mins * 60;
        focusState.remainingSec = mins * 60;
        focusUpdateUI();
      };
      window.focusReset = function () {
        if (focusState.running) { clearInterval(focusState.timerId); focusState.running = false; }
        const mins = focusState.phase === 'focus' ? focusState.focusMins : focusState.breakMins;
        focusState.totalSec = mins * 60;
        focusState.remainingSec = mins * 60;
        focusUpdateUI();
      };
      window.focusCompleteAndLog = function () {
        if (focusState.running) { clearInterval(focusState.timerId); focusState.running = false; }
        const elapsed = Math.max(1, Math.round((focusState.totalSec - focusState.remainingSec) / 60));
        const minsToLog = elapsed >= 2 ? elapsed : focusState.focusMins;
        focusLogSession(minsToLog, !!focusState.taskId);
        focusState.phase = 'focus';
        focusState.totalSec = focusState.focusMins * 60;
        focusState.remainingSec = focusState.focusMins * 60;
        focusUpdateUI();
        showToast(`Logged ${minsToLog}m focus session${focusState.taskId ? ' & marked task done!' : '!'}`);
      };

      // -------------------------------------------------------------------
      // Task Manager Feature 2: Smart Auto-Scheduler & Rollover Overdue
      // -------------------------------------------------------------------
      function plFindNextOpenSlot(dateStr, spanSlots, startFromSlot) {
        const start = Math.max(0, Math.min(47, startFromSlot));
        for (let s = start; s <= 48 - spanSlots; s++) {
          let free = true;
          for (let i = s; i < s + spanSlots; i++) {
            if (ws.planner.blocks[`${dateStr}|${i}`] || plTodoAt(dateStr, i)) {
              free = false;
              break;
            }
          }
          if (free) return s;
        }
        return null;
      }
      window.plAutoScheduleBacklog = function () {
        const dateStr = ws.planner.selectedDate || todayStr();
        const prioRank = { high: 0, normal: 1, low: 2 };
        const backlog = ws.planner.todos
          .filter(t => !t.done && !t.scheduledDate)
          .sort((a, b) => (prioRank[a.priority] ?? 1) - (prioRank[b.priority] ?? 1) || (a.createdAt || 0) - (b.createdAt || 0));
        if (!backlog.length) {
          showToast('No unscheduled backlog tasks to auto-plan.');
          return;
        }
        const minSlot = dateStr === todayStr() ? Math.max(16, currentSlotIdx() + 1) : 18;
        let placed = 0;
        let cursor = minSlot;
        for (const t of backlog) {
          const span = Math.max(1, Number(t.slotsCount || 1));
          const slot = plFindNextOpenSlot(dateStr, span, cursor);
          if (slot === null) break;
          t.scheduledDate = dateStr;
          t.scheduledStartSlot = slot;
          if (t.reminder) t.reminder.firedKey = null;
          cursor = slot + span;
          placed++;
        }
        if (placed > 0) {
          plRenderAll();
          saveWs();
          showToast(`Auto-planned ${placed} task(s) into open slots on ${shortDateLabel(dateStr)}!`);
        } else {
          showToast(`No open slots remaining on ${shortDateLabel(dateStr)}.`);
        }
      };
      window.plRolloverOverdue = function () {
        const today = todayStr();
        const overdue = ws.planner.todos.filter(t => isTaskOverdue(t));
        if (!overdue.length) {
          showToast('No overdue tasks to roll over.');
          return;
        }
        let cursor = Math.min(46, Math.max(16, currentSlotIdx() + 1));
        let moved = 0;
        for (const t of overdue) {
          const span = Math.max(1, Number(t.slotsCount || 1));
          let slot = plFindNextOpenSlot(today, span, cursor);
          if (slot === null) slot = plFindNextOpenSlot(today, span, 12);
          if (slot === null) {
            t.scheduledDate = null;
            t.scheduledStartSlot = null;
          } else {
            t.scheduledDate = today;
            t.scheduledStartSlot = slot;
            if (t.reminder) t.reminder.firedKey = null;
            cursor = slot + span;
          }
          moved++;
        }
        ws.planner.selectedDate = today;
        plRenderAll();
        saveWs();
        showToast(`Rolled over ${moved} overdue task(s) to today!`);
      };

      // -------------------------------------------------------------------
      // Task Manager Feature 1b: Focus & Velocity Analytics (Pure SVG)
      // -------------------------------------------------------------------
      function plComputeStreakDays() {
        const activeDates = new Set();
        for (const t of (ws.planner.todos || [])) {
          if (t.done && t.completedAt) activeDates.add(t.completedAt);
          if (t.done && t.scheduledDate) activeDates.add(t.scheduledDate);
        }
        for (const s of focusEnsureSessions()) {
          if (s.date) activeDates.add(s.date);
        }
        let streak = 0;
        const d = new Date();
        for (let i = 0; i < 365; i++) {
          const ds = `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
          if (activeDates.has(ds)) { streak++; d.setDate(d.getDate() - 1); }
          else if (i === 0) { d.setDate(d.getDate() - 1); }
          else break;
        }
        return streak;
      }
      function plRenderAnalytics() {
        const todos = ws.planner.todos || [];
        const total = todos.length;
        const done = todos.filter(t => t.done).length;
        const rate = total ? Math.round((done / total) * 100) : 0;
        const focusToday = focusTodayMinutes();
        const streak = plComputeStreakDays();
        const totalHrs = todos.reduce((acc, t) => acc + (Number(t.slotsCount || 1) * 0.5), 0);

        const setTxt = (id, v) => { const el = document.getElementById(id); if (el) el.textContent = v; };
        setTxt('pl-an-rate-pill', `${rate}% done`);
        setTxt('pl-an-focus-pill', `${focusToday}m focused today`);
        setTxt('pl-an-streak-pill', `${streak}d streak`);
        setTxt('pl-an-rate', `${rate}%`);
        setTxt('pl-an-focus-today', `${focusToday}m`);
        setTxt('pl-an-streak', `${streak} day${streak === 1 ? '' : 's'}`);
        setTxt('pl-an-hrs-week', `${totalHrs.toFixed(1)}h`);

        const chart = document.getElementById('pl-an-chart');
        if (!chart) return;
        const cats = [
          { key: 'deep-work', label: 'Deep Work', color: '#2563eb' },
          { key: 'meeting', label: 'Meeting', color: '#d97706' },
          { key: 'admin', label: 'Admin', color: '#64748b' },
          { key: 'personal', label: 'Personal', color: '#16a34a' },
        ];
        const hrs = cats.map(c => ({
          ...c,
          h: todos.filter(t => (t.category || 'deep-work') === c.key).reduce((a, t) => a + Number(t.slotsCount || 1) * 0.5, 0),
        }));
        const maxH = Math.max(1, ...hrs.map(x => x.h));
        chart.innerHTML = hrs.map((c, idx) => {
          const y = 8 + idx * 22;
          const bw = Math.max(2, Math.round((c.h / maxH) * 185));
          return `
            <text x="0" y="${y + 12}" fill="var(--muted)" font-size="11" font-weight="600">${c.label}</text>
            <rect x="74" y="${y}" width="185" height="14" rx="4" fill="var(--border-subtle)"></rect>
            <rect x="74" y="${y}" width="${bw}" height="14" rx="4" fill="${c.color}"></rect>
            <text x="268" y="${y + 12}" fill="var(--text)" font-size="11" font-family="var(--font-mono)" font-weight="700">${c.h.toFixed(1)}h</text>
          `;
        }).join('');
        plRenderSummary();
      }

      // -------------------------------------------------------------------
      // Task Summary Report (Selected Date / Weekly / Monthly / Range)
      // -------------------------------------------------------------------
      let plSumState = {
        mode: 'date',
        refDate: '',
        filter: 'all',
        lastReport: null,
      };
      function plSumParseDate(ds) {
        const parts = String(ds || '').split('-').map(Number);
        if (parts.length !== 3 || !parts[0] || !parts[1] || !parts[2]) {
          const now = new Date();
          return new Date(now.getFullYear(), now.getMonth(), now.getDate());
        }
        return new Date(parts[0], parts[1] - 1, parts[2]);
      }
      function plSumFmtDate(dt) {
        return `${dt.getFullYear()}-${String(dt.getMonth() + 1).padStart(2, '0')}-${String(dt.getDate()).padStart(2, '0')}`;
      }
      function plSumAddDays(ds, delta) {
        const dt = plSumParseDate(ds);
        dt.setDate(dt.getDate() + delta);
        return plSumFmtDate(dt);
      }
      function plSumBounds() {
        const dateInp = document.getElementById('pl-sum-date');
        if (!plSumState.refDate) {
          plSumState.refDate = (dateInp && dateInp.value) || ws.planner.selectedDate || todayStr();
        }
        if (dateInp && !dateInp.value) dateInp.value = plSumState.refDate;
        const ref = plSumState.refDate;
        if (plSumState.mode === 'week') {
          const dt = plSumParseDate(ref);
          const dow = (dt.getDay() + 6) % 7; // Mon=0..Sun=6
          const mon = new Date(dt); mon.setDate(dt.getDate() - dow);
          const sun = new Date(mon); sun.setDate(mon.getDate() + 6);
          const s = plSumFmtDate(mon), e = plSumFmtDate(sun);
          return {
            start: s, end: e,
            label: `${shortDateLabel(s)} – ${shortDateLabel(e)}`,
            pill: `Week · ${shortDateLabel(s)}`,
            fileTag: `weekly-${s}_to_${e}`,
          };
        }
        if (plSumState.mode === 'month') {
          const dt = plSumParseDate(ref);
          const first = new Date(dt.getFullYear(), dt.getMonth(), 1);
          const last = new Date(dt.getFullYear(), dt.getMonth() + 1, 0);
          const s = plSumFmtDate(first), e = plSumFmtDate(last);
          const mLabel = first.toLocaleDateString('en-US', { month: 'long', year: 'numeric' });
          const mShort = first.toLocaleDateString('en-US', { month: 'short', year: 'numeric' });
          return {
            start: s, end: e,
            label: mLabel,
            pill: mShort,
            fileTag: `monthly-${dt.getFullYear()}-${String(dt.getMonth() + 1).padStart(2, '0')}`,
          };
        }
        if (plSumState.mode === 'range') {
          const fromEl = document.getElementById('pl-sum-from');
          const toEl = document.getElementById('pl-sum-to');
          if (fromEl && !fromEl.value) fromEl.value = plSumAddDays(ref, -6);
          if (toEl && !toEl.value) toEl.value = ref;
          let s = (fromEl && fromEl.value) || plSumAddDays(ref, -6);
          let e = (toEl && toEl.value) || ref;
          if (s > e) { const tmp = s; s = e; e = tmp; }
          return {
            start: s, end: e,
            label: `${shortDateLabel(s)} – ${shortDateLabel(e)}`,
            pill: `${shortDateLabel(s)}–${shortDateLabel(e)}`,
            fileTag: `range-${s}_to_${e}`,
          };
        }
        const isToday = ref === todayStr();
        return {
          start: ref, end: ref,
          label: `${friendlyDate(ref)}${isToday ? ' (Today)' : ''}`,
          pill: isToday ? 'Today' : shortDateLabel(ref),
          fileTag: `date-${ref}`,
        };
      }
      function plSumTaskDate(t) {
        return t.scheduledDate || t.completedAt || t.dueDate || '';
      }
      function plSumTaskStatus(t) {
        if (t.done) return 'done';
        if (isTaskOverdue(t)) return 'overdue';
        return 'open';
      }
      function plSumCollectData() {
        const bounds = plSumBounds();
        const incBacklog = !!document.getElementById('pl-sum-inc-backlog')?.checked;
        const todos = ws.planner.todos || [];
        const backlogAll = todos.filter(t => !plSumTaskDate(t));
        const matched = todos.filter(t => {
          const d = plSumTaskDate(t);
          if (!d) return incBacklog;
          return d >= bounds.start && d <= bounds.end;
        }).sort((a, b) => {
          const da = plSumTaskDate(a) || '9999-99-99';
          const db = plSumTaskDate(b) || '9999-99-99';
          if (da !== db) return da.localeCompare(db);
          return (a.scheduledStartSlot ?? 99) - (b.scheduledStartSlot ?? 99);
        });
        const hrsOf = arr => arr.reduce((acc, t) => acc + Number(t.slotsCount || 1) * 0.5, 0);
        const done = matched.filter(t => t.done);
        const overdue = matched.filter(t => !t.done && isTaskOverdue(t));
        const open = matched.filter(t => !t.done && !isTaskOverdue(t));
        const high = matched.filter(t => (t.priority || 'normal') === 'high');
        const highOpen = high.filter(t => !t.done).length;
        const highDone = high.filter(t => t.done).length;
        const focusArr = focusEnsureSessions().filter(s => s.date && s.date >= bounds.start && s.date <= bounds.end);
        const focusMins = focusArr.reduce((acc, s) => acc + Number(s.minutes || 0), 0);
        const rate = matched.length ? Math.round((done.length / matched.length) * 100) : 0;

        const catDefs = [
          { key: 'deep-work', label: 'Deep Work' },
          { key: 'meeting', label: 'Meeting' },
          { key: 'admin', label: 'Admin' },
          { key: 'personal', label: 'Personal' },
        ];
        const byCat = catDefs.map(c => {
          const rows = matched.filter(t => (t.category || 'deep-work') === c.key);
          return {
            ...c,
            total: rows.length,
            done: rows.filter(t => t.done).length,
            overdue: rows.filter(t => !t.done && isTaskOverdue(t)).length,
            open: rows.filter(t => !t.done && !isTaskOverdue(t)).length,
            hours: hrsOf(rows),
          };
        });

        return {
          bounds, incBacklog, matched,
          backlogCount: backlogAll.length,
          total: matched.length,
          totalHrs: hrsOf(matched),
          done, doneHrs: hrsOf(done),
          open, openHrs: hrsOf(open),
          overdue, overdueHrs: hrsOf(overdue),
          high, highOpen, highDone,
          focusMins, focusCount: focusArr.length,
          rate, byCat,
        };
      }
      function plSumRenderChart(rep) {
        const svg = document.getElementById('pl-sum-trend-svg');
        const titleEl = document.getElementById('pl-sum-chart-title');
        if (!svg) return;
        const W = 420, H = 155;

        if (plSumState.mode === 'date') {
          if (titleEl) titleEl.textContent = 'Selected Date Status Breakdown';
          const rows = [
            { label: 'Completed', count: rep.done.length, color: 'var(--green)' },
            { label: 'Open', count: rep.open.length, color: 'var(--accent)' },
            { label: 'Overdue', count: rep.overdue.length, color: 'var(--red)' },
            { label: 'High Prio', count: rep.high.length, color: 'var(--amber)' },
          ];
          const maxV = Math.max(1, ...rows.map(r => r.count));
          svg.innerHTML = rows.map((r, i) => {
            const y = 18 + i * 32;
            const bw = r.count ? Math.max(6, Math.round((r.count / maxV) * 265)) : 0;
            return `
              <text x="2" y="${y + 15}" fill="var(--muted)" font-size="11.5" font-weight="600">${r.label}</text>
              <rect x="82" y="${y}" width="265" height="20" rx="5" fill="var(--border-subtle)"></rect>
              ${bw ? `<rect x="82" y="${y}" width="${bw}" height="20" rx="5" fill="${r.color}"></rect>` : ''}
              <text x="357" y="${y + 15}" fill="var(--text)" font-size="12" font-family="var(--font-mono)" font-weight="700">${r.count}</text>
            `;
          }).join('');
          return;
        }

        // Build buckets for Weekly / Monthly / Range
        const buckets = [];
        const sDt = plSumParseDate(rep.bounds.start);
        const eDt = plSumParseDate(rep.bounds.end);
        const spanDays = Math.max(1, Math.round((eDt - sDt) / 86400000) + 1);

        if (plSumState.mode === 'week' || spanDays <= 14) {
          if (titleEl) titleEl.textContent = plSumState.mode === 'week' ? 'Daily Breakdown (Mon–Sun)' : `Daily Breakdown (${spanDays} days)`;
          for (let i = 0; i < spanDays; i++) {
            const d = new Date(sDt); d.setDate(sDt.getDate() + i);
            const ds = plSumFmtDate(d);
            const lbl = spanDays <= 7
              ? d.toLocaleDateString('en-US', { weekday: 'short' })
              : `${d.getMonth() + 1}/${d.getDate()}`;
            buckets.push({ start: ds, end: ds, label: lbl });
          }
        } else {
          if (titleEl) titleEl.textContent = plSumState.mode === 'month' ? 'Weekly Breakdown (Month)' : 'Period Breakdown';
          let cur = new Date(sDt);
          let idx = 1;
          while (cur <= eDt) {
            const bEnd = new Date(cur);
            bEnd.setDate(cur.getDate() + (plSumState.mode === 'month' ? 6 : Math.max(6, Math.ceil(spanDays / 6) - 1)));
            if (bEnd > eDt) bEnd.setTime(eDt.getTime());
            buckets.push({
              start: plSumFmtDate(cur),
              end: plSumFmtDate(bEnd),
              label: plSumState.mode === 'month' ? `W${idx}` : `${cur.getMonth() + 1}/${cur.getDate()}`,
            });
            cur = new Date(bEnd);
            cur.setDate(cur.getDate() + 1);
            idx++;
          }
        }

        const stats = buckets.map(b => {
          const rows = rep.matched.filter(t => {
            const td = plSumTaskDate(t);
            return td && td >= b.start && td <= b.end;
          });
          const done = rows.filter(t => t.done).length;
          const overdue = rows.filter(t => !t.done && isTaskOverdue(t)).length;
          const open = rows.filter(t => !t.done && !isTaskOverdue(t)).length;
          return { ...b, done, open, overdue, total: done + open + overdue };
        });

        const padL = 24, padR = 12, padT = 18, padB = 30;
        const chartW = W - padL - padR;
        const chartH = H - padT - padB;
        const maxV = Math.max(1, ...stats.map(s => s.total));
        const slotW = chartW / Math.max(1, stats.length);
        const barW = Math.min(34, Math.max(10, slotW * 0.62));

        let out = `<line x1="${padL}" y1="${padT + chartH}" x2="${W - padR}" y2="${padT + chartH}" stroke="var(--border)" />`;
        stats.forEach((s, i) => {
          const x = padL + i * slotW + (slotW - barW) / 2;
          let yCur = padT + chartH;
          const seg = (val, color) => {
            if (!val) return '';
            const h = Math.max(3, Math.round((val / maxV) * chartH));
            yCur -= h;
            return `<rect x="${x.toFixed(1)}" y="${yCur}" width="${barW.toFixed(1)}" height="${h}" rx="2" fill="${color}"></rect>`;
          };
          out += seg(s.done, 'var(--green)');
          out += seg(s.open, 'var(--accent)');
          out += seg(s.overdue, 'var(--red)');
          if (s.total > 0) {
            out += `<text x="${(x + barW / 2).toFixed(1)}" y="${Math.max(11, yCur - 4)}" text-anchor="middle" fill="var(--text)" font-size="10" font-family="var(--font-mono)" font-weight="700">${s.total}</text>`;
          }
          out += `<text x="${(x + barW / 2).toFixed(1)}" y="${H - 11}" text-anchor="middle" fill="var(--muted)" font-size="10.5" font-weight="600">${esc(s.label)}</text>`;
        });
        svg.innerHTML = out;
      }
      window.plRenderSummary = function () {
        if (!document.getElementById('pl-summary-details')) return;
        const rep = plSumCollectData();
        plSumState.lastReport = rep;

        const setTxt = (id, v) => { const el = document.getElementById(id); if (el) el.textContent = v; };
        setTxt('pl-sum-range-pill', rep.bounds.pill);
        setTxt('pl-sum-open-pill', `${rep.open.length} open`);
        setTxt('pl-sum-done-pill', `${rep.done.length} done`);
        setTxt('pl-sum-over-pill', `${rep.overdue.length} overdue`);
        setTxt('pl-sum-heading', rep.bounds.label);
        setTxt('pl-sum-backlog-note', rep.incBacklog
          ? `Includes ${rep.backlogCount} unscheduled backlog task(s)`
          : (rep.backlogCount ? `${rep.backlogCount} unscheduled backlog task(s) excluded` : ''));

        setTxt('pl-sum-k-total', String(rep.total));
        setTxt('pl-sum-k-total-h', `${rep.totalHrs.toFixed(1)}h planned`);
        setTxt('pl-sum-k-open', String(rep.open.length));
        setTxt('pl-sum-k-open-h', `${rep.openHrs.toFixed(1)}h left`);
        setTxt('pl-sum-k-done', String(rep.done.length));
        setTxt('pl-sum-k-rate', `${rep.rate}% done`);
        setTxt('pl-sum-k-over', String(rep.overdue.length));
        setTxt('pl-sum-k-over-h', `${rep.overdueHrs.toFixed(1)}h past due`);
        setTxt('pl-sum-k-high', String(rep.high.length));
        setTxt('pl-sum-k-high-sub', `${rep.highOpen} open / ${rep.highDone} done`);
        setTxt('pl-sum-k-focus', `${rep.focusMins}m`);
        setTxt('pl-sum-k-focus-sub', `${rep.focusCount} session(s)`);

        const denom = Math.max(1, rep.total);
        const setBar = (id, n) => { const el = document.getElementById(id); if (el) el.style.width = rep.total ? `${(n / denom) * 100}%` : '0%'; };
        setBar('pl-sum-bar-done', rep.done.length);
        setBar('pl-sum-bar-open', rep.open.length);
        setBar('pl-sum-bar-over', rep.overdue.length);

        plSumRenderChart(rep);

        const catWrap = document.getElementById('pl-sum-cat-wrap');
        if (catWrap) {
          catWrap.innerHTML = `
            <table class="pl-sum-cat-table">
              <thead><tr><th>Category</th><th>Open</th><th>Done</th><th>Over</th><th>Hrs</th></tr></thead>
              <tbody>
                ${rep.byCat.map(c => `
                  <tr>
                    <td>${esc(c.label)}</td>
                    <td style="color:var(--accent);">${c.open}</td>
                    <td style="color:var(--green);">${c.done}</td>
                    <td style="color:${c.overdue ? 'var(--red)' : 'var(--muted)'};">${c.overdue}</td>
                    <td>${c.hours.toFixed(1)}</td>
                  </tr>
                `).join('')}
              </tbody>
            </table>
          `;
        }

        const f = plSumState.filter;
        const rows = rep.matched.filter(t => {
          const st = plSumTaskStatus(t);
          if (f === 'open') return st === 'open';
          if (f === 'done') return st === 'done';
          if (f === 'overdue') return st === 'overdue';
          if (f === 'high') return (t.priority || 'normal') === 'high';
          return true;
        });
        setTxt('pl-sum-list-count', `${rows.length} task${rows.length === 1 ? '' : 's'}`);

        const catLabels = { 'deep-work': 'Deep Work', meeting: 'Meeting', admin: 'Admin', personal: 'Personal' };
        const listEl = document.getElementById('pl-sum-list');
        if (listEl) {
          if (!rows.length) {
            listEl.innerHTML = `<div class="empty-box" style="padding:16px;">No tasks found for this period &amp; filter.</div>`;
          } else {
            listEl.innerHTML = rows.map(t => {
              const st = plSumTaskStatus(t);
              const td = plSumTaskDate(t);
              const timeStr = (t.scheduledDate && t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined)
                ? ` · ${slotRange(t.scheduledStartSlot, t.slotsCount || 1)}`
                : '';
              const badge = st === 'done'
                ? `<span class="pill pill-green">✓ Done</span>`
                : (st === 'overdue' ? `<span class="pill pill-red">Overdue</span>` : `<span class="pill pill-blue">Open</span>`);
              return `
                <div class="pl-sum-row st-${st}">
                  <input type="checkbox" ${t.done ? 'checked' : ''} onchange="plToggleDone('${t.id}')" style="margin-top:3px;" aria-label="Toggle ${esc(t.title)}" />
                  <div class="pl-sum-row-main">
                    <div class="pl-sum-row-title">${esc(t.title)}</div>
                    <div class="pl-sum-row-meta">
                      ${badge}
                      <span>${td ? esc(shortDateLabel(td) + timeStr) : 'Backlog'}</span>
                      <span class="pill">${formatDuration(t.slotsCount || 1)}</span>
                      <span class="pill">${esc(catLabels[t.category] || t.category || 'Deep Work')}</span>
                      ${(t.priority === 'high') ? `<span class="pill pill-red">High</span>` : ''}
                      ${(t.logs && t.logs.length) ? `<span class="pill pill-amber">${t.logs.length} log${t.logs.length > 1 ? 's' : ''}</span>` : ''}
                    </div>
                  </div>
                </div>
              `;
            }).join('');
          }
        }
      };
      window.plSumSetMode = function (mode) {
        plSumState.mode = ['date', 'week', 'month', 'range'].includes(mode) ? mode : 'date';
        ['date', 'week', 'month', 'range'].forEach(m => {
          document.getElementById(`pl-sum-m-${m}`)?.classList.toggle('is-active', m === plSumState.mode);
        });
        const isRange = plSumState.mode === 'range';
        const dEl = document.getElementById('pl-sum-date');
        const rEl = document.getElementById('pl-sum-range-inputs');
        const prevEl = document.getElementById('pl-sum-prev');
        const nextEl = document.getElementById('pl-sum-next');
        if (dEl) dEl.hidden = isRange;
        if (rEl) rEl.hidden = !isRange;
        if (prevEl) prevEl.hidden = isRange;
        if (nextEl) nextEl.hidden = isRange;
        plRenderSummary();
      };
      window.plSumOnDateChange = function () {
        const val = document.getElementById('pl-sum-date')?.value;
        if (val) plSumState.refDate = val;
        plRenderSummary();
      };
      window.plSumShift = function (dir) {
        const dt = plSumParseDate(plSumState.refDate || todayStr());
        if (plSumState.mode === 'week') dt.setDate(dt.getDate() + dir * 7);
        else if (plSumState.mode === 'month') dt.setMonth(dt.getMonth() + dir);
        else dt.setDate(dt.getDate() + dir);
        plSumState.refDate = plSumFmtDate(dt);
        const dEl = document.getElementById('pl-sum-date');
        if (dEl) dEl.value = plSumState.refDate;
        plRenderSummary();
      };
      window.plSumJumpToday = function () {
        const today = todayStr();
        plSumState.refDate = today;
        const dEl = document.getElementById('pl-sum-date');
        if (dEl) dEl.value = today;
        if (plSumState.mode === 'range') {
          const fromEl = document.getElementById('pl-sum-from');
          const toEl = document.getElementById('pl-sum-to');
          if (fromEl) fromEl.value = plSumAddDays(today, -6);
          if (toEl) toEl.value = today;
        }
        plRenderSummary();
      };
      window.plSumSetFilter = function (f) {
        plSumState.filter = f;
        ['all', 'open', 'done', 'overdue', 'high'].forEach(k => {
          document.getElementById(`pl-sum-f-${k}`)?.classList.toggle('is-active', k === f);
        });
        plRenderSummary();
      };
      window.plOpenSummary = function () {
        if (ws.activeView !== 'planner') switchView('planner');
        const det = document.getElementById('pl-summary-details');
        if (det) {
          det.open = true;
          plRenderSummary();
          setTimeout(() => det.scrollIntoView({ behavior: 'smooth', block: 'start' }), 40);
        }
      };
      function plSumBuildMarkdown(rep) {
        const lines = [
          `# Task Summary — ${rep.bounds.label}`,
          `- **Total:** ${rep.total} (${rep.totalHrs.toFixed(1)}h) · **Completion Rate:** ${rep.rate}%`,
          `- **Completed:** ${rep.done.length} (${rep.doneHrs.toFixed(1)}h) | **Open:** ${rep.open.length} (${rep.openHrs.toFixed(1)}h) | **Overdue:** ${rep.overdue.length} (${rep.overdueHrs.toFixed(1)}h)`,
          `- **High Priority:** ${rep.high.length} (${rep.highOpen} open / ${rep.highDone} done) · **Focus Logged:** ${rep.focusMins}m (${rep.focusCount} sessions)`,
          '',
          '## By Category',
          '| Category | Open | Done | Overdue | Hours |',
          '| --- | ---: | ---: | ---: | ---: |',
          ...rep.byCat.map(c => `| ${c.label} | ${c.open} | ${c.done} | ${c.overdue} | ${c.hours.toFixed(1)} |`),
        ];
        const addSection = (heading, arr, box) => {
          if (!arr.length) return;
          lines.push('', `## ${heading} (${arr.length})`);
          arr.forEach(t => {
            const td = plSumTaskDate(t) || 'Backlog';
            const slot = (t.scheduledDate && t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined)
              ? ` ${slotRange(t.scheduledStartSlot, t.slotsCount || 1)}`
              : '';
            lines.push(`- [${box}] ${t.title} — ${td}${slot} (${formatDuration(t.slotsCount || 1)}, ${t.priority || 'normal'})`);
          });
        };
        addSection('Overdue', rep.overdue, ' ');
        addSection('Open', rep.open, ' ');
        addSection('Completed', rep.done, 'x');
        return lines.join('\n');
      }
      function plSumDownload(filename, content, mime) {
        const blob = new Blob([content], { type: mime });
        const url = URL.createObjectURL(blob);
        const a = document.createElement('a');
        a.href = url; a.download = filename;
        document.body.appendChild(a); a.click(); a.remove();
        URL.revokeObjectURL(url);
      }
      window.plSumCopyReport = function () {
        const rep = plSumState.lastReport || plSumCollectData();
        copyText(plSumBuildMarkdown(rep), 'Task summary copied to clipboard!');
      };
      window.plSumExportMd = function () {
        const rep = plSumState.lastReport || plSumCollectData();
        plSumDownload(`task-summary-${rep.bounds.fileTag}.md`, plSumBuildMarkdown(rep), 'text/markdown;charset=utf-8');
        showToast('Exported Markdown task summary!');
      };
      window.plSumExportCsv = function () {
        const rep = plSumState.lastReport || plSumCollectData();
        const csvCell = v => `"${String(v ?? '').replace(/"/g, '""')}"`;
        const rows = [['Date', 'Time Slot', 'Title', 'Status', 'Priority', 'Category', 'Duration (hrs)', 'Repeat', 'Logs']];
        rep.matched.forEach(t => {
          const st = t.done ? 'Completed' : (isTaskOverdue(t) ? 'Overdue' : 'Open');
          const slot = (t.scheduledDate && t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined)
            ? slotRange(t.scheduledStartSlot, t.slotsCount || 1)
            : '';
          rows.push([
            plSumTaskDate(t) || 'Backlog',
            slot,
            t.title,
            st,
            t.priority || 'normal',
            t.category || 'deep-work',
            (Number(t.slotsCount || 1) * 0.5).toFixed(1),
            t.repeat || 'none',
            (t.logs || []).length,
          ]);
        });
        const body = rows.map(r => r.map(csvCell).join(',')).join('\n');
        plSumDownload(`task-summary-${rep.bounds.fileTag}.csv`, body, 'text/csv;charset=utf-8');
        showToast('Exported CSV task summary!');
      };
      function plRenderDaySchedule() {
        const box = document.getElementById('pl-day-cards');
        if (!box) return;
        const todos = ws.planner.todos || [];
        const today = todayStr();
        const sel = ws.planner.selectedDate || today;
        const tomorrowDt = new Date();
        tomorrowDt.setDate(tomorrowDt.getDate() + 1);
        const tomorrow = `${tomorrowDt.getFullYear()}-${String(tomorrowDt.getMonth() + 1).padStart(2, '0')}-${String(tomorrowDt.getDate()).padStart(2, '0')}`;

        const byDate = new Map();
        byDate.set(today, { pending: 0, done: 0, slots: 0 });
        if (sel && !byDate.has(sel)) byDate.set(sel, { pending: 0, done: 0, slots: 0 });
        let backlogPend = 0, backlogDone = 0;

        for (const t of todos) {
          if (t.scheduledDate) {
            if (!byDate.has(t.scheduledDate)) byDate.set(t.scheduledDate, { pending: 0, done: 0, slots: 0 });
            const row = byDate.get(t.scheduledDate);
            if (t.done) row.done += 1; else row.pending += 1;
            row.slots += (t.slotsCount || 1);
          } else {
            if (t.done) backlogDone += 1; else backlogPend += 1;
          }
        }

        const dates = Array.from(byDate.keys()).sort((a, b) => a.localeCompare(b));
        const fmtCardDate = ds => {
          if (ds === today) {
            const [y, m, d] = ds.split('-').map(Number);
            const lbl = new Intl.DateTimeFormat('en-US', { month: 'short', day: 'numeric' }).format(new Date(y, m - 1, d));
            return `Today · ${lbl}`;
          }
          if (ds === tomorrow) {
            const [y, m, d] = ds.split('-').map(Number);
            const lbl = new Intl.DateTimeFormat('en-US', { month: 'short', day: 'numeric' }).format(new Date(y, m - 1, d));
            return `Tmrw · ${lbl}`;
          }
          const [y, m, d] = ds.split('-').map(Number);
          return new Intl.DateTimeFormat('en-US', { weekday: 'short', month: 'short', day: 'numeric' }).format(new Date(y, m - 1, d));
        };

        let html = dates.map(ds => {
          const st = byDate.get(ds);
          const total = st.pending + st.done;
          const pct = total ? Math.round((st.done / total) * 100) : 0;
          const cls = ds === sel ? ' is-selected' : '';
          const stateCls = total === 0 ? '' : (st.pending === 0 ? ' is-all-done' : ' is-has-pending');
          return `<button type="button" class="pl-day-card${cls}${stateCls}" onclick="plSetDate('${ds}')" title="Jump calendar to ${esc(ds)}">
            <div class="pl-day-card-top">
              <span class="pl-day-card-name">${esc(fmtCardDate(ds))}</span>
              <span class="pl-day-card-hrs">${st.slots ? (st.slots * 0.5).toFixed(1) + 'h' : '—'}</span>
            </div>
            <div class="pl-day-card-counts">
              ${st.pending ? `<span class="pl-dc-pill pl-dc-pend">${st.pending} pending</span>` : ''}
              ${st.done ? `<span class="pl-dc-pill pl-dc-done">✓ ${st.done} done</span>` : ''}
              ${total === 0 ? `<span class="pl-dc-pill pl-dc-zero">No tasks</span>` : ''}
            </div>
            <div class="pl-kpi-bar" style="margin-top:1px;"><i style="width:${pct}%; background:${st.pending === 0 && total > 0 ? 'var(--green)' : 'var(--accent)'};"></i></div>
          </button>`;
        }).join('');

        const overdueTotal = todos.filter(t => isTaskOverdue(t)).length;
        if (overdueTotal > 0) {
          html = `<button type="button" class="pl-day-card is-overdue-card" onclick="plSwitchLeft('todos'); plSetFilter('overdue');" title="Show overdue tasks">
            <div class="pl-day-card-top">
              <span class="pl-day-card-name" style="color:var(--red);">Overdue</span>
              <span class="pl-day-card-hrs" style="color:var(--red); font-weight:700;">!</span>
            </div>
            <div class="pl-day-card-counts">
              <span class="pl-dc-pill pl-dc-over">${overdueTotal} overdue</span>
            </div>
            <div class="pl-kpi-bar" style="margin-top:1px;"><i style="width:100%; background:var(--red);"></i></div>
          </button>` + html;
        }
        if (backlogPend || backlogDone) {
          const bTotal = backlogPend + backlogDone;
          const bPct = bTotal ? Math.round((backlogDone / bTotal) * 100) : 0;
          html += `<button type="button" class="pl-day-card is-backlog" onclick="plSwitchLeft('todos'); const f=document.getElementById('pl-filter'); if(f){f.value='unscheduled';} ws.planner.filter='unscheduled'; plRenderAll();" title="Show unscheduled backlog tasks">
            <div class="pl-day-card-top">
              <span class="pl-day-card-name">Unscheduled</span>
              <span class="pl-day-card-hrs">${bTotal}</span>
            </div>
            <div class="pl-day-card-counts">
              ${backlogPend ? `<span class="pl-dc-pill pl-dc-pend">${backlogPend} pending</span>` : ''}
              ${backlogDone ? `<span class="pl-dc-pill pl-dc-done">✓ ${backlogDone} done</span>` : ''}
            </div>
            <div class="pl-kpi-bar" style="margin-top:1px;"><i style="width:${bPct}%; background:var(--green);"></i></div>
          </button>`;
        }
        box.innerHTML = html;
      }
      window.plSetDate = function (d) {
        if (d) {
          ws.planner.selectedDate = d;
          plEditSlotKey = null;
          if (plSumState.mode === 'date') {
            plSumState.refDate = d;
            const sd = document.getElementById('pl-sum-date');
            if (sd) sd.value = d;
          }
          plRenderAll();
          saveWs();
        }
      };
      window.plShiftDate = function (delta) {
        const [y, m, d] = ws.planner.selectedDate.split('-').map(Number);
        const dt = new Date(y, m - 1, d + delta);
        plSetDate(`${dt.getFullYear()}-${String(dt.getMonth() + 1).padStart(2, '0')}-${String(dt.getDate()).padStart(2, '0')}`);
      };
      window.plJumpToday = function () { plSetDate(todayStr()); };
      window.plSetRange = function (r) { ws.planner.calendarRange = r; plRenderSlots(); saveWs(); };
      window.plLoadSample = function () {
        const d = ws.planner.selectedDate, cs = Math.max(18, Math.min(34, currentSlotIdx() + 1));
        if (plCanPlace(d, cs, 4)) ws.planner.todos.push({ id: uid('td'), title: 'Deep Work Architecture Sprint', priority: 'high', category: 'deep-work', slotsCount: 4, done: false, scheduledDate: d, scheduledStartSlot: cs, dueDate: d, reminder: { enabled: true, leadMinutes: 10, firedKey: null }, createdAt: Date.now() });
        if (plCanPlace(d, cs + 5, 1)) ws.planner.blocks[`${d}|${cs + 5}`] = { date: d, slotIndex: cs + 5, title: 'Break / Walk', category: 'personal' };
        plRenderAll(); saveWs(); showToast('Sample 2h block & break loaded!');
      };
      window.plExportCsv = function () {
        const rows = ['Title,Date,Time,Duration,Status,LogsCount,LatestOutcome,NextAction,NextDate'];
        for (const t of ws.planner.todos) {
          const lg = (t.logs && t.logs[0]) || null;
          rows.push(`"${t.title.replace(/"/g, '""')}",${t.scheduledDate || ''},${t.scheduledDate ? slotRange(t.scheduledStartSlot, t.slotsCount || 1) : 'Backlog'},${formatDuration(t.slotsCount || 1)},${t.done ? 'Done' : 'Open'},${(t.logs || []).length},"${((lg?.doneNotes || '').replace(/\n/g, ' ')).replace(/"/g, '""')}","${((lg?.nextAction || '').replace(/\n/g, ' ')).replace(/"/g, '""')}",${lg?.nextDate || ''}`);
        }
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([rows.join('\n')], { type: 'text/csv' }));
        a.download = `schedule-${ws.planner.selectedDate}.csv`;
        a.click();
      };
      function icsEscape(str) {
        return String(str || '')
          .replace(/\\/g, '\\\\')
          .replace(/;/g, '\\;')
          .replace(/,/g, '\\,')
          .replace(/\r?\n/g, '\\n');
      }
      function icsPad(n) { return String(n).padStart(2, '0'); }
      function icsStampUtc(d) {
        return `${d.getUTCFullYear()}${icsPad(d.getUTCMonth() + 1)}${icsPad(d.getUTCDate())}T${icsPad(d.getUTCHours())}${icsPad(d.getUTCMinutes())}${icsPad(d.getUTCSeconds())}Z`;
      }
      function icsLocalFromSlot(dateStr, slotIndex) {
        const [y, m, d] = String(dateStr).split('-').map(Number);
        const totalMin = slotIndex * 30;
        const dt = new Date(y, m - 1, d, Math.floor(totalMin / 60), totalMin % 60, 0);
        return `${dt.getFullYear()}${icsPad(dt.getMonth() + 1)}${icsPad(dt.getDate())}T${icsPad(dt.getHours())}${icsPad(dt.getMinutes())}00`;
      }
      function buildIcsFromTasks(tasks) {
        const nowStamp = icsStampUtc(new Date());
        const lines = [
          'BEGIN:VCALENDAR',
          'VERSION:2.0',
          'PRODID:-//Task Studio//Time Planner//EN',
          'CALSCALE:GREGORIAN',
          'METHOD:PUBLISH'
        ];
        for (const t of tasks) {
          if (!t.scheduledDate || t.scheduledStartSlot === null || t.scheduledStartSlot === undefined) continue;
          const sc = t.slotsCount || 1;
          const dtStart = icsLocalFromSlot(t.scheduledDate, t.scheduledStartSlot);
          const dtEnd = icsLocalFromSlot(t.scheduledDate, t.scheduledStartSlot + sc);
          const descParts = [
            `Duration: ${formatDuration(sc)}`,
            t.priority ? `Priority: ${t.priority}` : '',
            t.done ? 'Status: Completed' : 'Status: Open'
          ];
          const lg = (t.logs && t.logs[0]) || null;
          if (lg?.doneNotes) descParts.push(`Latest Outcome: ${lg.doneNotes}`);
          if (lg?.nextAction) descParts.push(`Next Action: ${lg.nextAction}${lg.nextDate ? ' (' + lg.nextDate + ')' : ''}`);
          const desc = descParts.filter(Boolean).join('\n');
          lines.push('BEGIN:VEVENT');
          lines.push(`UID:taskstudio-${String(t.id).replace(/[^a-zA-Z0-9_-]/g, '')}@local`);
          lines.push(`DTSTAMP:${nowStamp}`);
          lines.push(`DTSTART:${dtStart}`);
          lines.push(`DTEND:${dtEnd}`);
          lines.push(`SUMMARY:${icsEscape(t.title)}`);
          if (desc) lines.push(`DESCRIPTION:${icsEscape(desc)}`);
          lines.push(`STATUS:${t.done ? 'COMPLETED' : 'CONFIRMED'}`);
          const lead = Number(t.reminder?.leadMinutes || 0);
          if (t.reminder?.enabled !== false && lead >= 0) {
            lines.push('BEGIN:VALARM');
            lines.push('ACTION:DISPLAY');
            lines.push(`DESCRIPTION:${icsEscape(t.title)}`);
            lines.push(`TRIGGER:-PT${lead}M`);
            lines.push('END:VALARM');
          }
          lines.push('END:VEVENT');
        }
        lines.push('END:VCALENDAR');
        return lines.join('\r\n') + '\r\n';
      }
      function triggerIcsDownload(filename, content) {
        const blob = new Blob([content], { type: 'text/calendar;charset=utf-8' });
        const url = URL.createObjectURL(blob);
        const a = document.createElement('a');
        a.href = url;
        a.download = filename;
        document.body.appendChild(a);
        a.click();
        a.remove();
        setTimeout(() => URL.revokeObjectURL(url), 1000);
      }
      window.plExportIcs = function () {
        const scheduled = (ws.planner.todos || []).filter(t => t.scheduledDate && t.scheduledStartSlot !== null && t.scheduledStartSlot !== undefined);
        if (!scheduled.length) { showToast('No scheduled tasks to export.'); return; }
        triggerIcsDownload(`task-studio-schedule-${ws.planner.selectedDate}.ics`, buildIcsFromTasks(scheduled));
        showToast(`Exported ${scheduled.length} task${scheduled.length > 1 ? 's' : ''} to .ics`);
      };
      window.plExportTaskIcs = function (todoId) {
        const t = (ws.planner.todos || []).find(x => x.id === todoId);
        if (!t || !t.scheduledDate || t.scheduledStartSlot === null || t.scheduledStartSlot === undefined) {
          showToast('Schedule this task first before exporting.');
          return;
        }
        const slug = String(t.title || 'task').toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '').slice(0, 40) || 'task';
        triggerIcsDownload(`${slug}-${t.scheduledDate}.ics`, buildIcsFromTasks([t]));
        showToast('Task exported to .ics');
      };
      window.plConvertTz = function (e) {
        e.preventDefault();
        const dv = document.getElementById('tz-date').value, tv = document.getElementById('tz-time').value;
        const src = document.getElementById('tz-src').value, dst = document.getElementById('tz-dst').value;
        const [y, m, d] = dv.split('-').map(Number), [hh, mm] = tv.split(':').map(Number);
        const approx = Date.UTC(y, m - 1, d, hh, mm);
        const fmt = (ms, tz) => new Intl.DateTimeFormat('en-US', { timeZone: tz, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hourCycle: 'h23' }).formatToParts(new Date(ms));
        const off = tz => {
          const p = Object.fromEntries(fmt(approx, tz).map(x => [x.type, Number(x.value)]));
          return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute) - approx;
        };
        const ts = approx - off(src);
        document.getElementById('tz-result').textContent = new Intl.DateTimeFormat('en-US', { timeZone: dst, weekday: 'short', month: 'short', day: 'numeric', year: 'numeric', hour: '2-digit', minute: '2-digit', hour12: true, timeZoneName: 'short' }).format(new Date(ts));
      };

      // ===================================================================
      // MODULE 4: TEAM BOOKMARKS (Multi-Target Combo Box Add/Select/Copy)
      // ===================================================================
      let bookmarks = [];
      let bmType = 'all';
      let bmView = localStorage.getItem('tb_view_mode') || 'folders';
      let bmCollapsed = new Set((() => { try { return JSON.parse(localStorage.getItem('tb_collapsed_folders') || '[]'); } catch { return []; } })());
      let bmIsLocal = false;
      let bmDraftTargets = [];
      let bmPreviewItems = [];
      let bmSelectedTargetIdx = {}; // bookmarkId -> selected combo box index

      function bmTargetsOf(b) {
        if (Array.isArray(b.targets) && b.targets.length) return b.targets;
        return b.target ? [{ target: b.target, type: b.type || inferType(b.target), label: '' }] : [];
      }
      function bmTypeIcon(t) { return t === 'folder' ? '📁' : t === 'file' ? '📄' : '🌐'; }

      async function bmLoadInfo() {
        try {
          const res = await fetch('/api/info');
          const info = await res.json();
          bmIsLocal = !!info.is_localhost;
          document.getElementById('bm-share-url').textContent = info.share_url;
          const lo = document.getElementById('btn-logout');
          if (lo) lo.hidden = !info.auth_enabled;
        } catch (_) {}
      }
      window.tsLogout = async function () {
        try { await fetch('/api/auth/logout', { method: 'POST' }); } catch (_) {}
        location.replace('/login');
      };
      async function bmLoad() {
        try {
          const res = await fetch('/api/bookmarks');
          bookmarks = await res.json();
          bmRender();
          updateNavCounts();
        } catch (_) {}
      }
      window.bmCopyShare = function () { copyText(document.getElementById('bm-share-url').textContent, 'Team link copied!'); };
      window.bmSetType = function (t) {
        bmType = t;
        ['all', 'link', 'folder', 'file'].forEach(k => document.getElementById(`bm-t-${k}`).classList.toggle('is-active', k === t));
        bmRender();
      };
      window.bmSetView = function (v) {
        bmView = v;
        localStorage.setItem('tb_view_mode', v);
        ['folders', 'category', 'grid'].forEach(k => document.getElementById(`bm-v-${k}`).classList.toggle('is-active', k === v));
        bmRender();
      };
      window.bmExpandAll = function (expand) {
        if (expand) bmCollapsed.clear();
        else { bmCollapsed.add('special:pinned'); bookmarks.forEach(b => bmCollapsed.add(bmGroupKey(b).key)); }
        localStorage.setItem('tb_collapsed_folders', JSON.stringify(Array.from(bmCollapsed)));
        bmRender();
      };
      function bmGroupKey(b) {
        if (bmView === 'category') {
          const c = (b.category || 'General').trim() || 'General';
          return { key: `cat:${c.toLowerCase()}`, label: c, icon: '📂' };
        }
        const first = bmTargetsOf(b)[0] || { target: '', type: 'link' };
        if (first.type === 'link') {
          try {
            const raw = /^https?:\/\//i.test(first.target) ? first.target : 'http://' + first.target;
            const h = new URL(raw).hostname.replace(/^www\./, '').toLowerCase();
            return { key: `site:${h}`, label: h || 'Other', icon: '🌐' };
          } catch { return { key: 'site:other', label: 'Other', icon: '🌐' }; }
        }
        const dm = first.target.match(/^([A-Za-z]):\\/);
        return dm ? { key: `drive:${dm[1].toUpperCase()}`, label: `Drive ${dm[1].toUpperCase()}:\\`, icon: '📁' } : { key: 'path:local', label: 'Windows Paths', icon: '📁' };
      }
      window.bmToggleFolder = function (key) {
        if (bmCollapsed.has(key)) bmCollapsed.delete(key); else bmCollapsed.add(key);
        localStorage.setItem('tb_collapsed_folders', JSON.stringify(Array.from(bmCollapsed)));
        bmRender();
      };
      window.bmSelectCombo = function (bmId, idx) {
        bmSelectedTargetIdx[bmId] = Number(idx);
        bmRender();
      };
      window.bmCopySelected = function (bmId) {
        const b = bookmarks.find(x => x.id === bmId); if (!b) return;
        const ts = bmTargetsOf(b);
        const idx = Math.min(ts.length - 1, Math.max(0, bmSelectedTargetIdx[bmId] || 0));
        if (ts[idx]) copyText(ts[idx].target, `Copied: ${ts[idx].label || ts[idx].target}`);
      };
      window.bmCopyAllItemTargets = function (bmId) {
        const b = bookmarks.find(x => x.id === bmId); if (!b) return;
        const ts = bmTargetsOf(b);
        copyText(ts.map(x => x.target).join('\n'), `Copied all ${ts.length} links/folders!`);
      };
      window.bmOpenSelected = async function (bmId) {
        const b = bookmarks.find(x => x.id === bmId); if (!b) return;
        const ts = bmTargetsOf(b);
        const idx = Math.min(ts.length - 1, Math.max(0, bmSelectedTargetIdx[bmId] || 0));
        const chosen = ts[idx];
        if (!chosen) return;
        if (chosen.type === 'link') window.open(chosen.target, '_blank', 'noopener,noreferrer');
        else if (bmIsLocal) {
          const res = await fetch(`/api/bookmarks/${bmId}/open`, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ target: chosen.target }) });
          const d = await res.json();
          showToast(res.ok ? 'Opened on host machine' : (d.error || 'Could not open path'));
        } else {
          copyText(chosen.target, 'Path copied! Paste in File Explorer');
        }
      };
      window.bmTogglePin = async function (id) {
        const res = await fetch(`/api/bookmarks/${id}/pin`, { method: 'POST' });
        if (res.ok) bmLoad();
      };
      window.bmDelete = async function (id) {
        if (!confirm('Delete this bookmark for the team?')) return;
        const res = await fetch(`/api/bookmarks/${id}`, { method: 'DELETE' });
        if (res.ok) { bmLoad(); showToast('Bookmark deleted'); }
      };
      function bmRenderTargetControl(b) {
        const ts = bmTargetsOf(b);
        if (!ts.length) return '';
        const idx = Math.min(ts.length - 1, Math.max(0, bmSelectedTargetIdx[b.id] || 0));
        const sel = ts[idx];
        const openLbl = sel.type === 'link' ? 'Open' : (bmIsLocal ? 'Open Local' : 'Open');
        if (ts.length === 1) {
          return `
            <div class="bm-combo-row">
              <span class="bm-single-path">${bmTypeIcon(sel.type)} ${sel.label ? `<strong>${esc(sel.label)}:</strong> ` : ''}${esc(sel.target)}</span>
              <button type="button" class="btn btn-xs btn-primary" onclick="bmOpenSelected(${b.id})">${openLbl}</button>
              <button type="button" class="btn btn-xs" onclick="bmCopySelected(${b.id})">Copy</button>
            </div>
          `;
        }
        return `
          <div class="bm-combo-row">
            <select class="select" aria-label="Select link or folder for ${esc(b.title)}" onchange="bmSelectCombo(${b.id}, this.value)">
              ${ts.map((t, i) => `<option value="${i}"${i === idx ? ' selected' : ''}>${bmTypeIcon(t.type)} ${t.label ? esc(t.label) + ' — ' : ''}${esc(t.target)}</option>`).join('')}
            </select>
            <button type="button" class="btn btn-xs btn-primary" onclick="bmOpenSelected(${b.id})">${openLbl}</button>
            <button type="button" class="btn btn-xs" onclick="bmCopySelected(${b.id})">Copy</button>
            <button type="button" class="btn btn-xs" onclick="bmCopyAllItemTargets(${b.id})" title="Copy all ${ts.length} targets">All (${ts.length})</button>
          </div>
        `;
      }
      function bmRenderItemCard(b, asRow = false) {
        const ts = bmTargetsOf(b);
        const tags = (b.tags || '').split(',').map(x => x.trim()).filter(Boolean).map(x => `<span class="pill">#${esc(x)}</span>`).join('');
        const cls = asRow ? 'bm-row' : `bm-card${b.pinned ? ' bm-card-pinned' : ''}`;
        return `
          <div class="${cls}">
            <div class="bm-row-top">
              <div style="display:flex; align-items:center; gap:6px; flex-wrap:wrap;">
                <strong>${esc(b.title)}</strong>
                ${b.pinned ? '<span class="pill pill-amber">📌 Pinned</span>' : ''}
                ${ts.length > 1 ? `<span class="pill pill-blue">${ts.length} links/folders</span>` : ''}
                <span class="pill">${esc(b.category)}</span>
              </div>
              <div style="display:flex; gap:4px;">
                <button type="button" class="btn btn-xs" onclick="bmTogglePin(${b.id})">${b.pinned ? 'Unpin' : 'Pin'}</button>
                <button type="button" class="btn btn-xs" onclick="bmEdit(${b.id})">Edit</button>
                <button type="button" class="btn btn-xs btn-danger" onclick="bmDelete(${b.id})">Delete</button>
              </div>
            </div>
            ${bmRenderTargetControl(b)}
            ${b.description ? `<div style="font-size:0.8rem; color:var(--text-secondary);">${esc(b.description)}</div>` : ''}
            <div style="display:flex; flex-wrap:wrap; gap:5px; align-items:center; font-size:0.72rem; color:var(--muted);">
              ${tags} <span>by ${esc(b.added_by)}</span>
            </div>
          </div>
        `;
      }
      window.bmRender = function () {
        const q = (document.getElementById('bm-search').value || '').trim().toLowerCase();
        const filtered = bookmarks.filter(b => {
          const ts = bmTargetsOf(b);
          if (bmType !== 'all' && !ts.some(t => t.type === bmType)) return false;
          if (!q) return true;
          const hay = [b.title, b.category, b.tags, b.description, b.added_by, ...ts.map(t => `${t.label} ${t.target}`)].join(' ').toLowerCase();
          return hay.includes(q);
        });
        const box = document.getElementById('bm-container');
        if (!filtered.length) {
          box.innerHTML = `<div class="empty-box">No bookmarks match. Click <strong>+ Add Bookmark</strong> to save single or multiple links/folders.</div>`;
          return;
        }
        if (bmView === 'grid') {
          box.innerHTML = `<div class="bm-grid">${filtered.map(b => bmRenderItemCard(b, false)).join('')}</div>`;
          return;
        }
        const pinned = filtered.filter(b => b.pinned);
        const groups = new Map();
        for (const b of filtered) {
          const g = bmGroupKey(b);
          if (!groups.has(g.key)) groups.set(g.key, { ...g, items: [] });
          groups.get(g.key).items.push(b);
        }
        const renderFolder = (g, extra = '') => {
          const closed = bmCollapsed.has(g.key);
          return `
            <div class="bm-folder ${extra}">
              <div class="bm-folder-head" onclick="bmToggleFolder('${esc(g.key)}')">
                <div class="bm-folder-title"><span>${closed ? '▶' : '▼'}</span><span>${g.icon}</span><span>${esc(g.label)}</span><span class="pill pill-blue">${g.items.length}</span></div>
                <button type="button" class="btn btn-xs" onclick="event.stopPropagation(); bmToggleFolder('${esc(g.key)}')">${closed ? 'Expand' : 'Collapse'}</button>
              </div>
              ${closed ? '' : `<div class="bm-folder-items">${g.items.map(b => bmRenderItemCard(b, true)).join('')}</div>`}
            </div>
          `;
        };
        let html = '<div class="bm-folder-stack">';
        if (pinned.length) html += renderFolder({ key: 'special:pinned', label: 'Pinned Bookmarks', icon: '📌', items: pinned }, 'bm-folder-pinned');
        html += Array.from(groups.values()).sort((a, b) => b.items.length - a.items.length || a.label.localeCompare(b.label)).map(g => renderFolder(g)).join('');
        html += '</div>';
        box.innerHTML = html;
      };

      // Multi-target Bookmark Modal
      function bmRenderDraftTargets() {
        const el = document.getElementById('bm-draft-targets');
        if (!bmDraftTargets.length) { el.innerHTML = `<div style="font-size:0.76rem; color:var(--muted);">No links/folders added yet.</div>`; return; }
        el.innerHTML = bmDraftTargets.map((t, i) => `
          <div class="bm-target-item">
            <span class="pill">${bmTypeIcon(t.type)} ${esc(t.type)}</span>
            ${t.label ? `<strong>${esc(t.label)}</strong>` : ''}
            <code title="${esc(t.target)}">${esc(t.target)}</code>
            <button type="button" class="btn btn-xs btn-danger" onclick="bmRemoveDraftTarget(${i})">×</button>
          </div>
        `).join('');
      }
      window.bmAddDraftTarget = function () {
        const target = document.getElementById('bm-add-target').value.trim();
        if (!target) return;
        const explicit = document.getElementById('bm-add-type').value;
        const label = document.getElementById('bm-add-label').value.trim();
        const type = inferType(target, target.startsWith('http') ? 'link' : explicit);
        if (!bmDraftTargets.some(x => x.target.toLowerCase() === target.toLowerCase())) {
          bmDraftTargets.push({ target, type, label });
        }
        document.getElementById('bm-add-target').value = '';
        document.getElementById('bm-add-label').value = '';
        bmRenderDraftTargets();
      };
      window.bmRemoveDraftTarget = function (i) { bmDraftTargets.splice(i, 1); bmRenderDraftTargets(); };
      window.bmOpenModal = function (bm = null) {
        document.getElementById('bm-modal-title').textContent = bm ? 'Edit Bookmark' : 'Add Bookmark';
        document.getElementById('bm-id').value = bm ? bm.id : '';
        document.getElementById('bm-title').value = bm ? bm.title : '';
        document.getElementById('bm-cat').value = bm ? bm.category : 'General';
        document.getElementById('bm-added-by').value = bm ? bm.added_by : 'Team';
        document.getElementById('bm-tags').value = bm ? bm.tags : '';
        document.getElementById('bm-desc').value = bm ? bm.description : '';
        document.getElementById('bm-pinned').checked = bm ? !!bm.pinned : false;
        document.getElementById('bm-add-target').value = '';
        document.getElementById('bm-add-label').value = '';
        bmDraftTargets = bm ? bmTargetsOf(bm).map(x => ({ ...x })) : [];
        bmRenderDraftTargets();
        document.getElementById('bm-modal').showModal();
      };
      window.bmEdit = function (id) { const b = bookmarks.find(x => x.id === id); if (b) bmOpenModal(b); };
      window.bmSave = async function (e) {
        e.preventDefault();
        if (document.getElementById('bm-add-target').value.trim()) bmAddDraftTarget();
        if (!bmDraftTargets.length) { showToast('Add at least one link or folder path.'); return; }
        const id = document.getElementById('bm-id').value;
        const payload = {
          title: document.getElementById('bm-title').value.trim(),
          targets: bmDraftTargets,
          target: bmDraftTargets[0].target,
          type: bmDraftTargets[0].type,
          category: document.getElementById('bm-cat').value.trim() || 'General',
          added_by: document.getElementById('bm-added-by').value.trim() || 'Team',
          tags: document.getElementById('bm-tags').value.trim(),
          description: document.getElementById('bm-desc').value.trim(),
          pinned: document.getElementById('bm-pinned').checked ? 1 : 0,
        };
        const res = await fetch(id ? `/api/bookmarks/${id}` : '/api/bookmarks', {
          method: id ? 'PUT' : 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(payload),
        });
        if (res.ok) {
          document.getElementById('bm-modal').close();
          await bmLoad();
          showToast(id ? 'Bookmark updated!' : `Saved with ${bmDraftTargets.length} target(s)!`);
        }
      };
      window.bmExportJson = function () {
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([JSON.stringify(bookmarks, null, 2)], { type: 'application/json' }));
        a.download = 'team-bookmarks.json';
        a.click();
      };

      // Import modal
      window.bmOpenImport = async function () {
        bmPreviewItems = [];
        document.getElementById('bm-preview-wrap').hidden = true;
        document.getElementById('bm-import-file').value = '';
        document.getElementById('bm-import-confirm').disabled = true;
        document.getElementById('bm-import-modal').showModal();
        const box = document.getElementById('bm-host-profiles');
        box.innerHTML = '';
        if (bmIsLocal) {
          const res = await fetch('/api/import/browser-profiles');
          if (res.ok) {
            const profs = await res.json();
            box.innerHTML = profs.map(p => `<button type="button" class="btn btn-sm" onclick="bmScanProfile('${esc(p.browser)}','${esc(p.profile)}')">Scan ${esc(p.browser_label)} (${esc(p.profile)})</button>`).join('');
          }
        }
      };
      window.bmScanProfile = async function (browser, profile) {
        const res = await fetch('/api/import/preview-browser', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ browser, profile }) });
        const d = await res.json();
        if (!res.ok) { showToast(d.error || 'Scan failed'); return; }
        bmSetPreview(d.items || []);
      };
      window.bmHandleImportFile = function (e) {
        const file = e.target.files?.[0]; if (!file) return;
        const r = new FileReader();
        r.onload = async ev => {
          const res = await fetch('/api/import/preview-file', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ content: ev.target.result, filename: file.name }) });
          const d = await res.json();
          if (res.ok) bmSetPreview(d.items || []);
          else showToast(d.error || 'Could not parse file');
        };
        r.readAsText(file);
      };
      function bmSetPreview(items) {
        bmPreviewItems = items.map((it, i) => ({ ...it, _i: i, sel: !it.already_exists }));
        document.getElementById('bm-preview-wrap').hidden = false;
        bmRenderPreview();
      }
      window.bmRenderPreview = function () {
        const q = (document.getElementById('bm-preview-q').value || '').toLowerCase();
        const rows = bmPreviewItems.filter(it => !q || (it.title + ' ' + it.target + ' ' + it.category).toLowerCase().includes(q));
        document.getElementById('bm-preview-list').innerHTML = rows.map(it => `
          <label class="preview-item">
            <input type="checkbox" ${it.sel ? 'checked' : ''} onchange="bmPreviewItems[${it._i}].sel=this.checked; bmUpdateImportBtn();" />
            <div><strong>${esc(it.title)}</strong>${it.already_exists ? ' <span class="pill">Exists</span>' : ''}<div style="font-family:var(--font-mono); font-size:0.74rem; color:var(--muted);">${esc(it.target)}</div></div>
          </label>
        `).join('');
        bmUpdateImportBtn();
      };
      window.bmToggleAllPreview = function (selNew) { bmPreviewItems.forEach(it => it.sel = selNew ? !it.already_exists : false); bmRenderPreview(); };
      window.bmUpdateImportBtn = function () {
        const c = bmPreviewItems.filter(x => x.sel).length;
        const btn = document.getElementById('bm-import-confirm');
        btn.textContent = `Approve & Add Selected (${c})`;
        btn.disabled = !c;
        document.getElementById('bm-preview-count').textContent = `${c} of ${bmPreviewItems.length} selected`;
      };
      window.bmConfirmImport = async function () {
        const chosen = bmPreviewItems.filter(x => x.sel);
        if (!chosen.length) return;
        const res = await fetch('/api/import/confirm', {
          method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ approved: true, added_by: document.getElementById('bm-import-by').value.trim() || 'Team', category_override: document.getElementById('bm-import-cat').value.trim(), items: chosen })
        });
        if (res.ok) {
          const d = await res.json();
          document.getElementById('bm-import-modal').close();
          bmLoad();
          showToast(`Imported ${d.added_count} bookmark(s)!`);
        }
      };

      // Global shortcuts for Mind Map & Diagrams (Undo/Redo/Delete/F2)
      window.addEventListener('keydown', e => {
        const inField = ['INPUT', 'TEXTAREA', 'SELECT'].includes(document.activeElement?.tagName);
        if (inField) return;
        if (ws.activeView === 'mindmap' && !mmEditId) {
          if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z' && !e.shiftKey) { e.preventDefault(); mmUndo(); }
          else if ((e.ctrlKey || e.metaKey) && (e.key.toLowerCase() === 'y' || (e.key.toLowerCase() === 'z' && e.shiftKey))) { e.preventDefault(); mmRedo(); }
          else if ((e.key === 'Delete' || e.key === 'Backspace') && document.activeElement !== document.getElementById('mm-viewport')) { e.preventDefault(); mmDeleteSelected(); }
          else if (['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key) && document.activeElement !== document.getElementById('mm-viewport')) { e.preventDefault(); mmNavigateArrow(e.key); }
        } else if (ws.activeView === 'diagrams' && !dgEditId) {
          if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z' && !e.shiftKey) { e.preventDefault(); dgUndo(); }
          else if ((e.ctrlKey || e.metaKey) && (e.key.toLowerCase() === 'y' || (e.key.toLowerCase() === 'z' && e.shiftKey))) { e.preventDefault(); dgRedo(); }
          else if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); dgRemoveSelected(); }
          else if (e.key === 'F2' && dgSelId) { e.preventDefault(); dgStartInlineEdit(); }
        }
      });

      // ===================================================================
      // MODULE 5: BATCH TRACKER (24h Clock Timeline, Delays, Issues, Volume)
      // ===================================================================
      let btFilter = 'all';

      function btToMins(hhmm) {
        if (!hhmm || !hhmm.includes(':')) return null;
        const [h, m] = hhmm.split(':').map(Number);
        return h * 60 + m;
      }
      function btFmt12(hhmm) {
        if (!hhmm || !hhmm.includes(':')) return '--:--';
        let [h, m] = hhmm.split(':').map(Number);
        const ap = h >= 12 ? 'PM' : 'AM';
        h = h % 12 || 12;
        return `${String(h).padStart(2, '0')}:${String(m).padStart(2, '0')} ${ap}`;
      }
      function btStatusPill(st) {
        const m = {
          scheduled: ['', 'Scheduled'],
          running: ['pill-blue', 'Running'],
          completed: ['pill-green', 'Completed'],
          delayed: ['pill-amber', 'Delayed'],
          issue: ['pill-red', 'Issue / Failed']
        };
        const [cls, lbl] = m[st] || ['', st];
        return `<span class="pill ${cls}">${lbl}</span>`;
      }
      function btNowPct() {
        const n = new Date();
        return (((n.getHours() * 60 + n.getMinutes()) / 1440) * 100).toFixed(2);
      }
      function btUpdateNowLine() {
        const pct = btNowPct();
        document.querySelectorAll('.bt-now-line').forEach(el => { el.style.left = `${pct}%`; });
      }
      window.btSetFilter = function (f) {
        btFilter = f;
        ['all', 'pinned', 'running', 'delayed', 'issue', 'completed'].forEach(k => {
          document.getElementById(`bt-flt-${k}`).classList.toggle('is-active', k === f);
        });
        btRender();
      };
      window.btOpenModal = function (b = null) {
        document.getElementById('bt-modal-title').textContent = b ? 'Edit Batch' : 'Add Batch';
        document.getElementById('bt-id').value = b ? b.id : '';
        document.getElementById('bt-name').value = b ? b.name : '';
        document.getElementById('bt-tz').value = b ? (b.tz || 'Local') : 'Local';
        document.getElementById('bt-start').value = b ? b.startTime : '20:00';
        document.getElementById('bt-end').value = b ? b.endTime : '22:00';
        document.getElementById('bt-actual-start').value = b ? (b.actualStart || '') : '';
        document.getElementById('bt-actual-end').value = b ? (b.actualEnd || '') : '';
        document.getElementById('bt-delay').value = b ? (b.delayMins || 0) : 0;
        document.getElementById('bt-status').value = b ? (b.status || 'scheduled') : 'scheduled';
        document.getElementById('bt-owner').value = b ? (b.owner || '') : '';
        document.getElementById('bt-requests').value = b ? (b.requests || 0) : 0;
        document.getElementById('bt-portfolios').value = b ? (b.portfolios || 0) : 0;
        document.getElementById('bt-trades').value = b ? (b.trades || 0) : 0;
        document.getElementById('bt-issue').value = b ? (b.issues || '') : '';
        document.getElementById('bt-pinned').checked = b ? !!b.pinned : false;
        document.getElementById('bt-modal').showModal();
      };
      window.btEdit = function (id) {
        const b = (ws.batches || []).find(x => x.id === id);
        if (b) btOpenModal(b);
      };
      window.btSave = function (e) {
        e.preventDefault();
        if (!Array.isArray(ws.batches)) ws.batches = [];
        const id = document.getElementById('bt-id').value || uid('bt');
        const startTime = document.getElementById('bt-start').value;
        const endTime = document.getElementById('bt-end').value;
        const actualEnd = document.getElementById('bt-actual-end').value;
        let delayMins = Math.max(0, Number(document.getElementById('bt-delay').value) || 0);
        // Auto-calc delay if actual end provided and delay was left 0
        if (!delayMins && actualEnd && endTime) {
          const d = btToMins(actualEnd) - btToMins(endTime);
          if (d > 0) delayMins = d;
        }
        const status = document.getElementById('bt-status').value;
        const obj = {
          id,
          name: document.getElementById('bt-name').value.trim(),
          tz: document.getElementById('bt-tz').value,
          startTime,
          endTime,
          actualStart: document.getElementById('bt-actual-start').value,
          actualEnd,
          delayMins,
          status: delayMins > 0 && status === 'completed' ? 'delayed' : status,
          owner: document.getElementById('bt-owner').value.trim(),
          requests: Math.max(0, Number(document.getElementById('bt-requests').value) || 0),
          portfolios: Math.max(0, Number(document.getElementById('bt-portfolios').value) || 0),
          trades: Math.max(0, Number(document.getElementById('bt-trades').value) || 0),
          issues: document.getElementById('bt-issue').value.trim(),
          pinned: document.getElementById('bt-pinned').checked
        };
        const idx = ws.batches.findIndex(x => x.id === id);
        if (idx >= 0) ws.batches[idx] = obj;
        else ws.batches.unshift(obj);
        document.getElementById('bt-modal').close();
        saveWs();
        btRender();
        updateNavCounts();
        showToast(`Batch "${obj.name}" saved!`);
      };
      window.btQuickStatus = function (id, status) {
        const b = (ws.batches || []).find(x => x.id === id);
        if (!b) return;
        const now = new Date();
        const hhmm = `${String(now.getHours()).padStart(2, '0')}:${String(now.getMinutes()).padStart(2, '0')}`;
        b.status = status;
        if (status === 'running' && !b.actualStart) b.actualStart = hhmm;
        if (status === 'completed') b.actualEnd = hhmm;
        saveWs(); btRender();
      };
      window.btTogglePin = function (id) {
        const b = (ws.batches || []).find(x => x.id === id);
        if (!b) return;
        b.pinned = !b.pinned;
        saveWs(); btRender();
      };
      window.btDelete = function (id) {
        if (!confirm('Delete this batch?')) return;
        ws.batches = (ws.batches || []).filter(x => x.id !== id);
        saveWs(); btRender(); updateNavCounts();
      };
      window.btLoadSample = function () {
        if (!Array.isArray(ws.batches)) ws.batches = [];
        const samples = [
          { id: uid('bt'), name: 'Pre-Market Positions', tz: 'Asia/Kolkata', startTime: '07:00', endTime: '08:15', actualStart: '07:02', actualEnd: '08:10', delayMins: 0, status: 'completed', owner: 'Ops', requests: 420, portfolios: 185, trades: 12450, issues: '', pinned: true },
          { id: uid('bt'), name: 'Intraday Risk Calc', tz: 'Asia/Kolkata', startTime: '09:00', endTime: '11:30', actualStart: '09:05', actualEnd: '', delayMins: 15, status: 'delayed', owner: 'Risk Eng', requests: 1850, portfolios: 310, trades: 48200, issues: 'Delayed 15m waiting on market data snapshot.', pinned: true },
          { id: uid('bt'), name: 'Margin & VaR Batch', tz: 'Europe/London', startTime: '18:00', endTime: '20:30', actualStart: '', actualEnd: '', delayMins: 0, status: 'issue', owner: 'Quant Risk', requests: 960, portfolios: 240, trades: 31900, issues: 'Retry needed: node-3 timeout on 2 portfolios.', pinned: false },
          { id: uid('bt'), name: 'EOD Settlement Export', tz: 'Asia/Kolkata', startTime: '22:00', endTime: '23:45', actualStart: '', actualEnd: '', delayMins: 0, status: 'scheduled', owner: 'Settlement', requests: 300, portfolios: 185, trades: 55100, issues: '', pinned: false }
        ];
        ws.batches.push(...samples);
        saveWs(); btRender(); updateNavCounts();
        showToast('Sample batches added!');
      };
      window.btExportCsv = function () {
        const rows = ['Name,Pinned,TimeZone,Start,End,ActualStart,ActualEnd,DelayMins,Status,Requests,Portfolios,Trades,Owner,Issues'];
        for (const b of (ws.batches || [])) {
          rows.push([
            `"${(b.name || '').replace(/"/g, '""')}"`, b.pinned ? 'Yes' : 'No', b.tz || 'Local',
            btFmt12(b.startTime), btFmt12(b.endTime), btFmt12(b.actualStart), btFmt12(b.actualEnd),
            b.delayMins || 0, b.status, b.requests || 0, b.portfolios || 0, b.trades || 0,
            `"${(b.owner || '').replace(/"/g, '""')}"`, `"${(b.issues || '').replace(/"/g, '""')}"`
          ].join(','));
        }
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([rows.join('\n')], { type: 'text/csv' }));
        a.download = `batches-${todayStr()}.csv`;
        a.click();
      };
      window.btRender = function () {
        const all = Array.isArray(ws.batches) ? ws.batches : [];
        document.getElementById('bt-kpi-total').textContent = all.length;
        document.getElementById('bt-kpi-running').textContent = all.filter(b => b.status === 'running').length;
        document.getElementById('bt-kpi-done').textContent = all.filter(b => b.status === 'completed').length;
        document.getElementById('bt-kpi-delayed').textContent = all.filter(b => b.status === 'delayed' || (b.delayMins || 0) > 0).length;
        document.getElementById('bt-kpi-issues').textContent = all.filter(b => b.status === 'issue' || (b.issues || '').trim()).length;
        const totReq = all.reduce((s, b) => s + (b.requests || 0), 0);
        const totTrd = all.reduce((s, b) => s + (b.trades || 0), 0);
        document.getElementById('bt-kpi-vol').textContent = `${totReq.toLocaleString()} / ${totTrd.toLocaleString()}`;

        const q = (document.getElementById('bt-search').value || '').trim().toLowerCase();
        const filtered = all.filter(b => {
          if (btFilter === 'pinned' && !b.pinned) return false;
          if (btFilter === 'running' && b.status !== 'running') return false;
          if (btFilter === 'delayed' && b.status !== 'delayed' && !(b.delayMins > 0)) return false;
          if (btFilter === 'issue' && b.status !== 'issue' && !(b.issues || '').trim()) return false;
          if (btFilter === 'completed' && b.status !== 'completed') return false;
          if (q && ![b.name, b.owner, b.issues, b.tz].join(' ').toLowerCase().includes(q)) return false;
          return true;
        }).sort((a, b) => (b.pinned ? 1 : 0) - (a.pinned ? 1 : 0) || (btToMins(a.startTime) || 0) - (btToMins(b.startTime) || 0));

        // 24h timeline rendering
        const nowPct = btNowPct();
        const tl = document.getElementById('bt-timeline');
        if (!filtered.length) {
          tl.innerHTML = `<div style="font-size:0.8rem; color:var(--muted); padding:8px 0;">No batches to plot. Click <strong>+ Add Batch</strong> or <strong>Load Samples</strong>.</div>`;
        } else {
          let html = `<div class="bt-axis"><span>Batch</span><div class="bt-axis-ticks"><span>12 AM</span><span>3 AM</span><span>6 AM</span><span>9 AM</span><span>12 PM</span><span>3 PM</span><span>6 PM</span><span>9 PM</span><span>12 AM</span></div></div>`;
          for (const b of filtered) {
            const sm = btToMins(b.startTime) ?? 0;
            const em = btToMins(b.endTime) ?? (sm + 60);
            const tip = `${b.name}: ${btFmt12(b.startTime)}–${btFmt12(b.endTime)} (${b.status}) | Req:${b.requests || 0} Pf:${b.portfolios || 0} Trd:${b.trades || 0}`;
            let bars = '';
            if (em >= sm) {
              const l = (sm / 1440) * 100, w = Math.max(2, ((em - sm) / 1440) * 100);
              bars = `<div class="bt-bar bt-bar-${esc(b.status)}" style="left:${l.toFixed(2)}%; width:${w.toFixed(2)}%;" title="${esc(tip)}" onclick="btEdit('${b.id}')">${btFmt12(b.startTime)}–${btFmt12(b.endTime)}</div>`;
            } else {
              // Overnight wrap-around
              const l1 = (sm / 1440) * 100, w1 = Math.max(1.5, ((1440 - sm) / 1440) * 100);
              const w2 = Math.max(1.5, (em / 1440) * 100);
              bars = `<div class="bt-bar bt-bar-${esc(b.status)}" style="left:${l1.toFixed(2)}%; width:${w1.toFixed(2)}%;" title="${esc(tip)}" onclick="btEdit('${b.id}')">${btFmt12(b.startTime)}→</div>`
                   + `<div class="bt-bar bt-bar-${esc(b.status)}" style="left:0%; width:${w2.toFixed(2)}%;" title="${esc(tip)}" onclick="btEdit('${b.id}')">→${btFmt12(b.endTime)}</div>`;
            }
            html += `<div class="bt-track-row"><span class="bt-track-name" title="${esc(b.name)}">${b.pinned ? '📌 ' : ''}${esc(b.name)}</span><div class="bt-track-bar-bg">${bars}<div class="bt-now-line" style="left:${nowPct}%;"></div></div></div>`;
          }
          tl.innerHTML = html;
        }

        // Batch cards list
        const list = document.getElementById('bt-list');
        if (!filtered.length) {
          list.innerHTML = `<div class="empty-box">No batches match this filter.</div>`;
          return;
        }
        list.innerHTML = filtered.map(b => `
          <div class="bt-card st-${esc(b.status)}${b.pinned ? ' bt-card-pinned' : ''}">
            <div class="bt-card-head">
              <div style="display:flex; align-items:center; gap:7px; flex-wrap:wrap;">
                <strong>${b.pinned ? '📌 ' : ''}${esc(b.name)}</strong>
                ${btStatusPill(b.status)}
                <span class="pill" style="font-family:var(--font-mono);">⏰ ${btFmt12(b.startTime)} → ${btFmt12(b.endTime)} (${esc(b.tz || 'Local')})</span>
                ${b.delayMins > 0 ? `<span class="pill pill-amber">+${b.delayMins}m delay</span>` : ''}
                ${b.owner ? `<span class="pill">${esc(b.owner)}</span>` : ''}
              </div>
              <div style="display:flex; gap:4px; flex-wrap:wrap;">
                <button type="button" class="btn btn-xs" onclick="btQuickStatus('${b.id}','running')">Start</button>
                <button type="button" class="btn btn-xs btn-success" onclick="btQuickStatus('${b.id}','completed')">Done</button>
                <button type="button" class="btn btn-xs" onclick="btQuickStatus('${b.id}','delayed')">Delay</button>
                <button type="button" class="btn btn-xs" onclick="btQuickStatus('${b.id}','issue')">Issue</button>
                <button type="button" class="btn btn-xs" onclick="btTogglePin('${b.id}')">${b.pinned ? 'Unpin' : 'Pin'}</button>
                <button type="button" class="btn btn-xs" onclick="btEdit('${b.id}')">Edit</button>
                <button type="button" class="btn btn-xs btn-danger" onclick="btDelete('${b.id}')">Del</button>
              </div>
            </div>
            <div class="bt-metrics">
              <span class="pill pill-blue">Requests: ${(b.requests || 0).toLocaleString()}</span>
              <span class="pill pill-purple">Portfolios: ${(b.portfolios || 0).toLocaleString()}</span>
              <span class="pill pill-green">Trades: ${(b.trades || 0).toLocaleString()}</span>
              ${b.actualStart ? `<span style="color:var(--muted);">Actual Start: ${btFmt12(b.actualStart)}</span>` : ''}
              ${b.actualEnd ? `<span style="color:var(--muted);">Actual End: ${btFmt12(b.actualEnd)}</span>` : ''}
            </div>
            ${b.issues ? `<div class="bt-issue-box"><strong>Issue / Delay Info:</strong> ${esc(b.issues)}</div>` : ''}
          </div>
        `).join('');
      };

      // ===================================================================
      // Prompt Library (SQLite-synced, variables, tags, usage tracking)
      // ===================================================================
      let prActiveTag = '';
      let prFillPromptId = null;

      function prExtractVars(text) {
        const found = [];
        const re = /\{\{\s*([a-zA-Z0-9_ .-]+?)\s*\}\}/g;
        let m;
        while ((m = re.exec(String(text || ''))) !== null) {
          const name = m[1].trim();
          if (name && !found.includes(name)) found.push(name);
        }
        return found;
      }

      function prStarterPrompts() {
        const now = Date.now();
        return [
          {
            id: uid('pr'),
            title: 'Architecture & Trade-off Review',
            category: 'Architecture',
            model: 'Gemini',
            tags: ['architecture', 'review', 'design'],
            body: 'Act as a Principal Engineer. Review {{system_or_component}} for:\n1. Latency & scalability bottlenecks\n2. Single points of failure & operational risks\n3. Simpler alternatives with clear trade-offs\n4. Top 3 concrete changes ranked by impact\n\nConstraints: {{constraints}}',
            notes: 'Attach a diagram export (.mmd) or design doc for sharper feedback.',
            pinned: true,
            usedCount: 0,
            createdAt: now,
            updatedAt: now
          },
          {
            id: uid('pr'),
            title: 'Deep Research Brief',
            category: 'Research',
            model: 'Gemini',
            tags: ['research', 'analysis'],
            body: 'Research {{topic}} thoroughly and produce a crisp brief with:\n- Executive summary (3 bullets)\n- Key numbers, benchmarks, or verified facts\n- Main risks, counter-arguments, and open questions\n- Actionable next steps tailored to {{goal}}',
            notes: 'Works well right after brainstorming in Mind Map.',
            pinned: false,
            usedCount: 0,
            createdAt: now - 1000,
            updatedAt: now - 1000
          },
          {
            id: uid('pr'),
            title: 'Code Review & Refactor Plan',
            category: 'Coding',
            model: 'Any',
            tags: ['coding', 'refactor', 'bugs'],
            body: 'Review the following {{language}} code for bugs, edge cases, readability, and performance issues. Suggest the minimal safest refactor first, and explain why each change matters:\n\n{{code}}',
            notes: 'Paste a focused function or module instead of an entire repo.',
            pinned: false,
            usedCount: 0,
            createdAt: now - 2000,
            updatedAt: now - 2000
          }
        ];
      }

      window.prLoadStarters = function () {
        if (!Array.isArray(ws.prompts)) ws.prompts = [];
        const existingTitles = new Set(ws.prompts.map(p => String(p.title || '').toLowerCase()));
        const added = prStarterPrompts().filter(p => !existingTitles.has(p.title.toLowerCase()));
        if (!added.length) { showToast('Starter prompts are already in your library.'); return; }
        ws.prompts = [...added, ...ws.prompts];
        updateNavCounts();
        prRender();
        saveWs();
        showToast(`Added ${added.length} starter prompt${added.length > 1 ? 's' : ''}`);
      };

      window.prUpdateVarHint = function () {
        const body = document.getElementById('pr-body')?.value || '';
        const vars = prExtractVars(body);
        const hint = document.getElementById('pr-var-hint');
        if (!hint) return;
        hint.textContent = vars.length ? `Detected variables: ${vars.map(v => '{{' + v + '}}').join(', ')}` : 'Tip: wrap reusable placeholders in {{double_braces}} for quick-fill.';
      };

      window.prOpenModal = function (id) {
        const p = id ? (ws.prompts || []).find(x => x.id === id) : null;
        document.getElementById('pr-edit-title').textContent = p ? 'Edit Prompt' : 'New Prompt';
        document.getElementById('pr-id').value = p ? p.id : '';
        document.getElementById('pr-title').value = p ? (p.title || '') : '';
        document.getElementById('pr-cat').value = p ? (p.category || 'General') : 'General';
        document.getElementById('pr-model').value = p ? (p.model || 'Any') : 'Gemini';
        document.getElementById('pr-tags').value = p ? (p.tags || []).join(', ') : '';
        document.getElementById('pr-body').value = p ? (p.body || '') : '';
        document.getElementById('pr-notes').value = p ? (p.notes || '') : '';
        document.getElementById('pr-pinned').checked = !!(p && p.pinned);
        prUpdateVarHint();
        document.getElementById('pr-edit-modal').showModal();
      };

      window.prSave = function (e) {
        e.preventDefault();
        if (!Array.isArray(ws.prompts)) ws.prompts = [];
        const id = document.getElementById('pr-id').value;
        const title = document.getElementById('pr-title').value.trim();
        const body = document.getElementById('pr-body').value.trim();
        if (!title || !body) return;
        const category = document.getElementById('pr-cat').value.trim() || 'General';
        const model = document.getElementById('pr-model').value || 'Any';
        const tags = document.getElementById('pr-tags').value
          .split(',')
          .map(s => s.trim().toLowerCase().replace(/^#+/, ''))
          .filter(Boolean);
        const notes = document.getElementById('pr-notes').value.trim();
        const pinned = document.getElementById('pr-pinned').checked;
        const now = Date.now();
        if (id) {
          const existing = ws.prompts.find(x => x.id === id);
          if (existing) {
            existing.title = title;
            existing.category = category;
            existing.model = model;
            existing.tags = Array.from(new Set(tags));
            existing.body = body;
            existing.notes = notes;
            existing.pinned = pinned;
            existing.updatedAt = now;
          }
          showToast('Prompt updated');
        } else {
          ws.prompts.unshift({
            id: uid('pr'),
            title, category, model,
            tags: Array.from(new Set(tags)),
            body, notes, pinned,
            usedCount: 0,
            createdAt: now,
            updatedAt: now
          });
          showToast('Prompt saved to library');
        }
        document.getElementById('pr-edit-modal').close();
        updateNavCounts();
        prRender();
        saveWs();
      };

      window.prTogglePin = function (id) {
        const p = (ws.prompts || []).find(x => x.id === id);
        if (!p) return;
        p.pinned = !p.pinned;
        p.updatedAt = Date.now();
        prRender();
        saveWs();
      };

      window.prDuplicate = function (id) {
        const p = (ws.prompts || []).find(x => x.id === id);
        if (!p) return;
        const now = Date.now();
        ws.prompts.unshift({
          ...p,
          id: uid('pr'),
          title: `${p.title} (Copy)`,
          tags: [...(p.tags || [])],
          pinned: false,
          usedCount: 0,
          createdAt: now,
          updatedAt: now
        });
        updateNavCounts();
        prRender();
        saveWs();
        showToast('Prompt duplicated');
      };

      window.prDelete = function (id) {
        const p = (ws.prompts || []).find(x => x.id === id);
        if (!p || !confirm(`Delete prompt "${p.title}"?`)) return;
        ws.prompts = (ws.prompts || []).filter(x => x.id !== id);
        updateNavCounts();
        prRender();
        saveWs();
        showToast('Prompt deleted');
      };

      function prRecordUse(p) {
        p.usedCount = (p.usedCount || 0) + 1;
        p.lastUsedAt = Date.now();
        saveWs();
        prRender();
      }

      window.prCopyPrompt = function (id) {
        const p = (ws.prompts || []).find(x => x.id === id);
        if (!p) return;
        const vars = prExtractVars(p.body);
        if (vars.length) {
          prOpenFill(id);
          return;
        }
        navigator.clipboard.writeText(p.body).then(() => {
          prRecordUse(p);
          showToast('Prompt copied!');
        }).catch(() => showToast('Copy failed — open Edit to copy manually.'));
      };

      window.prOpenFill = function (id) {
        const p = (ws.prompts || []).find(x => x.id === id);
        if (!p) return;
        prFillPromptId = id;
        const vars = prExtractVars(p.body);
        document.getElementById('pr-fill-title').textContent = p.title;
        const wrap = document.getElementById('pr-fill-inputs');
        wrap.innerHTML = vars.map((v, idx) => `
          <div class="field">
            <label class="field-label" for="pr-fv-${idx}">${esc(v)}</label>
            <input id="pr-fv-${idx}" data-var="${esc(v)}" class="input" placeholder="Enter ${esc(v)}…" oninput="prUpdateFillPreview()" />
          </div>
        `).join('');
        prUpdateFillPreview();
        document.getElementById('pr-fill-modal').showModal();
      };

      window.prUpdateFillPreview = function () {
        const p = (ws.prompts || []).find(x => x.id === prFillPromptId);
        if (!p) return;
        let text = p.body;
        document.querySelectorAll('#pr-fill-inputs input[data-var]').forEach(inp => {
          const vName = inp.getAttribute('data-var');
          const val = inp.value;
          if (!val) return;
          const escRe = vName.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
          text = text.replace(new RegExp(`\\{\\{\\s*${escRe}\\s*\\}\\}`, 'g'), val);
        });
        document.getElementById('pr-fill-preview').value = text;
      };

      window.prCopyFilled = function () {
        const p = (ws.prompts || []).find(x => x.id === prFillPromptId);
        const text = document.getElementById('pr-fill-preview').value;
        navigator.clipboard.writeText(text).then(() => {
          if (p) prRecordUse(p);
          showToast('Filled prompt copied!');
        }).catch(() => showToast('Could not copy automatically.'));
      };

      window.prSelectTag = function (tag) {
        prActiveTag = prActiveTag === tag ? '' : tag;
        prRender();
      };

      window.prExportJson = function () {
        const payload = JSON.stringify({ exportedAt: new Date().toISOString(), prompts: ws.prompts || [] }, null, 2);
        const a = document.createElement('a');
        a.href = URL.createObjectURL(new Blob([payload], { type: 'application/json' }));
        a.download = `task-studio-prompts-${todayStr()}.json`;
        a.click();
        showToast('Exported prompt library JSON');
      };

      window.prImportJson = function (input) {
        const file = input.files?.[0];
        if (!file) return;
        const reader = new FileReader();
        reader.onload = () => {
          try {
            const parsed = JSON.parse(String(reader.result || '{}'));
            const list = Array.isArray(parsed) ? parsed : (Array.isArray(parsed.prompts) ? parsed.prompts : []);
            if (!list.length) { showToast('No prompts found in JSON file.'); return; }
            if (!Array.isArray(ws.prompts)) ws.prompts = [];
            const now = Date.now();
            let added = 0;
            for (const item of list) {
              if (!item || !item.title || !item.body) continue;
              ws.prompts.unshift({
                id: uid('pr'),
                title: String(item.title),
                category: String(item.category || 'General'),
                model: String(item.model || 'Any'),
                tags: Array.isArray(item.tags) ? item.tags.map(s => String(s).toLowerCase()).filter(Boolean) : [],
                body: String(item.body),
                notes: String(item.notes || ''),
                pinned: !!item.pinned,
                usedCount: Number(item.usedCount || 0),
                createdAt: now,
                updatedAt: now
              });
              added++;
            }
            updateNavCounts();
            prRender();
            saveWs();
            showToast(`Imported ${added} prompt${added !== 1 ? 's' : ''}`);
          } catch (_) {
            showToast('Invalid JSON file.');
          }
          input.value = '';
        };
        reader.readAsText(file);
      };

      window.mmSaveAiPromptToLibrary = function () {
        const text = (document.getElementById('mm-ai-output')?.value || '').trim();
        if (!text) { showToast('Generate a prompt first.'); return; }
        const scope = document.getElementById('mm-ai-scope')?.value === 'branch' ? 'Branch' : 'Map';
        const mode = document.getElementById('mm-ai-mode')?.value || 'research';
        const rootTitle = ws.map?.nodes?.[ws.map?.rootId]?.title || 'Mind Map';
        if (!Array.isArray(ws.prompts)) ws.prompts = [];
        const now = Date.now();
        ws.prompts.unshift({
          id: uid('pr'),
          title: `${rootTitle} (${scope} · ${mode})`,
          category: 'Research',
          model: 'Gemini',
          tags: ['mindmap', mode],
          body: text,
          notes: 'Saved from Mind Map AI Prompt Builder.',
          pinned: false,
          usedCount: 0,
          createdAt: now,
          updatedAt: now
        });
        updateNavCounts();
        saveWs();
        showToast('Saved to Prompt Library!');
      };

      window.prRender = function () {
        const grid = document.getElementById('pr-grid');
        if (!grid) return;
        if (!Array.isArray(ws.prompts)) ws.prompts = [];

        // Refresh Category dropdown dynamically
        const catSel = document.getElementById('pr-flt-cat');
        if (catSel) {
          const prevCat = catSel.value;
          const cats = Array.from(new Set(ws.prompts.map(p => p.category || 'General'))).sort((a, b) => a.localeCompare(b));
          catSel.innerHTML = `<option value="">All Categories</option>` + cats.map(c => `<option value="${esc(c)}">${esc(c)}</option>`).join('');
          if (cats.includes(prevCat)) catSel.value = prevCat;
        }

        // Dynamic Tag chip bar
        const tagBar = document.getElementById('pr-tag-bar');
        if (tagBar) {
          const tagCounts = new Map();
          for (const p of ws.prompts) {
            for (const tg of (p.tags || [])) {
              tagCounts.set(tg, (tagCounts.get(tg) || 0) + 1);
            }
          }
          const tags = Array.from(tagCounts.entries()).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0])).slice(0, 20);
          tagBar.innerHTML = tags.length
            ? `<span style="font-size:0.72rem; color:var(--muted); font-weight:600;">Tags:</span>` +
              tags.map(([tg, cnt]) => `<button type="button" class="pr-tag-chip${prActiveTag === tg ? ' is-active' : ''}" onclick="prSelectTag('${esc(tg)}')">#${esc(tg)} (${cnt})</button>`).join('') +
              (prActiveTag ? `<button type="button" class="btn btn-xs" onclick="prSelectTag('')">Clear</button>` : '')
            : '';
        }

        const q = (document.getElementById('pr-search')?.value || '').trim().toLowerCase();
        const catF = document.getElementById('pr-flt-cat')?.value || '';
        const modelF = document.getElementById('pr-flt-model')?.value || '';
        const sortBy = document.getElementById('pr-sort')?.value || 'recent';
        const pinnedOnly = !!document.getElementById('pr-flt-pinned')?.checked;

        let list = ws.prompts.filter(p => {
          if (pinnedOnly && !p.pinned) return false;
          if (catF && (p.category || 'General') !== catF) return false;
          if (modelF && (p.model || 'Any') !== modelF) return false;
          if (prActiveTag && !(p.tags || []).includes(prActiveTag)) return false;
          if (q) {
            const hay = `${p.title || ''} ${p.body || ''} ${p.category || ''} ${p.model || ''} ${p.notes || ''} ${(p.tags || []).join(' ')}`.toLowerCase();
            if (!hay.includes(q)) return false;
          }
          return true;
        });

        list.sort((a, b) => {
          if (sortBy === 'used') return (b.usedCount || 0) - (a.usedCount || 0) || (b.updatedAt || 0) - (a.updatedAt || 0);
          if (sortBy === 'title') return String(a.title || '').localeCompare(String(b.title || ''));
          if (!!a.pinned !== !!b.pinned) return a.pinned ? -1 : 1;
          return (b.updatedAt || b.createdAt || 0) - (a.updatedAt || a.createdAt || 0);
        });

        if (!list.length) {
          grid.innerHTML = ws.prompts.length
            ? `<div class="empty-box" style="grid-column:1/-1;">No prompts match your filters.</div>`
            : `<div class="empty-box" style="grid-column:1/-1;">Your Prompt Library is empty. Click <strong>+ New Prompt</strong> or <strong>Load Starters</strong> to get going.</div>`;
          return;
        }

        grid.innerHTML = list.map(p => {
          const vars = prExtractVars(p.body);
          return `
            <div class="pr-card${p.pinned ? ' is-pinned' : ''}">
              <div class="pr-card-head">
                <div class="pr-card-title">${esc(p.title)}</div>
                <button type="button" class="pr-pin-btn${p.pinned ? ' is-pinned' : ''}" onclick="prTogglePin('${p.id}')" title="${p.pinned ? 'Unpin' : 'Pin to top'}">${p.pinned ? '★' : '☆'}</button>
              </div>
              <div class="pr-meta">
                <span class="pill pill-blue">${esc(p.category || 'General')}</span>
                <span class="pill">${esc(p.model || 'Any')}</span>
                ${vars.length ? `<span class="pill pill-amber">${vars.length} var${vars.length > 1 ? 's' : ''}</span>` : ''}
              </div>
              <pre class="pr-preview">${esc(p.body)}</pre>
              ${p.notes ? `<div class="pr-notes">${esc(p.notes)}</div>` : ''}
              ${(p.tags && p.tags.length) ? `<div class="pr-tags">${p.tags.map(tg => `<span class="pr-tag" onclick="prSelectTag('${esc(tg)}')">#${esc(tg)}</span>`).join('')}</div>` : ''}
              <div class="pr-card-foot">
                <span class="pr-used">Used ${p.usedCount || 0}×</span>
                <div style="display:flex; flex-wrap:wrap; gap:4px;">
                  <button type="button" class="btn btn-xs btn-primary" onclick="prCopyPrompt('${p.id}')">${vars.length ? 'Fill & Copy' : 'Copy'}</button>
                  <button type="button" class="btn btn-xs" onclick="prOpenModal('${p.id}')">Edit</button>
                  <button type="button" class="btn btn-xs" onclick="prDuplicate('${p.id}')">Dup</button>
                  <button type="button" class="btn btn-xs btn-danger" onclick="prDelete('${p.id}')">Del</button>
                </div>
              </div>
            </div>`;
        }).join('');
      };

      // ===================================================================
      // Stock Inflection & Catalyst Tracker (dedicated catalysts.db)
      // ===================================================================
      let catData = [];

      window.catLoad = async function () {
        try {
          const res = await fetch('/api/catalysts', { cache: 'no-store' });
          if (!res.ok) return;
          const out = await res.json();
          catData = Array.isArray(out.companies) ? out.companies : [];
          updateNavCounts();
          catRender();
        } catch (_) {}
      };

      const CAT_SC_WEIGHTS = { growth: 0.25, margin: 0.20, balance: 0.15, exec: 0.25, val: 0.15 };
      function catReadScorecard() {
        return {
          growth: Number(document.getElementById('cat-sc-growth')?.value || 80),
          margin: Number(document.getElementById('cat-sc-margin')?.value || 80),
          balance: Number(document.getElementById('cat-sc-balance')?.value || 80),
          exec: Number(document.getElementById('cat-sc-exec')?.value || 80),
          val: Number(document.getElementById('cat-sc-val')?.value || 80),
        };
      }
      function catComputeScorecard(sc) {
        return Math.round(
          sc.growth * CAT_SC_WEIGHTS.growth +
          sc.margin * CAT_SC_WEIGHTS.margin +
          sc.balance * CAT_SC_WEIGHTS.balance +
          sc.exec * CAT_SC_WEIGHTS.exec +
          sc.val * CAT_SC_WEIGHTS.val
        );
      }
      window.catRecalcScorecard = function () {
        const sc = catReadScorecard();
        Object.entries(sc).forEach(([k, v]) => {
          const el = document.getElementById(`cat-sc-${k}-v`);
          if (el) el.textContent = String(v);
        });
        const total = catComputeScorecard(sc);
        const totEl = document.getElementById('cat-sc-total');
        if (totEl) totEl.textContent = `${total} / 100`;
        const scoreInput = document.getElementById('cat-co-score');
        if (scoreInput) scoreInput.value = String(total);
      };
      window.catApplyScorecardToScore = function () {
        catRecalcScorecard();
        showToast('Weighted thesis score applied!');
      };

      window.catOpenCompanyModal = function (id) {
        const c = id ? catData.find(x => x.id === id) : null;
        document.getElementById('cat-co-modal-title').textContent = c ? `Edit ${c.name}` : 'Add Company';
        document.getElementById('cat-co-id').value = c ? String(c.id) : '';
        document.getElementById('cat-co-name').value = c ? c.name : '';
        document.getElementById('cat-co-ticker').value = c ? (c.ticker || '') : '';
        document.getElementById('cat-co-sector').value = c ? (c.sector || '') : '';
        const baseScore = c ? Number(c.score || 0) : 80;
        document.getElementById('cat-co-score').value = String(baseScore);
        document.getElementById('cat-co-conv').value = c ? (c.conviction || 'High') : 'High';
        document.getElementById('cat-co-status').value = c ? (c.status || 'On Track') : 'On Track';
        document.getElementById('cat-co-dated').value = c ? (c.dated_catalysts || '') : '';
        document.getElementById('cat-co-cap').value = c ? (c.capacity_drivers || '') : '';
        const sc = (c && c.scorecard && typeof c.scorecard === 'object') ? c.scorecard : {};
        ['growth', 'margin', 'balance', 'exec', 'val'].forEach(k => {
          const val = Number.isFinite(Number(sc[k])) ? Number(sc[k]) : baseScore;
          const inp = document.getElementById(`cat-sc-${k}`);
          if (inp) inp.value = String(Math.max(0, Math.min(100, val)));
          const lbl = document.getElementById(`cat-sc-${k}-v`);
          if (lbl) lbl.textContent = String(Math.max(0, Math.min(100, val)));
        });
        const totEl = document.getElementById('cat-sc-total');
        if (totEl) totEl.textContent = `${catComputeScorecard(catReadScorecard())} / 100`;
        document.getElementById('cat-company-modal').showModal();
      };

      window.catSaveCompany = async function (e) {
        e.preventDefault();
        const id = document.getElementById('cat-co-id').value;
        const payload = {
          name: document.getElementById('cat-co-name').value.trim(),
          ticker: document.getElementById('cat-co-ticker').value.trim(),
          sector: document.getElementById('cat-co-sector').value.trim(),
          score: Number(document.getElementById('cat-co-score').value || 0),
          conviction: document.getElementById('cat-co-conv').value,
          status: document.getElementById('cat-co-status').value,
          dated_catalysts: document.getElementById('cat-co-dated').value.trim(),
          capacity_drivers: document.getElementById('cat-co-cap').value.trim(),
          scorecard: catReadScorecard(),
        };
        const url = id ? `/api/catalysts/companies/${id}` : '/api/catalysts/companies';
        const res = await fetch(url, {
          method: id ? 'PUT' : 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(payload),
        });
        if (!res.ok) { showToast('Could not save company'); return; }
        document.getElementById('cat-company-modal').close();
        await catLoad();
        showToast(id ? 'Company updated' : 'Company added to catalysts.db');
      };

      window.catDeleteCompany = async function (id) {
        const c = catData.find(x => x.id === id);
        if (!c || !confirm(`Delete "${c.name}" and all its checkpoints & updates?`)) return;
        const res = await fetch(`/api/catalysts/companies/${id}`, { method: 'DELETE' });
        if (res.ok) { await catLoad(); showToast('Company removed'); }
      };

      window.catOpenItemModal = function (companyId) {
        document.getElementById('cat-it-co-id').value = String(companyId);
        document.getElementById('cat-it-qtr').value = 'Q3 FY27';
        document.getElementById('cat-it-title').value = '';
        document.getElementById('cat-it-target').value = '';
        document.getElementById('cat-it-due').value = '';
        document.getElementById('cat-item-modal').showModal();
      };

      window.catSaveItem = async function (e) {
        e.preventDefault();
        const payload = {
          company_id: Number(document.getElementById('cat-it-co-id').value),
          target_quarter: document.getElementById('cat-it-qtr').value.trim(),
          category: document.getElementById('cat-it-cat').value,
          title: document.getElementById('cat-it-title').value.trim(),
          target_metric: document.getElementById('cat-it-target').value.trim(),
          due_date: document.getElementById('cat-it-due').value,
          status: 'Pending',
        };
        const res = await fetch('/api/catalysts/items', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(payload),
        });
        if (!res.ok) { showToast('Could not add checkpoint'); return; }
        document.getElementById('cat-item-modal').close();
        await catLoad();
        showToast('Checkpoint added');
      };

      window.catUpdateItem = async function (itemId, patch) {
        const res = await fetch(`/api/catalysts/items/${itemId}`, {
          method: 'PUT',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(patch),
        });
        if (res.ok) { await catLoad(); }
      };

      window.catDeleteItem = async function (itemId) {
        if (!confirm('Delete this checkpoint?')) return;
        const res = await fetch(`/api/catalysts/items/${itemId}`, { method: 'DELETE' });
        if (res.ok) { await catLoad(); }
      };

      window.catOpenUpdateModal = function (companyId) {
        document.getElementById('cat-up-co-id').value = String(companyId);
        document.getElementById('cat-up-qtr').value = 'Q3 FY27';
        document.getElementById('cat-up-date').value = todayStr();
        document.getElementById('cat-up-verdict').value = 'On Track';
        document.getElementById('cat-up-summary').value = '';
        document.getElementById('cat-update-modal').showModal();
      };

      window.catSaveUpdate = async function (e) {
        e.preventDefault();
        const payload = {
          company_id: Number(document.getElementById('cat-up-co-id').value),
          quarter: document.getElementById('cat-up-qtr').value.trim(),
          entry_date: document.getElementById('cat-up-date').value || todayStr(),
          verdict: document.getElementById('cat-up-verdict').value,
          summary: document.getElementById('cat-up-summary').value.trim(),
        };
        const res = await fetch('/api/catalysts/updates', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(payload),
        });
        if (!res.ok) { showToast('Could not save update'); return; }
        document.getElementById('cat-update-modal').close();
        await catLoad();
        showToast('Quarterly update logged');
      };

      window.catDeleteUpdate = async function (updateId) {
        if (!confirm('Delete this update entry?')) return;
        const res = await fetch(`/api/catalysts/updates/${updateId}`, { method: 'DELETE' });
        if (res.ok) { await catLoad(); }
      };

      window.catPushToPlanner = function (companyName, quarter, title, dueDate) {
        const taskTitle = `[${companyName} · ${quarter}] ${title}`;
        ws.planner.todos.unshift({
          id: uid('td'),
          title: taskTitle,
          priority: 'high',
          category: 'deep-work',
          slotsCount: 2,
          done: false,
          scheduledDate: dueDate || null,
          scheduledStartSlot: dueDate ? 18 : null,
          dueDate: dueDate || ws.planner.selectedDate,
          reminder: { enabled: true, leadMinutes: 10, firedKey: null },
          createdAt: Date.now(),
        });
        updateNavCounts();
        saveWs();
        showToast(`Sent to Time Planner: ${companyName}`);
      };

      // Lightweight XSS-safe Markdown renderer (headings, lists, tables, bold, italic, code, quotes)
      function catInlineMd(s) {
        let out = esc(s);
        out = out.replace(/`([^`]+)`/g, '<code>$1</code>');
        out = out.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
        out = out.replace(/\*([^*\n]+)\*/g, '<em>$1</em>');
        return out;
      }

      function catRenderMarkdown(md) {
        const raw = String(md || '').replace(/\r\n/g, '\n').trim();
        if (!raw) return '<p style="color:var(--muted); margin:0;">No notes yet. Click a template button above to get started.</p>';
        const lines = raw.split('\n');
        const out = [];
        let i = 0;

        const isTableSep = l => /^\s*\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)+\|?\s*$/.test(l);
        const splitRow = l => l.trim().replace(/^\|/, '').replace(/\|$/, '').split('|').map(c => c.trim());

        while (i < lines.length) {
          const line = lines[i];
          const trimmed = line.trim();

          if (!trimmed) { i++; continue; }

          if (/^---+$/.test(trimmed)) {
            out.push('<hr />');
            i++; continue;
          }

          const hMatch = trimmed.match(/^(#{1,3})\s+(.+)$/);
          if (hMatch) {
            const lvl = hMatch[1].length;
            out.push(`<h${lvl}>${catInlineMd(hMatch[2])}</h${lvl}>`);
            i++; continue;
          }

          if (trimmed.includes('|') && i + 1 < lines.length && isTableSep(lines[i + 1])) {
            const headers = splitRow(trimmed);
            i += 2;
            const rows = [];
            while (i < lines.length && lines[i].trim() && lines[i].includes('|')) {
              rows.push(splitRow(lines[i]));
              i++;
            }
            const thead = `<thead><tr>${headers.map(h => `<th>${catInlineMd(h)}</th>`).join('')}</tr></thead>`;
            const tbody = `<tbody>${rows.map(r => `<tr>${headers.map((_, idx) => `<td>${catInlineMd(r[idx] || '')}</td>`).join('')}</tr>`).join('')}</tbody>`;
            out.push(`<div class="cat-md-table-wrap"><table>${thead}${tbody}</table></div>`);
            continue;
          }

          if (/^>\s?/.test(trimmed)) {
            const qlines = [];
            while (i < lines.length && /^>\s?/.test(lines[i].trim())) {
              qlines.push(catInlineMd(lines[i].trim().replace(/^>\s?/, '')));
              i++;
            }
            out.push(`<blockquote>${qlines.join('<br />')}</blockquote>`);
            continue;
          }

          if (/^\d+\.\s+/.test(trimmed)) {
            const items = [];
            while (i < lines.length && /^\d+\.\s+/.test(lines[i].trim())) {
              items.push(`<li>${catInlineMd(lines[i].trim().replace(/^\d+\.\s+/, ''))}</li>`);
              i++;
            }
            out.push(`<ol>${items.join('')}</ol>`);
            continue;
          }

          if (/^[-*•]\s+/.test(trimmed)) {
            const items = [];
            while (i < lines.length && /^[-*•]\s+/.test(lines[i].trim())) {
              items.push(`<li>${catInlineMd(lines[i].trim().replace(/^[-*•]\s+/, ''))}</li>`);
              i++;
            }
            out.push(`<ul>${items.join('')}</ul>`);
            continue;
          }

          const plines = [];
          while (i < lines.length) {
            const t = lines[i].trim();
            if (!t || /^#{1,3}\s+/.test(t) || /^---+$/.test(t) || /^>\s?/.test(t) || /^\d+\.\s+/.test(t) || /^[-*•]\s+/.test(t)) break;
            if (t.includes('|') && i + 1 < lines.length && isTableSep(lines[i + 1])) break;
            plines.push(catInlineMd(t));
            i++;
          }
          if (plines.length) out.push(`<p>${plines.join('<br />')}</p>`);
        }
        return out.join('\n');
      }

      let catNotesMode = 'split';
      window.catSetNotesMode = function (mode) {
        catNotesMode = mode;
        const modal = document.getElementById('cat-notes-modal');
        if (modal) modal.classList.toggle('is-preview-fullscreen', mode === 'preview');
        const grid = document.getElementById('cat-notes-grid');
        if (grid) {
          grid.classList.remove('mode-edit', 'mode-preview');
          if (mode === 'edit') grid.classList.add('mode-edit');
          if (mode === 'preview') grid.classList.add('mode-preview');
        }
        ['edit', 'split', 'preview'].forEach(m => {
          const btn = document.getElementById(`cat-nm-${m}`);
          if (btn) btn.classList.toggle('btn-primary', m === mode);
        });
        if (mode !== 'edit') catUpdateNotesPreview();
      };

      window.catUpdateNotesPreview = function () {
        const ta = document.getElementById('cat-notes-input');
        const pv = document.getElementById('cat-notes-preview');
        if (ta && pv) pv.innerHTML = catRenderMarkdown(ta.value);
      };

      window.catOpenNotesModal = function (id, mode) {
        const c = catData.find(x => x.id === id);
        if (!c) return;
        document.getElementById('cat-notes-co-id').value = String(c.id);
        document.getElementById('cat-notes-modal-title').textContent = `${c.name}${c.ticker ? ' (' + c.ticker + ')' : ''} — Research Notes`;
        const updBadge = document.getElementById('cat-notes-updated-badge');
        if (updBadge) {
          if (c.notes_updated_at) {
            updBadge.textContent = `Updated: ${catFormatNotesDate(c.notes_updated_at)}`;
            updBadge.style.display = 'inline-flex';
          } else {
            updBadge.style.display = 'none';
          }
        }
        document.getElementById('cat-notes-input').value = c.company_notes || '';
        catSetNotesMode(mode || (c.company_notes ? 'split' : 'split'));
        catUpdateNotesPreview();
        document.getElementById('cat-notes-modal').showModal();
      };

      window.catInsertNotesTemplate = function (kind) {
        const ta = document.getElementById('cat-notes-input');
        if (!ta) return;
        const templates = {
          facts: `## 10 Must-Know Facts\n1. **Core Moat:** \n2. **Revenue Mix:** \n3. **Growth Engine:** \n4. **Margin Driver:** \n5. **Capex Plan:** \n6. **Balance Sheet:** \n7. **Key Customers / Concentration:** \n8. **Regulatory / Approvals:** \n9. **Management Guidance:** \n10. **Biggest Risk to Watch:** `,
          table: `## Summary Table\n| Metric | Current | Target | Timeline | Status |\n| --- | --- | --- | --- | --- |\n| Revenue | ₹ Cr | ₹ Cr | FY27 | Watching |\n| EBITDA Margin | % | % | FY27 | On Track |\n| Capex | ₹ Cr | ₹ Cr | FY27–28 | Active |`,
          metrics: `## Quarterly Progression\n| Quarter | Revenue (₹ Cr) | YoY % | EBITDA % | PAT (₹ Cr) | Key Takeaway |\n| --- | --- | --- | --- | --- | --- |\n| Q1 FY27 |  |  |  |  |  |\n| Q2 FY27 |  |  |  |  |  |\n| Q3 FY27 |  |  |  |  |  |\n| Q4 FY27 |  |  |  |  |  |`,
          thesis: `## Bull vs. Bear Case\n- **Bull Trigger:** \n- **Bear Risk:** \n- **Exit / Trim Signal:** \n\n> **Key Quote / Guidance:** `,
          checklist: `## Next-Quarter Checklist (What to Watch First)\n1. **Q3 FY27:** \n2. **Q3 FY27:** \n3. **Q3 FY27:** `
        };
        const snippet = templates[kind] || '';
        if (!snippet) return;
        const cur = ta.value;
        ta.value = cur.trim() ? `${cur.trimEnd()}\n\n${snippet}\n` : `${snippet}\n`;
        if (catNotesMode === 'preview') catSetNotesMode('split');
        catUpdateNotesPreview();
        ta.focus();
      };

      window.catCopyNotesMd = function () {
        const ta = document.getElementById('cat-notes-input');
        if (!ta) return;
        navigator.clipboard?.writeText(ta.value).then(() => showToast('Markdown notes copied')).catch(() => showToast('Could not copy notes'));
      };

      function catFormatNotesDate(iso) {
        if (!iso) return '';
        const d = new Date(iso);
        if (Number.isNaN(d.getTime())) return String(iso);
        return d.toLocaleString(undefined, { day: '2-digit', month: 'short', year: 'numeric', hour: '2-digit', minute: '2-digit' });
      }

      window.catSyncChecklistFromNotes = async function (explicitCid) {
        const cid = explicitCid || document.getElementById('cat-notes-co-id')?.value;
        if (!cid) return;
        // If called from inside the open modal, save latest text first so unsaved checklist items are synced too
        if (!explicitCid) {
          const notes = document.getElementById('cat-notes-input').value;
          const res = await fetch(`/api/catalysts/companies/${cid}/notes`, {
            method: 'PUT',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({ company_notes: notes, sync_checklist: true }),
          });
          if (!res.ok) { showToast('Failed to sync checklist'); return; }
          const out = await res.json();
          if (typeof out.company_notes === 'string') document.getElementById('cat-notes-input').value = out.company_notes;
          catUpdateNotesPreview();
          const updBadge = document.getElementById('cat-notes-updated-badge');
          if (updBadge && out.notes_updated_at) {
            updBadge.textContent = `Updated: ${catFormatNotesDate(out.notes_updated_at)}`;
            updBadge.style.display = 'inline-flex';
          }
          await catLoad();
          showToast(out.created_checkpoints > 0
            ? `Created ${out.created_checkpoints} checkpoint(s) from Next-Quarter Checklist!`
            : 'No new checklist items found (duplicates skipped).');
          return;
        }
        const res = await fetch(`/api/catalysts/companies/${cid}/sync-checklist`, { method: 'POST' });
        if (!res.ok) { showToast('Failed to sync checklist'); return; }
        const out = await res.json();
        await catLoad();
        showToast(out.created_checkpoints > 0
          ? `Created ${out.created_checkpoints} checkpoint(s) from Next-Quarter Checklist!`
          : 'No new checklist items found (duplicates skipped).');
      };

      window.catSaveNotes = async function () {
        const cid = document.getElementById('cat-notes-co-id').value;
        if (!cid) return;
        const notes = document.getElementById('cat-notes-input').value;
        const res = await fetch(`/api/catalysts/companies/${cid}/notes`, {
          method: 'PUT',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ company_notes: notes, sync_checklist: true }),
        });
        if (!res.ok) {
          showToast('Failed to save notes');
          return;
        }
        const out = await res.json();
        document.getElementById('cat-notes-modal').close();
        await catLoad();
        if (out.created_checkpoints > 0) {
          showToast(`Notes saved (dated) · Created ${out.created_checkpoints} checkpoint(s)!`);
        } else {
          showToast('Company notes saved & dated in catalysts.db');
        }
      };

      function catGetFilteredList() {
        const q = (document.getElementById('cat-search')?.value || '').trim().toLowerCase();
        const qtrF = document.getElementById('cat-flt-qtr')?.value || '';
        const stF = document.getElementById('cat-flt-status')?.value || '';
        const sortBy = document.getElementById('cat-sort')?.value || 'score';

        const list = catData.filter(c => {
          if (stF && c.status !== stF) return false;
          if (qtrF && !(c.items || []).some(i => i.target_quarter === qtrF)) return false;
          if (q) {
            const hay = `${c.name} ${c.ticker} ${c.sector} ${c.dated_catalysts} ${c.capacity_drivers} ${c.company_notes || ''} ${(c.items || []).map(i => i.title + ' ' + i.target_quarter).join(' ')}`.toLowerCase();
            if (!hay.includes(q)) return false;
          }
          return true;
        });

        list.sort((a, b) => sortBy === 'name'
          ? String(a.name).localeCompare(String(b.name))
          : (b.score || 0) - (a.score || 0) || String(a.name).localeCompare(String(b.name)));
        return { list, qtrF };
      }

      function catShortNodeLabel(text, maxLen = 78) {
        const s = String(text || '').replace(/\s+/g, ' ').trim();
        if (s.length <= maxLen) return s;
        return s.slice(0, maxLen - 1).trimEnd() + '…';
      }

      function catSplitPoints(text) {
        const raw = String(text || '').trim();
        if (!raw) return [];
        const parts = raw
          .split(/(?:\r?\n)+|;\s+|(?<=[.!?])\s+(?=[A-Z0-9₹])/)
          .map(p => p.replace(/^[-•*]\s*/, '').trim())
          .filter(Boolean);
        return parts.length ? parts : [raw];
      }

      window.catDrawMindMap = function (companyId) {
        const filtered = catGetFilteredList();
        const qtrF = companyId ? '' : filtered.qtrF;
        const targets = companyId
          ? catData.filter(c => c.id === companyId)
          : filtered.list;

        if (!targets.length) {
          showToast('No companies to map — clear filters or add a company first.');
          return;
        }

        const nodes = {};
        const addNode = (parentId, title, opts = {}) => {
          const id = uid('n');
          nodes[id] = {
            id,
            parentId,
            title: title || 'Untitled',
            kind: opts.kind || 'idea',
            done: Boolean(opts.done),
            finalized: Boolean(opts.finalized),
            priority: opts.priority || 'none',
            notes: opts.notes || '',
            collapsed: Boolean(opts.collapsed),
            children: [],
          };
          if (parentId && nodes[parentId]) nodes[parentId].children.push(id);
          return id;
        };

        const addCompanyBranches = (parentId, c, expandText) => {
          if (c.dated_catalysts && c.dated_catalysts.trim()) {
            const dcId = addNode(parentId, 'Dated Catalysts & Pipeline', {
              notes: c.dated_catalysts.trim(),
              collapsed: !expandText,
            });
            catSplitPoints(c.dated_catalysts).slice(0, 6).forEach(pt => {
              addNode(dcId, catShortNodeLabel(pt, 82), { notes: pt });
            });
          }

          if (c.capacity_drivers && c.capacity_drivers.trim()) {
            const capId = addNode(parentId, 'Capacity & Margin Drivers', {
              notes: c.capacity_drivers.trim(),
              collapsed: !expandText,
            });
            catSplitPoints(c.capacity_drivers).slice(0, 6).forEach(pt => {
              addNode(capId, catShortNodeLabel(pt, 82), { notes: pt });
            });
          }

          const items = (c.items || []).filter(i => !qtrF || i.target_quarter === qtrF);
          if (items.length) {
            const doneN = items.filter(i => i.status === 'Verified').length;
            const cpId = addNode(parentId, `Checkpoints (${doneN}/${items.length})`, {
              collapsed: false,
            });
            items.forEach(it => {
              const qTag = it.target_quarter ? `[${it.target_quarter}] ` : '';
              const stTag = it.status && it.status !== 'Pending' ? ` · ${it.status}` : '';
              const meta = [
                it.category ? `Category: ${it.category}` : '',
                it.target_metric ? `Target: ${it.target_metric}` : '',
                it.actual_value ? `Actual: ${it.actual_value}` : '',
                it.due_date ? `Due: ${it.due_date}` : '',
                `Status: ${it.status || 'Pending'}`,
              ].filter(Boolean).join('\n');
              addNode(cpId, `${qTag}${catShortNodeLabel(it.title, 76)}${stTag}`, {
                kind: 'todo',
                done: it.status === 'Verified',
                priority: (it.status === 'Delayed' || it.status === 'Missed') ? 'high' : 'normal',
                notes: meta,
              });
            });
          }

          const updates = c.updates || [];
          if (updates.length) {
            const upId = addNode(parentId, `Quarterly Updates (${updates.length})`, {
              collapsed: !expandText,
            });
            updates.slice(0, 6).forEach(u => {
              const prefix = [u.quarter, u.verdict].filter(Boolean).join(' · ');
              addNode(upId, `${prefix ? '[' + prefix + '] ' : ''}${catShortNodeLabel(u.summary, 76)}`, {
                notes: `${u.entry_date || ''}\n${u.summary || ''}`.trim(),
              });
            });
          }
        };

        let rootId;
        let layoutMode = 'balanced';
        if (targets.length === 1) {
          const c = targets[0];
          const label = c.ticker ? `${c.name} (${c.ticker} · ${c.score || 0}/100)` : `${c.name} (${c.score || 0}/100)`;
          rootId = addNode(null, label, {
            notes: [c.sector ? `Sector: ${c.sector}` : '', `Status: ${c.status || 'On Track'}`, `Conviction: ${c.conviction || 'High'}`].filter(Boolean).join('\n'),
          });
          addCompanyBranches(rootId, c, true);
        } else {
          const titlePrefix = qtrF ? `${qtrF} Inflections` : 'Stock Inflections';
          rootId = addNode(null, `${titlePrefix} (${targets.length})`, {
            notes: `Generated from Catalysts tracker (${new Date().toLocaleDateString()})`,
          });
          targets.forEach(c => {
            const subMeta = [c.ticker, `${c.score || 0}/100`].filter(Boolean).join(' · ');
            const cId = addNode(rootId, `${c.name} (${subMeta})`, {
              priority: (c.score || 0) >= 88 ? 'high' : ((c.score || 0) >= 80 ? 'normal' : 'low'),
              notes: [c.sector ? `Sector: ${c.sector}` : '', `Status: ${c.status || 'On Track'}`, `Conviction: ${c.conviction || 'High'}`].filter(Boolean).join('\n'),
              collapsed: false,
            });
            addCompanyBranches(cId, c, false);
          });
          layoutMode = 'tree';
        }

        mmPushUndo();
        ws.map = { rootId, layoutMode, nodes };
        mmSelId = rootId;
        mmEditId = null;
        switchView('mindmap');
        setTimeout(() => mmFitView(), 60);
        showToast(`Mind map drawn for ${targets.length === 1 ? targets[0].name : targets.length + ' companies'}! (Ctrl+Z to restore previous)`);
      };

      let catViewMode = 'cards';
      window.catSetViewMode = function (mode) {
        catViewMode = ['cards', 'roadmap', 'matrix'].includes(mode) ? mode : 'cards';
        ['cards', 'roadmap', 'matrix'].forEach(m => {
          document.getElementById(`cat-vm-${m}`)?.classList.toggle('is-active', m === catViewMode);
        });
        const lEl = document.getElementById('cat-list');
        const rEl = document.getElementById('cat-roadmap');
        const mEl = document.getElementById('cat-matrix');
        if (lEl) lEl.hidden = catViewMode !== 'cards';
        if (rEl) rEl.hidden = catViewMode !== 'roadmap';
        if (mEl) mEl.hidden = catViewMode !== 'matrix';
        catRender();
      };

      window.catFocusCompany = function (companyId) {
        catSetViewMode('cards');
        setTimeout(() => {
          const el = document.querySelector(`.cat-card[data-cat-id="${companyId}"]`);
          if (el) {
            el.scrollIntoView({ behavior: 'smooth', block: 'center' });
            el.classList.add('is-highlight');
            setTimeout(() => el.classList.remove('is-highlight'), 2200);
          }
        }, 40);
      };

      window.catCycleItemStatus = function (itemId, curStatus) {
        const order = ['Pending', 'Verified', 'Delayed', 'Missed'];
        const next = order[(order.indexOf(curStatus) + 1) % order.length];
        catUpdateItem(itemId, { status: next });
        showToast(`Checkpoint → ${next}`);
      };

      window.catExport = function (fmt) {
        window.location.href = `/api/catalysts/export?format=${encodeURIComponent(fmt || 'json')}`;
      };

      window.catImportJson = async function (event) {
        const file = event.target?.files?.[0];
        if (!file) return;
        try {
          const text = await file.text();
          const data = JSON.parse(text);
          const res = await fetch('/api/catalysts/import', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify(data),
          });
          if (!res.ok) {
            const err = await res.json().catch(() => ({}));
            showToast(err.error || 'Import failed');
            return;
          }
          const out = await res.json();
          await catLoad();
          showToast(`Imported ${out.added_companies} company(s), ${out.added_items} checkpoint(s) (${out.skipped_companies} skipped).`);
        } catch (_) {
          showToast('Invalid JSON backup file');
        } finally {
          event.target.value = '';
        }
      };

      function catRenderAlerts() {
        const banner = document.getElementById('cat-alerts-banner');
        if (!banner) return;
        const alerts = [];
        const today = todayStr();
        const soonDt = new Date();
        soonDt.setDate(soonDt.getDate() + 14);
        const soonStr = `${soonDt.getFullYear()}-${String(soonDt.getMonth() + 1).padStart(2, '0')}-${String(soonDt.getDate()).padStart(2, '0')}`;
        const staleMs = 30 * 24 * 3600 * 1000;

        for (const c of catData) {
          const items = c.items || [];
          const missed = items.filter(i => i.status === 'Missed').length;
          const delayed = items.filter(i => i.status === 'Delayed').length;
          if (missed > 0) alerts.push({ sev: 'red', label: `⛔ ${c.name}: ${missed} missed`, cid: c.id });
          if (delayed > 0) alerts.push({ sev: 'amber', label: `⚠ ${c.name}: ${delayed} delayed`, cid: c.id });
          for (const it of items) {
            if (it.status === 'Pending' && it.due_date) {
              if (it.due_date < today) alerts.push({ sev: 'red', label: `Overdue: ${c.ticker || c.name} — ${it.target_quarter || it.due_date}`, cid: c.id });
              else if (it.due_date <= soonStr) alerts.push({ sev: 'amber', label: `Due soon (${it.due_date}): ${c.ticker || c.name}`, cid: c.id });
            }
          }
          if (c.updated_at) {
            const age = Date.now() - new Date(c.updated_at).getTime();
            if (Number.isFinite(age) && age > staleMs) {
              alerts.push({ sev: 'muted', label: `Stale (>30d): ${c.ticker || c.name}`, cid: c.id });
            }
          }
        }
        if (!alerts.length) {
          banner.hidden = true;
          banner.innerHTML = '';
          return;
        }
        banner.hidden = false;
        banner.innerHTML = `
          <div class="cat-alerts-head">
            <span>🔔 Thesis Health Radar (${alerts.length} alert${alerts.length === 1 ? '' : 's'})</span>
            <span style="font-size:0.72rem; font-weight:500; color:var(--muted);">Tap any chip to jump to company</span>
          </div>
          <div class="cat-alert-chips">
            ${alerts.slice(0, 10).map(a => `<button type="button" class="cat-alert-chip sev-${a.sev}" onclick="catFocusCompany(${a.cid})">${esc(a.label)}</button>`).join('')}
          </div>
        `;
      }

      function catRenderRoadmap(list, qtrF) {
        const box = document.getElementById('cat-roadmap');
        if (!box) return;
        const groups = new Map();
        for (const c of list) {
          for (const it of (c.items || [])) {
            if (qtrF && it.target_quarter !== qtrF) continue;
            const q = (it.target_quarter || 'TBD').trim();
            if (!groups.has(q)) groups.set(q, []);
            groups.get(q).push({ company: c, item: it });
          }
        }
        if (!groups.size) {
          box.innerHTML = `<div class="empty-box">No checkpoints match your filters.</div>`;
          return;
        }
        const qRank = q => {
          const m = q.match(/Q([1-4])\s*FY(\d{2})/i);
          if (m) return Number(m[2]) * 10 + Number(m[1]);
          const f = q.match(/FY(\d{2})/i);
          if (f) return Number(f[1]) * 10 + 5;
          const y = q.match(/20(\d{2})/);
          if (y) return Number(y[1]) * 10 + 8;
          return 9999;
        };
        const sortedQtrs = Array.from(groups.keys()).sort((a, b) => qRank(a) - qRank(b) || a.localeCompare(b));
        const stSlug = s => String(s || '').toLowerCase().replace(/\s+/g, '-');
        const today = todayStr();
        const soonDt = new Date(); soonDt.setDate(soonDt.getDate() + 14);
        const soonStr = `${soonDt.getFullYear()}-${String(soonDt.getMonth() + 1).padStart(2, '0')}-${String(soonDt.getDate()).padStart(2, '0')}`;

        box.innerHTML = `<div class="cat-roadmap-grid">` + sortedQtrs.map(q => {
          const rows = groups.get(q);
          const doneN = rows.filter(r => r.item.status === 'Verified').length;
          return `
            <div class="cat-qtr-col">
              <div class="cat-qtr-head">
                <span>${esc(q)}</span>
                <span class="pill ${doneN === rows.length ? 'pill-green' : 'pill-blue'}">${doneN}/${rows.length}</span>
              </div>
              <div class="cat-qtr-items">
                ${rows.map(({ company: c, item: it }) => {
                  const dueSoon = it.status === 'Pending' && it.due_date && it.due_date <= soonStr;
                  const dueLbl = it.due_date ? (it.due_date < today ? `Overdue ${it.due_date}` : `Due ${it.due_date}`) : '';
                  return `
                    <div class="cat-rm-card st-${stSlug(it.status)}${dueSoon ? ' is-due-soon' : ''}">
                      <div style="display:flex; justify-content:space-between; align-items:center; gap:6px;">
                        <button type="button" style="border:0; background:none; padding:0; cursor:pointer; font-weight:700; color:var(--accent); font-size:0.75rem;" onclick="catFocusCompany(${c.id})">${esc(c.ticker || c.name)}</button>
                        <button type="button" class="pill ${it.status === 'Verified' ? 'pill-green' : (it.status === 'Missed' ? 'pill-red' : (it.status === 'Delayed' ? 'pill-amber' : ''))}" style="cursor:pointer;" title="Tap to cycle status" onclick="catCycleItemStatus(${it.id}, '${esc(it.status)}')">${esc(it.status)}</button>
                      </div>
                      <div style="font-weight:600; color:var(--text); line-height:1.35;">${esc(it.title)}</div>
                      <div style="display:flex; justify-content:space-between; align-items:center; gap:6px; flex-wrap:wrap; font-size:0.7rem; color:var(--muted);">
                        <span>${esc(it.category || '')}${it.target_metric ? ' · ' + esc(it.target_metric) : ''}</span>
                        ${dueLbl ? `<span style="color:var(--amber); font-weight:600;">${esc(dueLbl)}</span>` : ''}
                      </div>
                      <div style="display:flex; justify-content:flex-end;">
                        <button type="button" class="btn btn-xs" onclick="catPushToPlanner('${esc(c.name).replace(/'/g, "\\'")}', '${esc(it.target_quarter).replace(/'/g, "\\'")}', '${esc(it.title).replace(/'/g, "\\'")}', '${esc(it.due_date || '')}')">→ Plan</button>
                      </div>
                    </div>
                  `;
                }).join('')}
              </div>
            </div>
          `;
        }).join('') + `</div>`;
      }

      function catRenderMatrix(list) {
        const box = document.getElementById('cat-matrix');
        if (!box) return;
        if (!list.length) {
          box.innerHTML = `<div class="empty-box">No companies to plot.</div>`;
          return;
        }
        const W = 760, H = 400, padL = 74, padR = 44, padT = 36, padB = 48;
        const plotW = W - padL - padR;
        const plotH = H - padT - padB;
        const xOf = pct => padL + (Math.max(0, Math.min(100, pct)) / 100) * plotW;
        const yOf = sc => padT + (1 - Math.max(0, Math.min(100, sc)) / 100) * plotH;
        const colorOf = st => {
          if (st === 'On Track' || st === 'Played Out') return '#16a34a';
          if (st === 'Thesis Broken') return '#dc2626';
          return '#d97706';
        };
        const radiusOf = conv => conv === 'High' ? 14 : (conv === 'Medium' ? 11 : 8);

        const gridLines = [0, 25, 50, 75, 100].map(v => `
          <line x1="${xOf(v)}" y1="${padT}" x2="${xOf(v)}" y2="${H - padB}" stroke="var(--border-subtle)" stroke-dasharray="${v === 50 ? '5,4' : '2,4'}" />
          <text x="${xOf(v)}" y="${H - padB + 18}" text-anchor="middle" fill="var(--muted)" font-size="11" font-family="var(--font-mono)">${v}%</text>
          <line x1="${padL}" y1="${yOf(v)}" x2="${W - padR}" y2="${yOf(v)}" stroke="var(--border-subtle)" stroke-dasharray="${v === 50 ? '5,4' : '2,4'}" />
          <text x="${padL - 10}" y="${yOf(v) + 4}" text-anchor="end" fill="var(--muted)" font-size="11" font-family="var(--font-mono)">${v}</text>
        `).join('');

        // Compute base positions then run deterministic repulsion so bubbles & labels never pile up
        const nodes = list.map(c => {
          const items = c.items || [];
          const doneN = items.filter(i => i.status === 'Verified').length;
          const pct = items.length ? Math.round((doneN / items.length) * 100) : 0;
          return {
            c, items, doneN, pct,
            r: radiusOf(c.conviction),
            col: colorOf(c.status),
            lbl: c.ticker || c.name.slice(0, 10),
            cx: xOf(pct),
            cy: yOf(Number(c.score || 0)),
          };
        }).sort((a, b) => a.pct - b.pct || b.c.score - a.c.score);

        // Spread clustered bubbles gently horizontally inside plot bounds
        for (let iter = 0; iter < 14; iter++) {
          for (let i = 0; i < nodes.length; i++) {
            for (let j = i + 1; j < nodes.length; j++) {
              const a = nodes[i], b = nodes[j];
              const dx = b.cx - a.cx;
              const dy = b.cy - a.cy;
              const minDx = Math.max(a.lbl.length, b.lbl.length) * 4.2 + a.r + b.r + 12;
              const minDy = 38;
              if (Math.abs(dx) < minDx && Math.abs(dy) < minDy) {
                const shift = (minDx - Math.abs(dx)) / 2;
                const dir = dx >= 0 ? 1 : -1;
                a.cx -= dir * shift * 0.65;
                b.cx += dir * shift * 0.65;
              }
            }
          }
          for (const n of nodes) {
            n.cx = Math.max(padL + n.r + 24, Math.min(W - padR - n.r - 18, n.cx));
            n.cy = Math.max(padT + n.r + 14, Math.min(H - padB - n.r - 6, n.cy));
          }
        }

        const bubbles = nodes.map(n => `
            <g style="cursor:pointer;" onclick="catFocusCompany(${n.c.id})">
              <title>${esc(n.c.name)} · Score: ${n.c.score}/100 · Verified: ${n.doneN}/${n.items.length} (${n.pct}%) · ${esc(n.c.status)} (${esc(n.c.conviction)})</title>
              <circle cx="${n.cx.toFixed(1)}" cy="${n.cy.toFixed(1)}" r="${n.r}" fill="${n.col}" fill-opacity="0.22" stroke="${n.col}" stroke-width="2.5"></circle>
              <text x="${n.cx.toFixed(1)}" y="${(n.cy - n.r - 5).toFixed(1)}" text-anchor="middle" fill="var(--text)" font-size="10.5" font-weight="700" font-family="var(--font-mono)">${esc(n.lbl)}</text>
              <text x="${n.cx.toFixed(1)}" y="${(n.cy + 3.5).toFixed(1)}" text-anchor="middle" fill="var(--text)" font-size="9.5" font-weight="800" font-family="var(--font-mono)">${n.c.score}</text>
            </g>
          `).join('');

        box.innerHTML = `
          <div style="display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:8px;">
            <div>
              <strong style="font-size:0.95rem;">Conviction vs. Checkpoint Execution Matrix</strong>
              <div style="font-size:0.75rem; color:var(--muted);">Top-right = high-scoring thesis with verified execution. Click any bubble to open company card.</div>
            </div>
            <div class="cat-matrix-legend">
              <span><i class="cat-legend-dot" style="background:#16a34a;"></i>On Track / Played Out</span>
              <span><i class="cat-legend-dot" style="background:#d97706;"></i>Watching / Delayed</span>
              <span><i class="cat-legend-dot" style="background:#dc2626;"></i>Thesis Broken</span>
              <span style="font-family:var(--font-mono);">Size = Conviction</span>
            </div>
          </div>
          <svg class="cat-matrix-svg" viewBox="0 0 ${W} ${H}" role="img" aria-label="Conviction vs Execution scatter chart">
            ${gridLines}
            <text x="${xOf(75)}" y="${padT + 16}" text-anchor="middle" fill="var(--green)" font-size="10.5" font-weight="700" opacity="0.8">PROVEN LEADERS</text>
            <text x="${xOf(25)}" y="${padT + 16}" text-anchor="middle" fill="var(--accent)" font-size="10.5" font-weight="700" opacity="0.8">UPCOMING INFLECTIONS</text>
            <text x="${padL + plotW / 2}" y="${H - 10}" text-anchor="middle" fill="var(--muted)" font-size="11.5" font-weight="700">Checkpoint Verification Rate (%)</text>
            <text x="16" y="${padT + plotH / 2}" text-anchor="middle" fill="var(--muted)" font-size="11.5" font-weight="700" transform="rotate(-90 16 ${padT + plotH / 2})">Thesis Score (0–100)</text>
            ${bubbles}
          </svg>
        `;
      }

      window.catRender = function () {
        const box = document.getElementById('cat-list');
        if (!box) return;
        const allItems = catData.flatMap(c => c.items || []);
        document.getElementById('cat-kpi-total').textContent = String(catData.length);
        document.getElementById('cat-kpi-pending').textContent = String(allItems.filter(i => i.status === 'Pending').length);
        document.getElementById('cat-kpi-verified').textContent = String(allItems.filter(i => i.status === 'Verified').length);
        document.getElementById('cat-kpi-delayed').textContent = String(allItems.filter(i => i.status === 'Delayed').length);
        document.getElementById('cat-kpi-missed').textContent = String(allItems.filter(i => i.status === 'Missed').length);
        catRenderAlerts();

        const qSel = document.getElementById('cat-flt-qtr');
        if (qSel) {
          const prevQ = qSel.value;
          const qtrs = Array.from(new Set(allItems.map(i => i.target_quarter).filter(Boolean))).sort();
          qSel.innerHTML = `<option value="">All Quarters</option>` + qtrs.map(q => `<option value="${esc(q)}">${esc(q)}</option>`).join('');
          if (qtrs.includes(prevQ)) qSel.value = prevQ;
        }

        const { list, qtrF } = catGetFilteredList();
        if (catViewMode === 'roadmap') { catRenderRoadmap(list, qtrF); return; }
        if (catViewMode === 'matrix') { catRenderMatrix(list); return; }

        if (!list.length) {
          box.innerHTML = `<div class="empty-box">No companies match your filters.</div>`;
          return;
        }

        const stSlug = s => String(s || '').toLowerCase().replace(/\s+/g, '-');
        const verdClass = v => v === 'Bullish' || v === 'On Track' ? 'pill-green' : (v === 'Red Flag' ? 'pill-red' : 'pill-amber');

        box.innerHTML = list.map(c => {
          const items = (c.items || []).filter(i => !qtrF || i.target_quarter === qtrF);
          const doneN = (c.items || []).filter(i => i.status === 'Verified').length;
          const totN = (c.items || []).length;
          const pct = totN ? Math.round((doneN / totN) * 100) : 0;
          return `
            <div class="cat-card st-${stSlug(c.status)}" data-cat-id="${c.id}">
              <div class="cat-card-head">
                <div style="display:flex; gap:10px; align-items:center; flex-wrap:wrap;">
                  <span class="cat-score-badge">${c.score}/100</span>
                  <div>
                    <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
                      <strong style="font-size:1.02rem;">${esc(c.name)}</strong>
                      ${c.ticker ? `<span class="pill" style="font-family:var(--font-mono);">${esc(c.ticker)}</span>` : ''}
                      ${c.sector ? `<span class="pill">${esc(c.sector)}</span>` : ''}
                      <span class="pill ${c.status === 'On Track' || c.status === 'Played Out' ? 'pill-green' : (c.status === 'Thesis Broken' ? 'pill-red' : 'pill-amber')}">${esc(c.status)}</span>
                    </div>
                    <div style="font-size:0.74rem; color:var(--muted); margin-top:2px;">Checkpoints verified: ${doneN}/${totN} (${pct}%)</div>
                  </div>
                </div>
                <div style="display:flex; flex-wrap:wrap; gap:5px;">
                  <button type="button" class="btn btn-xs btn-primary" onclick="catOpenUpdateModal(${c.id})">+ Update</button>
                  <button type="button" class="btn btn-xs" onclick="catOpenItemModal(${c.id})">+ Checkpoint</button>
                  <button type="button" class="btn btn-xs ${c.company_notes && c.company_notes.trim() ? 'btn-has-notes' : ''}" title="Open formatted research notes & tables" onclick="catOpenNotesModal(${c.id})">Notes${c.company_notes && c.company_notes.trim() ? ' ●' : ''}</button>
                  <button type="button" class="btn btn-xs" title="Draw a focused Mind Map for this company" onclick="catDrawMindMap(${c.id})">Map</button>
                  <button type="button" class="btn btn-xs" onclick="catOpenCompanyModal(${c.id})">Edit</button>
                  <button type="button" class="btn btn-xs btn-danger" onclick="catDeleteCompany(${c.id})">Del</button>
                </div>
              </div>

              <div class="cat-notes-grid">
                <div class="cat-note-box"><strong>Dated Catalysts &amp; Pipeline</strong>${esc(c.dated_catalysts || '—')}</div>
                <div class="cat-note-box"><strong>Capacity &amp; Margin Drivers</strong>${esc(c.capacity_drivers || '—')}</div>
              </div>

              ${(c.company_notes && c.company_notes.trim()) ? `
                <details class="cat-notes-details">
                  <summary>
                    <span style="display:flex; flex-wrap:wrap; gap:8px; align-items:center;">
                      <span>Research Notes &amp; Tables</span>
                      ${c.notes_updated_at ? `<span class="pill" style="font-size:0.68rem; font-weight:500;">Updated ${esc(catFormatNotesDate(c.notes_updated_at))}</span>` : ''}
                    </span>
                    <span style="display:flex; gap:10px; align-items:center;">
                      ${/next[\s-]*quarter\s+checklist|what\s+to\s+watch\s+first/i.test(c.company_notes || '') ? `<span style="font-size:0.71rem; color:var(--green); font-weight:600;" onclick="event.preventDefault(); event.stopPropagation(); catSyncChecklistFromNotes(${c.id});">⚡ Sync</span>` : ''}
                      <span style="font-size:0.71rem; color:var(--accent); font-weight:600;" onclick="event.preventDefault(); event.stopPropagation(); catOpenNotesModal(${c.id}, 'preview');">Full Screen ⤢</span>
                      <span style="font-size:0.71rem; color:var(--muted); font-weight:600;" onclick="event.preventDefault(); event.stopPropagation(); catOpenNotesModal(${c.id}, 'split');">Edit ↗</span>
                    </span>
                  </summary>
                  <div class="cat-notes-body cat-md">${catRenderMarkdown(c.company_notes)}</div>
                </details>` : ''}

              <div class="cat-items">
                ${items.map(it => `
                  <div class="cat-item-row st-${stSlug(it.status)}">
                    <span class="pill pill-blue" style="justify-content:center; font-family:var(--font-mono);">${esc(it.target_quarter || 'TBD')}</span>
                    <div>
                      <div style="font-weight:600; color:var(--text);">${esc(it.title)}</div>
                      <div style="font-size:0.71rem; color:var(--muted);">${esc(it.category)}${it.target_metric ? ' · Target: ' + esc(it.target_metric) : ''}</div>
                    </div>
                    <select class="select" style="padding:3px 6px; font-size:0.75rem;" onchange="catUpdateItem(${it.id}, { status: this.value })">
                      ${['Pending', 'Verified', 'Delayed', 'Missed'].map(s => `<option value="${s}"${it.status === s ? ' selected' : ''}>${s}</option>`).join('')}
                    </select>
                    <input class="input" style="padding:3px 7px; font-size:0.75rem;" placeholder="Actual value…" value="${esc(it.actual_value || '')}" onchange="catUpdateItem(${it.id}, { actual_value: this.value })" />
                    <div style="display:flex; gap:4px;">
                      <button type="button" class="btn btn-xs" title="Send checkpoint to Time Planner" onclick="catPushToPlanner('${esc(c.name).replace(/'/g, "\\'")}', '${esc(it.target_quarter).replace(/'/g, "\\'")}', '${esc(it.title).replace(/'/g, "\\'")}', '${esc(it.due_date || '')}')">→ Plan</button>
                      <button type="button" class="btn btn-xs btn-danger" onclick="catDeleteItem(${it.id})">×</button>
                    </div>
                  </div>
                `).join('')}
              </div>

              ${(c.updates && c.updates.length) ? `
                <div class="cat-updates">
                  <div style="font-size:0.7rem; font-weight:700; text-transform:uppercase; letter-spacing:0.04em; color:var(--muted);">Quarterly Updates</div>
                  ${c.updates.map(u => `
                    <div class="cat-update-row">
                      <span class="pill ${verdClass(u.verdict)}">${esc(u.verdict)}</span>
                      <strong style="font-family:var(--font-mono); font-size:0.74rem;">${esc(u.quarter)}</strong>
                      <span style="font-size:0.72rem; color:var(--muted);">${esc(u.entry_date)}</span>
                      <span style="flex:1; min-width:180px;">${esc(u.summary)}</span>
                      <button type="button" class="btn btn-xs btn-danger" onclick="catDeleteUpdate(${u.id})">×</button>
                    </div>
                  `).join('')}
                </div>` : ''}
            </div>`;
        }).join('');
      };

      // ===================================================================
      // Mobile Quick-Access Shell, Quick-Capture FAB & Phone QR Pairing
      // ===================================================================
      let qaTab = 'task';
      window.qaOpen = function (defaultTab) {
        const modal = document.getElementById('quick-add-modal');
        if (!modal) return;
        const coSel = document.getElementById('qa-cat-company');
        if (coSel) {
          coSel.innerHTML = catData.length
            ? catData.map(c => `<option value="${c.id}">${esc(c.name)}${c.ticker ? ' (' + esc(c.ticker) + ')' : ''}</option>`).join('')
            : `<option value="">No companies yet</option>`;
        }
        const preferred = defaultTab || (ws.activeView === 'catalysts' ? 'cat' : 'task');
        qaSwitchTab(preferred);
        modal.showModal();
        setTimeout(() => {
          const inp = preferred === 'cat'
            ? document.getElementById('qa-cat-text')
            : document.getElementById('qa-task-title');
          inp?.focus();
        }, 40);
      };
      window.qaSwitchTab = function (tab) {
        qaTab = tab === 'cat' ? 'cat' : 'task';
        document.getElementById('qa-tab-task')?.classList.toggle('is-active', qaTab === 'task');
        document.getElementById('qa-tab-cat')?.classList.toggle('is-active', qaTab === 'cat');
        const ft = document.getElementById('qa-form-task');
        const fc = document.getElementById('qa-form-cat');
        if (ft) ft.hidden = qaTab !== 'task';
        if (fc) fc.hidden = qaTab !== 'cat';
      };
      window.qaPickSlots = function (slots) {
        const hidden = document.getElementById('qa-task-slots');
        if (hidden) hidden.value = String(slots);
        document.querySelectorAll('#qa-form-task .qa-chip').forEach(btn => {
          btn.classList.toggle('is-active', Number(btn.dataset.slots) === Number(slots));
        });
      };
      window.qaToggleCatKind = function () {
        const kind = document.getElementById('qa-cat-kind')?.value || 'update';
        const vw = document.getElementById('qa-cat-verdict-wrap');
        const lbl = document.getElementById('qa-cat-text-lbl');
        const ta = document.getElementById('qa-cat-text');
        if (vw) vw.hidden = kind !== 'update';
        if (lbl) lbl.textContent = kind === 'update' ? 'Update Summary *' : 'Checkpoint Title *';
        if (ta) ta.placeholder = kind === 'update'
          ? 'Quick concall takeaway, metric hit, or risk…'
          : 'e.g., Q3 EBITDA margin > 30% & Bio 4 qualified';
      };
      window.qaSaveTask = function (e) {
        e.preventDefault();
        const title = document.getElementById('qa-task-title').value.trim();
        if (!title) return;
        const slotsCount = Math.max(1, Number(document.getElementById('qa-task-slots').value || 1));
        const prio = document.getElementById('qa-task-prio').value || 'normal';
        const mode = document.getElementById('qa-task-sched').value || 'auto-today';
        const today = todayStr();
        let schedDate = null;
        let schedSlot = null;
        if (mode === 'auto-today') {
          const found = plFindNextOpenSlot(today, slotsCount, Math.max(16, currentSlotIdx() + 1));
          if (found !== null) { schedDate = today; schedSlot = found; }
        }
        ws.planner.todos.unshift({
          id: uid('td'),
          title,
          priority: prio,
          category: 'deep-work',
          slotsCount,
          done: false,
          repeat: 'none',
          scheduledDate: schedDate,
          scheduledStartSlot: schedSlot,
          dueDate: today,
          reminder: { enabled: schedDate !== null, leadMinutes: 10, firedKey: null },
          createdAt: Date.now(),
        });
        document.getElementById('qa-task-title').value = '';
        document.getElementById('quick-add-modal').close();
        saveWs();
        plRenderAll();
        showToast(schedSlot !== null ? `Scheduled "${title}" at ${slotRange(schedSlot, slotsCount)}` : `Added "${title}" to backlog`);
      };
      window.qaSaveCatalyst = async function (e) {
        e.preventDefault();
        const cid = Number(document.getElementById('qa-cat-company').value || 0);
        const kind = document.getElementById('qa-cat-kind').value || 'update';
        const qtr = document.getElementById('qa-cat-qtr').value.trim() || 'Q3 FY27';
        const text = document.getElementById('qa-cat-text').value.trim();
        if (!cid || !text) { showToast('Select a company and enter text'); return; }
        let res;
        if (kind === 'update') {
          res = await fetch('/api/catalysts/updates', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({
              company_id: cid,
              quarter: qtr,
              entry_date: todayStr(),
              verdict: document.getElementById('qa-cat-verdict').value || 'On Track',
              summary: text,
            }),
          });
        } else {
          res = await fetch('/api/catalysts/items', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({
              company_id: cid,
              target_quarter: qtr,
              category: 'Pipeline',
              title: text,
              status: 'Pending',
            }),
          });
        }
        if (!res.ok) { showToast('Could not save catalyst entry'); return; }
        document.getElementById('qa-cat-text').value = '';
        document.getElementById('quick-add-modal').close();
        await catLoad();
        showToast(kind === 'update' ? 'Quarterly update logged!' : 'Checkpoint added!');
      };

      window.openPhoneModal = function () {
        const shareTxt = (document.getElementById('bm-share-url')?.textContent || '').trim();
        const url = (shareTxt && shareTxt.startsWith('http')) ? shareTxt : window.location.origin;
        const inp = document.getElementById('phone-share-url');
        const img = document.getElementById('phone-qr-img');
        if (inp) inp.value = url;
        if (img) img.src = `/api/qr.svg?text=${encodeURIComponent(url)}`;
        document.getElementById('phone-pair-modal')?.showModal();
      };
      window.toggleMobileMore = function (open) {
        const sheet = document.getElementById('mobile-more-sheet');
        if (sheet) sheet.hidden = !open;
      };
      window.cycleThemeMobile = function () {
        const order = ['light', 'warm', 'dark'];
        const cur = document.documentElement.getAttribute('data-theme') || 'light';
        const next = order[(order.indexOf(cur) + 1) % order.length];
        setTheme(next);
        showToast(`Theme: ${next}`);
      };
      window.addEventListener('keydown', (e) => {
        if (e.key.toLowerCase() !== 'q' || e.ctrlKey || e.metaKey || e.altKey) return;
        const tag = (document.activeElement?.tagName || '').toLowerCase();
        if (['input', 'textarea', 'select'].includes(tag) || document.querySelector('dialog[open]')) return;
        e.preventDefault();
        qaOpen();
      });

      let deferredInstallPrompt = null;
      function syncInstallButtons(show) {
        ['btn-install-pwa', 'btn-install-more'].forEach(id => {
          const el = document.getElementById(id);
          if (el) el.hidden = !show;
        });
      }
      window.addEventListener('beforeinstallprompt', (e) => {
        e.preventDefault();
        deferredInstallPrompt = e;
        syncInstallButtons(true);
      });
      window.addEventListener('appinstalled', () => {
        deferredInstallPrompt = null;
        syncInstallButtons(false);
        showToast('Task Studio installed on your device!');
      });
      window.installPwaApp = async function () {
        if (!deferredInstallPrompt) {
          openPhoneModal();
          return;
        }
        deferredInstallPrompt.prompt();
        const choice = await deferredInstallPrompt.userChoice.catch(() => ({ outcome: 'dismissed' }));
        if (choice.outcome === 'accepted') {
          deferredInstallPrompt = null;
          syncInstallButtons(false);
        }
      };
      function syncOfflineBanner() {
        const b = document.getElementById('offline-banner');
        if (b) b.hidden = navigator.onLine !== false;
      }
      window.addEventListener('online', () => { syncOfflineBanner(); syncNow(); });
      window.addEventListener('offline', syncOfflineBanner);

      // ===================================================================
      // Bootstrap
      // ===================================================================
      loadWs();
      setTheme(localStorage.getItem('tb_theme') || 'light');
      document.getElementById('tz-date').value = ws.planner.selectedDate;
      mmSelId = ws.map.rootId;
      ['folders', 'category', 'grid'].forEach(k => document.getElementById(`bm-v-${k}`).classList.toggle('is-active', k === bmView));
      bmLoadInfo();
      bmLoad();
      catLoad();
      fsLoadFiles();
      syncOfflineBanner();
      const hashView = location.hash.slice(1);
      if (hashView === 'quick-add') {
        switchView('planner');
        setTimeout(() => qaOpen('task'), 120);
      } else if (hashView === 'summary') {
        switchView('planner');
        setTimeout(() => plOpenSummary(), 120);
      } else {
        switchView(['mindmap', 'diagrams', 'planner', 'batches', 'prompts', 'catalysts', 'bookmarks'].includes(hashView) ? hashView : 'mindmap');
      }
      if (ws.activeView === 'mindmap') mmFitView();
      loadWsFromServer();
      setInterval(() => pollWsVersion(false), 5000);
      setInterval(plTickClock, 1000);
      plTickClock();
      if ('serviceWorker' in navigator && (location.protocol === 'https:' || location.hostname === 'localhost' || location.hostname === '127.0.0.1')) {
        navigator.serviceWorker.register('/sw.js').catch(() => {});
      }
    })();
  </script>
</body>
</html>
"""


class BookmarkHandler(BaseHTTPRequestHandler):
    db_path = DB_PATH
    catalyst_db_path = CATALYST_DB_PATH
    share_url = ""
    auth_password = ""

    def _is_https_request(self) -> bool:
        proto = (self.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip().lower()
        return proto == "https"

    def _get_session_token(self) -> str:
        raw = self.headers.get("Cookie") or ""
        if not raw:
            return ""
        c = SimpleCookie()
        try:
            c.load(raw)
        except Exception:
            return ""
        morsel = c.get(SESSION_COOKIE_NAME)
        return morsel.value if morsel else ""

    def _hash_token(self, token: str) -> str:
        return hashlib.sha256(token.encode("utf-8")).hexdigest()

    def _is_authenticated(self) -> bool:
        if not self.auth_password:
            return True
        token = self._get_session_token()
        if not token:
            return False
        th = self._hash_token(token)
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                row = conn.execute("SELECT 1 FROM sessions WHERE token_hash = ?", (th,)).fetchone()
            finally:
                conn.close()
        return row is not None

    def _require_auth(self, parsed_path: str) -> bool:
        if not self.auth_password:
            return True
        if parsed_path in (
            "/login",
            "/api/auth/login",
            "/manifest.json",
            "/sw.js",
            "/icon.svg",
            "/icon-192.png",
            "/icon-512.png",
        ):
            return True
        if self._is_authenticated():
            return True
        if parsed_path.startswith("/api/"):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Authentication required"})
        else:
            self.send_response(HTTPStatus.FOUND)
            self.send_header("Location", "/login")
            self.end_headers()
        return False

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
        return json.loads(self.rfile.read(length).decode("utf-8"))

    def _is_localhost(self) -> bool:
        return self.client_address[0] in ("127.0.0.1", "::1")

    def _annotate_existing(self, items: list) -> list:
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                existing = set()
                for row in conn.execute("SELECT target, targets_json FROM bookmarks").fetchall():
                    if row["target"]:
                        existing.add(row["target"].strip().lower())
                    if row["targets_json"]:
                        try:
                            for t in json.loads(row["targets_json"]):
                                if isinstance(t, dict) and t.get("target"):
                                    existing.add(t["target"].strip().lower())
                        except (json.JSONDecodeError, TypeError):
                            pass
            finally:
                conn.close()
        for it in items:
            it["already_exists"] = it["target"].strip().lower() in existing
        return items

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/login":
            if not self.auth_password or self._is_authenticated():
                self.send_response(HTTPStatus.FOUND)
                self.send_header("Location", "/")
                self.end_headers()
                return
            body = LOGIN_PAGE.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
            return

        if not self._require_auth(parsed.path):
            return

        if parsed.path == "/manifest.json":
            body = PWA_MANIFEST_JSON.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/manifest+json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "public, max-age=3600")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/sw.js":
            body = PWA_SW_JS.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/javascript; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/icon.svg":
            body = PWA_ICON_SVG.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "image/svg+xml; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path in ("/icon-192.png", "/icon-512.png"):
            sz = 192 if "192" in parsed.path else 512
            if sz not in _ICON_PNG_CACHE:
                _ICON_PNG_CACHE[sz] = _make_app_icon_png(sz)
            body = _ICON_PNG_CACHE[sz]
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "image/png")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path in ("/", "/brainstorm", "/diagrams", "/planner", "/batches", "/prompts", "/catalysts", "/bookmarks"):
            body = UNIFIED_APP_PAGE.encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/info":
            self._send_json(HTTPStatus.OK, {
                "share_url": self.share_url,
                "hostname": socket.gethostname(),
                "is_localhost": self._is_localhost(),
                "auth_enabled": bool(self.auth_password),
            })
            return

        if parsed.path == "/api/import/browser-profiles":
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can inspect local browser profiles"})
                return
            profiles = discover_browser_profiles()
            self._send_json(HTTPStatus.OK, [
                {"browser": p["browser"], "browser_label": p["browser_label"], "profile": p["profile"]}
                for p in profiles
            ])
            return

        if parsed.path == "/api/qr.svg":
            qs = parse_qs(parsed.query)
            text = (qs.get("text") or [self.share_url])[0].strip() or self.share_url
            body = generate_qr_svg(text, scale=6, border=4).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "image/svg+xml; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/catalysts/export":
            qs = parse_qs(parsed.query)
            fmt = (qs.get("format") or ["json"])[0]
            body, ctype, fname = build_catalysts_export(self.catalyst_db_path, fmt)
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/catalysts":
            self._send_json(HTTPStatus.OK, fetch_catalysts_payload(self.catalyst_db_path))
            return

        if parsed.path == "/api/workspace/version":
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    row = conn.execute(
                        "SELECT version, updated_at FROM workspace_state WHERE key = 'default'"
                    ).fetchone()
                finally:
                    conn.close()
            if not row:
                self._send_json(HTTPStatus.OK, {"exists": False, "version": 0, "updated_at": ""})
            else:
                self._send_json(HTTPStatus.OK, {
                    "exists": True,
                    "version": row["version"],
                    "updated_at": row["updated_at"],
                })
            return

        if parsed.path == "/api/workspace":
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    row = conn.execute(
                        "SELECT value_json, version, updated_at FROM workspace_state WHERE key = 'default'"
                    ).fetchone()
                finally:
                    conn.close()
            if not row:
                self._send_json(HTTPStatus.OK, {"exists": False, "version": 0, "updated_at": "", "data": None})
            else:
                try:
                    data_obj = json.loads(row["value_json"])
                except json.JSONDecodeError:
                    data_obj = None
                self._send_json(HTTPStatus.OK, {
                    "exists": True,
                    "version": row["version"],
                    "updated_at": row["updated_at"],
                    "data": data_obj,
                })
            return

        if parsed.path == "/api/files":
            self._send_json(HTTPStatus.OK, list_workspace_files())
            return

        if parsed.path == "/api/files/read":
            qs = parse_qs(parsed.query)
            kind = (qs.get("kind") or [""])[0]
            name = (qs.get("name") or [""])[0]
            loc = (qs.get("loc") or ["folder"])[0]
            fp = safe_workspace_file(kind, name, loc)
            if not fp or not os.path.isfile(fp):
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "File not found"})
                return
            try:
                with open(fp, "r", encoding="utf-8") as f:
                    content = f.read()
                st = os.stat(fp)
                self._send_json(HTTPStatus.OK, {"name": name, "kind": kind, "loc": loc, "content": content, "mtime": int(st.st_mtime * 1000)})
            except OSError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return

        if parsed.path == "/api/bookmarks":
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    rows = conn.execute("SELECT * FROM bookmarks ORDER BY pinned DESC, id DESC").fetchall()
                    self._send_json(HTTPStatus.OK, [row_to_bookmark(r) for r in rows])
                finally:
                    conn.close()
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})

    def do_POST(self):
        parsed = urlparse(self.path)

        if parsed.path == "/api/auth/login":
            if not self.auth_password:
                self._send_json(HTTPStatus.OK, {"ok": True, "auth_enabled": False})
                return
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            supplied = str(data.get("password") or "")
            if not hmac.compare_digest(supplied.encode("utf-8"), self.auth_password.encode("utf-8")):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Incorrect password."})
                return
            token = secrets.token_urlsafe(32)
            th = self._hash_token(token)
            now = datetime.now(timezone.utc).isoformat(timespec="seconds")
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    conn.execute("INSERT OR REPLACE INTO sessions (token_hash, created_at) VALUES (?, ?)", (th, now))
                    conn.commit()
                finally:
                    conn.close()
            cookie = f"{SESSION_COOKIE_NAME}={token}; Path=/; HttpOnly; SameSite=Lax; Max-Age=2592000"
            if self._is_https_request():
                cookie += "; Secure"
            body = json.dumps({"ok": True}).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Set-Cookie", cookie)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/auth/logout":
            token = self._get_session_token()
            if token:
                th = self._hash_token(token)
                with DB_LOCK:
                    conn = get_connection(self.db_path)
                    try:
                        conn.execute("DELETE FROM sessions WHERE token_hash = ?", (th,))
                        conn.commit()
                    finally:
                        conn.close()
            cookie = f"{SESSION_COOKIE_NAME}=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0"
            if self._is_https_request():
                cookie += "; Secure"
            body = json.dumps({"ok": True}).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Set-Cookie", cookie)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if not self._require_auth(parsed.path):
            return

        if parsed.path == "/api/import/preview-browser":
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can read local browser bookmarks"})
                return
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            matches = [
                p for p in discover_browser_profiles()
                if p["browser"] == data.get("browser", "") and p["profile"] == data.get("profile", "")
            ]
            if not matches:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Browser profile not found"})
                return
            try:
                with open(matches[0]["path"], "r", encoding="utf-8") as f:
                    items = parse_chromium_bookmarks_json(f.read(), matches[0]["browser_label"])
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
            try:
                items = parse_bookmark_content(data.get("content") or "", data.get("filename") or "Browser File")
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
            added_by = (data.get("added_by") or "Team").strip() or "Team"
            cat_override = (data.get("category_override") or "").strip()
            created_at = datetime.now(timezone.utc).isoformat()
            added_count = 0
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    for it in data.get("items") or []:
                        title = (it.get("title") or "").strip()
                        targets = normalize_targets(it)
                        if not title or not targets:
                            continue
                        conn.execute(
                            """
                            INSERT INTO bookmarks (title, target, type, category, tags, description, added_by, targets_json, created_at)
                            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                            """,
                            (
                                title,
                                targets[0]["target"],
                                targets[0]["type"],
                                cat_override or (it.get("category") or "General").strip(),
                                (it.get("tags") or "").strip(),
                                (it.get("description") or "").strip(),
                                added_by,
                                json.dumps(targets),
                                created_at,
                            ),
                        )
                        added_count += 1
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(HTTPStatus.CREATED, {"added_count": added_count})
            return

        if parsed.path == "/api/workspace":
            self._handle_save_workspace()
            return

        msync = re.match(r"^/api/catalysts/companies/(\d+)/sync-checklist$", parsed.path)
        if msync:
            cid = int(msync.group(1))
            now = datetime.now().isoformat(timespec="seconds")
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    row = conn.execute("SELECT company_notes FROM companies WHERE id=?", (cid,)).fetchone()
                    if not row:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Company not found"})
                        return
                    created_count = _sync_checklist_to_catalysts(conn, cid, row["company_notes"] or "", now)
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(HTTPStatus.OK, {"ok": True, "id": cid, "created_checkpoints": created_count})
            return

        if parsed.path == "/api/catalysts/import":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            companies = data.get("companies")
            if not isinstance(companies, list):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Expected JSON object with 'companies' list"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            added_cos = 0
            added_items = 0
            added_updates = 0
            skipped_cos = 0
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    existing = {
                        (r["name"] or "").strip().lower()
                        for r in conn.execute("SELECT name FROM companies").fetchall()
                    }
                    for c in companies:
                        if not isinstance(c, dict):
                            continue
                        name = (c.get("name") or "").strip()
                        if not name:
                            continue
                        if name.lower() in existing:
                            skipped_cos += 1
                            continue
                        sc = c.get("scorecard") if isinstance(c.get("scorecard"), dict) else {}
                        sc_json = json.dumps(sc) if sc else (c.get("scorecard_json") or "{}")
                        cur = conn.execute(
                            """
                            INSERT INTO companies (name, ticker, sector, score, conviction, status, dated_catalysts, capacity_drivers, company_notes, notes_updated_at, scorecard_json, created_at, updated_at)
                            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                            """,
                            (
                                name,
                                (c.get("ticker") or "").strip().upper(),
                                (c.get("sector") or "").strip(),
                                int(c.get("score") or 0),
                                (c.get("conviction") or "High").strip(),
                                (c.get("status") or "On Track").strip(),
                                (c.get("dated_catalysts") or "").strip(),
                                (c.get("capacity_drivers") or "").strip(),
                                str(c.get("company_notes") or ""),
                                str(c.get("notes_updated_at") or ""),
                                sc_json,
                                now, now,
                            ),
                        )
                        cid = cur.lastrowid
                        existing.add(name.lower())
                        added_cos += 1
                        for it in (c.get("items") or []):
                            if not isinstance(it, dict) or not (it.get("title") or "").strip():
                                continue
                            conn.execute(
                                """
                                INSERT INTO catalysts (company_id, target_quarter, title, category, target_metric, actual_value, status, due_date, created_at, updated_at)
                                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                                """,
                                (
                                    cid,
                                    (it.get("target_quarter") or "").strip(),
                                    (it.get("title") or "").strip(),
                                    (it.get("category") or "Pipeline").strip(),
                                    (it.get("target_metric") or "").strip(),
                                    (it.get("actual_value") or "").strip(),
                                    (it.get("status") or "Pending").strip(),
                                    (it.get("due_date") or "").strip(),
                                    now, now,
                                ),
                            )
                            added_items += 1
                        for u in (c.get("updates") or []):
                            if not isinstance(u, dict) or not (u.get("summary") or "").strip():
                                continue
                            conn.execute(
                                """
                                INSERT INTO catalyst_updates (company_id, quarter, entry_date, summary, verdict, created_at)
                                VALUES (?, ?, ?, ?, ?, ?)
                                """,
                                (
                                    cid,
                                    (u.get("quarter") or "").strip(),
                                    (u.get("entry_date") or datetime.now().strftime("%Y-%m-%d")).strip(),
                                    (u.get("summary") or "").strip(),
                                    (u.get("verdict") or "On Track").strip(),
                                    now,
                                ),
                            )
                            added_updates += 1
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(HTTPStatus.CREATED, {
                "ok": True,
                "added_companies": added_cos,
                "skipped_companies": skipped_cos,
                "added_items": added_items,
                "added_updates": added_updates,
            })
            return

        if parsed.path == "/api/catalysts/companies":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            name = (data.get("name") or "").strip()
            if not name:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Company name is required"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            sc = data.get("scorecard")
            sc_json = json.dumps(sc) if isinstance(sc, dict) else "{}"
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO companies (name, ticker, sector, score, conviction, status, dated_catalysts, capacity_drivers, company_notes, scorecard_json, created_at, updated_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            name,
                            (data.get("ticker") or "").strip().upper(),
                            (data.get("sector") or "").strip(),
                            int(data.get("score") or 0),
                            (data.get("conviction") or "High").strip(),
                            (data.get("status") or "On Track").strip(),
                            (data.get("dated_catalysts") or "").strip(),
                            (data.get("capacity_drivers") or "").strip(),
                            (data.get("company_notes") or ""),
                            sc_json,
                            now, now,
                        ),
                    )
                    conn.commit()
                    cid = cur.lastrowid
                finally:
                    conn.close()
            self._send_json(HTTPStatus.CREATED, {"id": cid})
            return

        if parsed.path == "/api/catalysts/items":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            company_id = int(data.get("company_id") or 0)
            title = (data.get("title") or "").strip()
            if not company_id or not title:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "company_id and title are required"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO catalysts (company_id, target_quarter, title, category, target_metric, actual_value, status, due_date, created_at, updated_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            company_id,
                            (data.get("target_quarter") or "").strip(),
                            title,
                            (data.get("category") or "Pipeline").strip(),
                            (data.get("target_metric") or "").strip(),
                            (data.get("actual_value") or "").strip(),
                            (data.get("status") or "Pending").strip(),
                            (data.get("due_date") or "").strip(),
                            now, now,
                        ),
                    )
                    conn.commit()
                    iid = cur.lastrowid
                finally:
                    conn.close()
            self._send_json(HTTPStatus.CREATED, {"id": iid})
            return

        if parsed.path == "/api/catalysts/updates":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            company_id = int(data.get("company_id") or 0)
            summary = (data.get("summary") or "").strip()
            if not company_id or not summary:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "company_id and summary are required"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            entry_date = (data.get("entry_date") or datetime.now().strftime("%Y-%m-%d")).strip()
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO catalyst_updates (company_id, quarter, entry_date, summary, verdict, created_at)
                        VALUES (?, ?, ?, ?, ?, ?)
                        """,
                        (company_id, (data.get("quarter") or "").strip(), entry_date, summary, (data.get("verdict") or "On Track").strip(), now),
                    )
                    conn.execute("UPDATE companies SET updated_at = ? WHERE id = ?", (now, company_id))
                    conn.commit()
                    uid = cur.lastrowid
                finally:
                    conn.close()
            self._send_json(HTTPStatus.CREATED, {"id": uid})
            return

        if parsed.path == "/api/files/save":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            kind = (data.get("kind") or "").strip()
            name = (data.get("name") or "").strip()
            content = data.get("content")
            if content is None:
                content = ""
            ensure_workspace_dirs()
            fp = safe_workspace_file(kind, name, "folder")
            if not fp:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid file kind or filename"})
                return
            try:
                with open(fp, "w", encoding="utf-8") as f:
                    f.write(str(content))
                st = os.stat(fp)
                self._send_json(HTTPStatus.OK, {"name": name, "kind": kind, "size": st.st_size, "mtime": int(st.st_mtime * 1000)})
            except OSError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return

        if parsed.path == "/api/bookmarks":
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            title = (data.get("title") or "").strip()
            targets = normalize_targets(data)
            if not title or not targets:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "title and at least one target are required"})
                return
            created_at = datetime.now(timezone.utc).isoformat()
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    cur = conn.execute(
                        """
                        INSERT INTO bookmarks (title, target, type, category, tags, description, added_by, pinned, targets_json, created_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            title,
                            targets[0]["target"],
                            targets[0]["type"],
                            (data.get("category") or "General").strip(),
                            (data.get("tags") or "").strip(),
                            (data.get("description") or "").strip(),
                            (data.get("added_by") or "Team").strip(),
                            1 if data.get("pinned") else 0,
                            json.dumps(targets),
                            created_at,
                        ),
                    )
                    conn.commit()
                    row = conn.execute("SELECT * FROM bookmarks WHERE id = ?", (cur.lastrowid,)).fetchone()
                    self._send_json(HTTPStatus.CREATED, row_to_bookmark(row))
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
                    self._send_json(HTTPStatus.OK, row_to_bookmark(updated))
                finally:
                    conn.close()
            return

        m_open = re.match(r"^/api/bookmarks/(\d+)/open$", parsed.path)
        if m_open:
            if not self._is_localhost():
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only host machine can open local paths"})
                return
            bm_id = int(m_open.group(1))
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                data = {}
            with DB_LOCK:
                conn = get_connection(self.db_path)
                try:
                    row = conn.execute("SELECT * FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                finally:
                    conn.close()
            if not row:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                return
            bm = row_to_bookmark(row)
            chosen_target = (data.get("target") or "").strip()
            if not chosen_target:
                idx = int(data.get("target_index") or 0)
                ts = bm["targets"]
                chosen_target = ts[idx]["target"] if 0 <= idx < len(ts) else bm["target"]
            try:
                if sys.platform == "win32":
                    os.startfile(chosen_target)  # noqa: S606
                else:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Local open is supported on Windows hosts"})
                    return
                self._send_json(HTTPStatus.OK, {"status": "opened", "target": chosen_target})
            except OSError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Not found"})

    def _handle_save_workspace(self):
        try:
            data = self._read_json()
        except json.JSONDecodeError:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
            return
        if not isinstance(data, dict):
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Workspace payload must be a JSON object"})
            return
        now = datetime.now().isoformat(timespec="seconds")
        payload_json = json.dumps(data, ensure_ascii=False)
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                row = conn.execute(
                    "SELECT version FROM workspace_state WHERE key = 'default'"
                ).fetchone()
                new_ver = (row["version"] + 1) if row else 1
                conn.execute(
                    """
                    INSERT INTO workspace_state (key, value_json, version, updated_at)
                    VALUES ('default', ?, ?, ?)
                    ON CONFLICT(key) DO UPDATE SET
                        value_json = excluded.value_json,
                        version = excluded.version,
                        updated_at = excluded.updated_at
                    """,
                    (payload_json, new_ver, now),
                )
                conn.commit()
            finally:
                conn.close()
        self._send_json(HTTPStatus.OK, {"ok": True, "version": new_ver, "updated_at": now})

    def do_PUT(self):
        parsed = urlparse(self.path)
        if not self._require_auth(parsed.path):
            return
        if parsed.path == "/api/workspace":
            self._handle_save_workspace()
            return
        mcn = re.match(r"^/api/catalysts/companies/(\d+)/notes$", parsed.path)
        if mcn:
            cid = int(mcn.group(1))
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            now_dt = datetime.now()
            now = now_dt.isoformat(timespec="seconds")
            raw_notes = data.get("company_notes")
            if raw_notes is None:
                raw_notes = ""
            stamped_notes = _stamp_company_notes_date(str(raw_notes), now_dt)
            sync_flag = data.get("sync_checklist", True)
            created_count = 0
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    cur = conn.execute(
                        "UPDATE companies SET company_notes=?, notes_updated_at=?, updated_at=? WHERE id=?",
                        (stamped_notes, now if stamped_notes else "", now, cid),
                    )
                    if cur.rowcount == 0:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Company not found"})
                        return
                    if sync_flag and stamped_notes:
                        created_count = _sync_checklist_to_catalysts(conn, cid, stamped_notes, now)
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(HTTPStatus.OK, {
                "ok": True,
                "id": cid,
                "company_notes": stamped_notes,
                "notes_updated_at": now if stamped_notes else "",
                "created_checkpoints": created_count,
            })
            return

        mc = re.match(r"^/api/catalysts/companies/(\d+)$", parsed.path)
        if mc:
            cid = int(mc.group(1))
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    existing_row = conn.execute("SELECT scorecard_json FROM companies WHERE id=?", (cid,)).fetchone()
                    if not existing_row:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Company not found"})
                        return
                    sc = data.get("scorecard")
                    sc_json = json.dumps(sc) if isinstance(sc, dict) else (existing_row["scorecard_json"] or "{}")
                    if "company_notes" in data:
                        cur = conn.execute(
                            """
                            UPDATE companies SET name=?, ticker=?, sector=?, score=?, conviction=?, status=?,
                                dated_catalysts=?, capacity_drivers=?, company_notes=?, scorecard_json=?, updated_at=?
                            WHERE id=?
                            """,
                            (
                                (data.get("name") or "").strip(),
                                (data.get("ticker") or "").strip().upper(),
                                (data.get("sector") or "").strip(),
                                int(data.get("score") or 0),
                                (data.get("conviction") or "High").strip(),
                                (data.get("status") or "On Track").strip(),
                                (data.get("dated_catalysts") or "").strip(),
                                (data.get("capacity_drivers") or "").strip(),
                                str(data.get("company_notes") or ""),
                                sc_json,
                                now, cid,
                            ),
                        )
                    else:
                        cur = conn.execute(
                            """
                            UPDATE companies SET name=?, ticker=?, sector=?, score=?, conviction=?, status=?,
                                dated_catalysts=?, capacity_drivers=?, scorecard_json=?, updated_at=?
                            WHERE id=?
                            """,
                            (
                                (data.get("name") or "").strip(),
                                (data.get("ticker") or "").strip().upper(),
                                (data.get("sector") or "").strip(),
                                int(data.get("score") or 0),
                                (data.get("conviction") or "High").strip(),
                                (data.get("status") or "On Track").strip(),
                                (data.get("dated_catalysts") or "").strip(),
                                (data.get("capacity_drivers") or "").strip(),
                                sc_json,
                                now, cid,
                            ),
                        )
                    conn.commit()
                    if cur.rowcount == 0:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Company not found"})
                        return
                finally:
                    conn.close()
            self._send_json(HTTPStatus.OK, {"ok": True, "id": cid})
            return

        mi = re.match(r"^/api/catalysts/items/(\d+)$", parsed.path)
        if mi:
            iid = int(mi.group(1))
            try:
                data = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            now = datetime.now().isoformat(timespec="seconds")
            with CATALYST_DB_LOCK:
                conn = get_catalyst_connection(self.catalyst_db_path)
                try:
                    row = conn.execute("SELECT * FROM catalysts WHERE id = ?", (iid,)).fetchone()
                    if not row:
                        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Catalyst item not found"})
                        return
                    conn.execute(
                        """
                        UPDATE catalysts SET target_quarter=?, title=?, category=?, target_metric=?,
                            actual_value=?, status=?, due_date=?, updated_at=?
                        WHERE id=?
                        """,
                        (
                            (data.get("target_quarter") if "target_quarter" in data else row["target_quarter"]).strip(),
                            (data.get("title") if "title" in data else row["title"]).strip(),
                            (data.get("category") if "category" in data else row["category"]).strip(),
                            (data.get("target_metric") if "target_metric" in data else row["target_metric"]).strip(),
                            (data.get("actual_value") if "actual_value" in data else row["actual_value"]).strip(),
                            (data.get("status") if "status" in data else row["status"]).strip(),
                            (data.get("due_date") if "due_date" in data else row["due_date"]).strip(),
                            now, iid,
                        ),
                    )
                    conn.commit()
                finally:
                    conn.close()
            self._send_json(HTTPStatus.OK, {"ok": True, "id": iid})
            return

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
        targets = normalize_targets(data)
        if not title or not targets:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "title and at least one target are required"})
            return
        with DB_LOCK:
            conn = get_connection(self.db_path)
            try:
                if "pinned" in data:
                    cur = conn.execute(
                        """
                        UPDATE bookmarks
                        SET title = ?, target = ?, type = ?, category = ?, tags = ?, description = ?, added_by = ?, pinned = ?, targets_json = ?
                        WHERE id = ?
                        """,
                        (
                            title, targets[0]["target"], targets[0]["type"],
                            (data.get("category") or "General").strip(),
                            (data.get("tags") or "").strip(),
                            (data.get("description") or "").strip(),
                            (data.get("added_by") or "Team").strip(),
                            1 if data.get("pinned") else 0,
                            json.dumps(targets),
                            bm_id,
                        ),
                    )
                else:
                    cur = conn.execute(
                        """
                        UPDATE bookmarks
                        SET title = ?, target = ?, type = ?, category = ?, tags = ?, description = ?, added_by = ?, targets_json = ?
                        WHERE id = ?
                        """,
                        (
                            title, targets[0]["target"], targets[0]["type"],
                            (data.get("category") or "General").strip(),
                            (data.get("tags") or "").strip(),
                            (data.get("description") or "").strip(),
                            (data.get("added_by") or "Team").strip(),
                            json.dumps(targets),
                            bm_id,
                        ),
                    )
                conn.commit()
                if cur.rowcount == 0:
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "Bookmark not found"})
                    return
                row = conn.execute("SELECT * FROM bookmarks WHERE id = ?", (bm_id,)).fetchone()
                self._send_json(HTTPStatus.OK, row_to_bookmark(row))
            finally:
                conn.close()

    def do_DELETE(self):
        parsed = urlparse(self.path)
        if not self._require_auth(parsed.path):
            return
        if parsed.path == "/api/files":
            qs = parse_qs(parsed.query)
            kind = (qs.get("kind") or [""])[0]
            name = (qs.get("name") or [""])[0]
            loc = (qs.get("loc") or ["folder"])[0]
            fp = safe_workspace_file(kind, name, loc)
            if not fp or not os.path.isfile(fp):
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "File not found"})
                return
            try:
                os.remove(fp)
                self._send_json(HTTPStatus.OK, {"deleted": name})
            except OSError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})
            return
        for pat, tbl in (
            (r"^/api/catalysts/companies/(\d+)$", "companies"),
            (r"^/api/catalysts/items/(\d+)$", "catalysts"),
            (r"^/api/catalysts/updates/(\d+)$", "catalyst_updates"),
        ):
            mm = re.match(pat, parsed.path)
            if mm:
                rid = int(mm.group(1))
                with CATALYST_DB_LOCK:
                    conn = get_catalyst_connection(self.catalyst_db_path)
                    try:
                        cur = conn.execute(f"DELETE FROM {tbl} WHERE id = ?", (rid,))
                        conn.commit()
                        if cur.rowcount == 0:
                            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Record not found"})
                            return
                    finally:
                        conn.close()
                self._send_json(HTTPStatus.OK, {"deleted": rid})
                return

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


def run_server(
    host: str = "0.0.0.0",
    port: int = 8080,
    open_browser: bool = True,
    password: str = "",
    data_dir: str = "",
) -> None:
    global DATA_DIR, DB_PATH, CATALYST_DB_PATH, MINDMAPS_DIR, DIAGRAMS_DIR
    if data_dir:
        DATA_DIR = os.path.abspath(data_dir)
        DB_PATH = os.path.join(DATA_DIR, "bookmarks.db")
        CATALYST_DB_PATH = os.path.join(DATA_DIR, "catalysts.db")
        MINDMAPS_DIR = os.path.join(DATA_DIR, "mindmaps")
        DIAGRAMS_DIR = os.path.join(DATA_DIR, "diagrams")
    os.makedirs(DATA_DIR, exist_ok=True)
    ensure_workspace_dirs()
    init_db(DB_PATH)
    init_catalyst_db(CATALYST_DB_PATH)
    lan_ip = get_lan_ip()
    share_url = f"http://{lan_ip}:{port}"
    BookmarkHandler.share_url = share_url
    BookmarkHandler.db_path = DB_PATH
    BookmarkHandler.catalyst_db_path = CATALYST_DB_PATH
    BookmarkHandler.auth_password = password or ""

    server = ThreadingHTTPServer((host, port), BookmarkHandler)
    print("=" * 60)
    print("Task Studio (Unified Fast Edition) is running!")
    print(f"  Local URL : http://localhost:{port}")
    print(f"  Team Link : {share_url}")
    print(f"  Hostname  : http://{socket.gethostname()}:{port}")
    print(f"  Data Dir  : {DATA_DIR}")
    print(f"  Database  : {DB_PATH}")
    print(f"  Catalysts : {CATALYST_DB_PATH}")
    print(f"  Auth      : {'Password enabled' if BookmarkHandler.auth_password else 'Disabled (open access)'}")
    print("=" * 60)
    print("Press Ctrl+C to stop.")

    if open_browser:
        threading.Timer(0.6, lambda: webbrowser.open(f"http://localhost:{port}")).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down Task Studio...")
    finally:
        server.server_close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Unified self-hosted Mind Map, Diagrams, Time Planner & Team Bookmarks")
    parser.add_argument("--host", default=os.environ.get("APP_HOST", "0.0.0.0"), help="Host interface to bind (default: 0.0.0.0)")
    parser.add_argument("--port", type=int, default=int(os.environ.get("PORT", os.environ.get("APP_PORT", "8080"))), help="Port to listen on (default: 8080)")
    parser.add_argument("--data-dir", default=os.environ.get("APP_DATA_DIR", ""), help="Directory for bookmarks.db, mindmaps/, and diagrams/")
    parser.add_argument("--password", default=os.environ.get("APP_PASSWORD", ""), help="Enable password protection (or set APP_PASSWORD env var)")
    parser.add_argument("--no-browser", action="store_true", help="Do not auto-open browser on startup")
    args = parser.parse_args()
    run_server(
        host=args.host,
        port=args.port,
        open_browser=not args.no_browser,
        password=args.password,
        data_dir=args.data_dir,
    )