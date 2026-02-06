graph TD
    subgraph "Input"
        Batch[Real-Time Batch] -->|Protobuf| Orch[Orchestrator State Machine]
    end

    subgraph "Kafka Message Bus"
        T_Reval_Req[Topic: Reval Requests]
        T_TSM_Req[Topic: TSM Requests]
        T_VCS_Req[Topic: VCS Requests]
        
        T_Result[Topic: Calculation Results]
    end

    subgraph "Compute Grid (Consumers)"
        Orch -->|Publish| T_Reval_Req
        Orch -->|Publish| T_TSM_Req
        Orch -->|Publish| T_VCS_Req

        T_Reval_Req -->|Consume| Reval[Reval Service]
        T_TSM_Req -->|Consume| TSM[TSM Service]
        T_VCS_Req -->|Consume| VCS[VCS Service]

        Reval -->|Pub Result| T_Result
        TSM -->|Pub Result| T_Result
        VCS -->|Pub Result| T_Result
    end

    subgraph "Completion"
        T_Result -->|Consume Results| Orch
        Orch -->|Check: All Parts Recvd?| DB[(Redis State Store)]
        Orch -->|Yes: Send to MPC| MPC[MPC Aggregator]
    end
