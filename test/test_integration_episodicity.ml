(** Integration tests for episodicity analysis on litmus test files *)

open Lwt.Syntax

(* Resolve the corpus from the project root (Test_integration_root). *)
let () = Test_integration_root.enter ()

(* Configuration *)
let episodicity_dir = "programs/episodicity"

(* Read all .lit files from directory *)
let read_litmus_files dir =
  let rec read_dir_recursive path =
    try
      let files = Sys.readdir path in
        List.concat
          (Array.to_list files
          |> List.map (fun f ->
              let full_path = Filename.concat path f in
                if Sys.is_directory full_path then read_dir_recursive full_path
                else if Filename.check_suffix f ".lit" then [ full_path ]
                else []
          )
          )
    with Sys_error msg ->
      Printf.eprintf "Error reading directory %s: %s\n" path msg;
      []
  in
    read_dir_recursive dir

(* Parse episodicity results from CLI output *)
type condition_result = {
  condition_num : int;
  satisfied : bool;
  violation_count : int;
}

type episodicity_result = {
  loop_id : int;
  is_episodic : bool;
  conditions : condition_result list;
  bisection_left_lines : int list;
      (* Source lines of the events the reported bisection moves to the end of
         the iteration; empty for the trivial bisection *)
}

(* Name a parsed condition the way the paper and the analysis logs do, e.g.
   "branching condition (3)", so the test output reads as the definition does.
   Falls back to the bare index should the analysis ever report a condition
   this test does not know about. *)
let describe_condition_num n =
  match Episodicity.condition_of_index n with
  | Some kind -> Episodicity.describe_condition kind
  | None -> Printf.sprintf "condition (%d)" n

(* "1 violation" / "3 violations". *)
let violation_count_phrase n =
  Printf.sprintf "%d %s" n (if n = 1 then "violation" else "violations")

let parse_episodicity_output output_lines =
  let results = ref [] in
  (* Every loop the summary line names, whether or not the structured dump that
     follows carries a block for it. A loop the analysis could not get a
     bisection for is reported there and nowhere else. *)
  let summary = ref [] in
  let current_loop_id = ref None in
  let current_is_episodic = ref false in
  let current_conditions = ref [] in
  let current_bisection_left = ref [] in
  let in_bisection_left = ref false in

  (* The summary is one line carrying every loop -- "Episodic: 2: false; 3:
     false; 1: false;" -- so it has to be scanned to the end. Reading only the
     first match dropped every loop after it, which went unnoticed while the
     structured dump below happened to carry a block for each. *)
  let parse_episodic_line line =
    try
      let regexp = Str.regexp "\\([0-9]+\\): \\(true\\|false\\)" in
      let rec scan from acc =
        match Str.search_forward regexp line from with
        | exception Not_found -> List.rev acc
        | pos ->
            let loop_id = int_of_string (Str.matched_group 1 line) in
            let is_episodic = Str.matched_group 2 line = "true" in
              Printf.printf "[DEBUG] Parsed episodic line: Loop %d = %b\n"
                loop_id is_episodic;
              scan (pos + 1) ((loop_id, is_episodic) :: acc)
      in
        if Str.string_match (Str.regexp ".*Episodic:") line 0 then
          match scan 0 [] with
          | [] -> None
          | pairs -> Some pairs
        else None
    with _ -> None
  in

  let parse_loop_id_line line =
    (* Match: "loop_id = 1;" *)
    try
      let regexp = Str.regexp "loop_id = \\([0-9]+\\)" in
        try
          let _ = Str.search_forward regexp line 0 in
          let loop_id = int_of_string (Str.matched_group 1 line) in
            Printf.printf "[DEBUG] Parsed loop_id: %d\n" loop_id;
            Some loop_id
        with Not_found -> None
    with _ -> None
  in

  let parse_condition_satisfied line =
    (* Match: "condition1 =" followed by "{ Context.satisfied = false;" *)
    (* This is a multi-line structure, we'll just track condition numbers *)
    try
      let regexp = Str.regexp "condition\\([0-9]+\\) =" in
        try
          let _ = Str.search_forward regexp line 0 in
          let cond_num = int_of_string (Str.matched_group 1 line) in
            Printf.printf "[DEBUG] Found the %s\n"
              (describe_condition_num cond_num);
            Some cond_num
        with Not_found -> None
    with _ -> None
  in

  let parse_satisfied_value line =
    (* Match: "satisfied = false;" or "satisfied = true;" *)
    try
      let regexp = Str.regexp "satisfied = \\(true\\|false\\)" in
        try
          let _ = Str.search_forward regexp line 0 in
          let satisfied = Str.matched_group 1 line = "true" in
            Printf.printf "[DEBUG] Parsed satisfied: %b\n" satisfied;
            Some satisfied
        with Not_found -> None
    with _ -> None
  in

  let parse_is_episodic_value line =
    (* Match: "is_episodic = true" or "is_episodic = false" *)
    try
      let regexp = Str.regexp "is_episodic = \\(true\\|false\\)" in
        try
          let _ = Str.search_forward regexp line 0 in
          let is_episodic = Str.matched_group 1 line = "true" in
            Printf.printf "[DEBUG] Parsed is_episodic: %b\n" is_episodic;
            Some is_episodic
        with Not_found -> None
    with _ -> None
  in

  let parse_violations_count line =
    (* Match: "violations =" and count the violations in subsequent lines *)
    (* For now, just detect if there are violations *)
    try
      let has_violations =
        Str.string_match (Str.regexp ".*violations =") line 0
      in
        if has_violations then (
          Printf.printf "[DEBUG] Found violations section\n";
          Some ()
        )
        else None
    with _ -> None
  in

  let contains line sub =
    try
      ignore (Str.search_forward (Str.regexp_string sub) line 0);
      true
    with Not_found -> false
  in

  let parse_start_line line =
    try
      ignore (Str.search_forward (Str.regexp "start_line = \\([0-9]+\\)") line 0);
      Some (int_of_string (Str.matched_group 1 line))
    with Not_found -> None
  in

  (* State machine for parsing *)
  let in_condition = ref None in
  let condition_satisfied = ref true in
  let has_violations = ref false in

  let finalize_current_loop () =
    match !current_loop_id with
    | Some loop_id ->
        let result =
          {
            loop_id;
            is_episodic = !current_is_episodic;
            conditions = List.rev !current_conditions;
            bisection_left_lines = List.rev !current_bisection_left;
          }
        in
          results := result :: !results;
          current_loop_id := None;
          current_is_episodic := false;
          current_conditions := [];
          current_bisection_left := [];
          in_bisection_left := false;
          in_condition := None;
          condition_satisfied := true;
          has_violations := false
    | None -> ()
  in

  let finalize_current_condition () =
    match !in_condition with
    | Some cond_num ->
        let violation_count =
          if !has_violations && not !condition_satisfied then 1 else 0
        in
          current_conditions :=
            {
              condition_num = cond_num;
              satisfied = !condition_satisfied;
              violation_count;
            }
            :: !current_conditions;
          in_condition := None;
          condition_satisfied := true;
          has_violations := false
    | None -> ()
  in

  let rec process_lines = function
    | [] ->
        finalize_current_condition ();
        finalize_current_loop ();
        let parsed = List.rev !results in
        (* A loop the analysis could not bisect produces no block, only a
           verdict in the summary. Record it with no conditions rather than
           leaving it out, so an expectation for it fails on the verdict rather
           than on the loop being missing. *)
        let missing =
          List.filter_map
            (fun (loop_id, is_episodic) ->
              if List.exists (fun r -> r.loop_id = loop_id) parsed then None
              else
                Some
                  {
                    loop_id;
                    is_episodic;
                    conditions = [];
                    bisection_left_lines = [];
                  }
            )
            !summary
        in
        let final_results = parsed @ missing in
          Printf.printf "[DEBUG] Parsed %s\n"
            ( match List.length final_results with
            | 1 -> "1 loop result"
            | n -> Printf.sprintf "%d loop results" n
            );
          List.iter
            (fun r ->
              Printf.printf "[DEBUG]   Loop %d is %sepisodic (%s reported)\n"
                r.loop_id
                (if r.is_episodic then "" else "not ")
                ( match List.length r.conditions with
                | 1 -> "1 condition"
                | n -> Printf.sprintf "%d conditions" n
                );
              List.iter
                (fun c ->
                  Printf.printf "[DEBUG]     %-24s %s\n"
                    (describe_condition_num c.condition_num ^ ":")
                    ( if c.satisfied then "satisfied"
                      else
                        Printf.sprintf "violated (%s)"
                          (violation_count_phrase c.violation_count)
                    )
                )
                r.conditions
            )
            final_results;
          final_results
    | line :: rest when contains line "bisection_left =" ->
        (* The dump can put is_episodic on the same line, and an empty
           bisection_left closes on it too. *)
        Option.iter
          (fun is_episodic -> current_is_episodic := is_episodic)
          (parse_is_episodic_value line);
        in_bisection_left := not (contains line "bisection_left = []");
        process_lines rest
    | line :: rest when contains line "bisection_right =" ->
        in_bisection_left := false;
        process_lines rest
    | line :: rest when !in_bisection_left ->
        (* One event's span spreads over several lines; its start_line is the
           one to keep. *)
        ( match parse_start_line line with
        | Some n -> current_bisection_left := n :: !current_bisection_left
        | None -> ()
        );
        process_lines rest
    | line :: rest -> (
        (* Try parsing episodic line (simple format) *)
        match parse_episodic_line line with
        | Some pairs ->
            finalize_current_condition ();
            finalize_current_loop ();
            summary := !summary @ pairs;
            process_lines rest
        | None -> (
            (* Try parsing loop_id line (structured format) *)
            match parse_loop_id_line line with
            | Some loop_id ->
                (* Only finalize if we have a different loop_id *)
                ( match !current_loop_id with
                | Some current_id when current_id <> loop_id ->
                    finalize_current_condition ();
                    finalize_current_loop ()
                | None -> ()
                | _ -> ()
                );
                current_loop_id := Some loop_id;
                process_lines rest
            | None -> (
                (* Try parsing condition declaration *)
                match parse_condition_satisfied line with
                | Some cond_num ->
                    finalize_current_condition ();
                    in_condition := Some cond_num;
                    (* Reset state for new condition *)
                    condition_satisfied := true;
                    has_violations := false;
                    process_lines rest
                | None -> (
                    (* Try parsing satisfied value *)
                    match parse_satisfied_value line with
                    | Some satisfied ->
                        condition_satisfied := satisfied;
                        process_lines rest
                    | None -> (
                        (* Try parsing is_episodic value *)
                        match parse_is_episodic_value line with
                        | Some is_episodic ->
                            current_is_episodic := is_episodic;
                            process_lines rest
                        | None -> (
                            (* Try parsing violations *)
                            match parse_violations_count line with
                            | Some () ->
                                has_violations := true;
                                process_lines rest
                            | None -> process_lines rest
                          )
                      )
                  )
              )
          )
      )
  in
    process_lines output_lines

(* How long one program gets before the suite gives up on it.

   This is here to turn a program that has stopped terminating into a failing
   test, not to police how long a working one takes, so the default leaves a
   wide margin: the slowest fixture, hp-1, takes about 25 s, and a cold
   [dune exec] has to build first. Override with MORDOR_EPISODICITY_TIMEOUT,
   in seconds. *)
let episodicity_timeout =
  match Sys.getenv_opt "MORDOR_EPISODICITY_TIMEOUT" with
  | Some s -> (
      match float_of_string_opt s with
      | Some t when t > 0. -> t
      | _ -> 300.
    )
  | None -> 300.

(* What became of a run: the command's exit status, or the deadline passing. *)
type run_outcome = Exited of int | Timed_out of float

(* waitpid and read report EINTR to a process that catches a signal; neither
   means the operation failed. *)
let rec waitpid_no_eintr pid =
  try snd (Unix.waitpid [] pid)
  with Unix.Unix_error (Unix.EINTR, _, _) -> waitpid_no_eintr pid

(* Split captured output the way input_line did: no empty line for the newline
   that terminates the last one. *)
let lines_of buffer =
  let s = Buffer.contents buffer in
  let s =
    if String.length s > 0 && s.[String.length s - 1] = '\n' then
      String.sub s 0 (String.length s - 1)
    else s
  in
    if s = "" then [] else String.split_on_char '\n' s

(* Run [cmd] under /bin/sh with its output captured, giving up after [timeout]
   seconds and returning what was read up to that point.

   The child puts itself in a new session before it execs, so that giving up
   can signal the whole group. [cmd] is a [dune exec]: killing the shell alone
   would leave the mordor process it started running, and — still holding the
   write end of the pipe — the read would not even end. *)
let run_capture ~timeout cmd =
  let read_fd, write_fd = Unix.pipe () in
  let pid = Unix.fork () in
    if pid = 0 then (
      (* Child. Anything that goes wrong here exits rather than unwinding into
         a second copy of the test runner. *)
      ( try
          Unix.close read_fd;
          ignore (Unix.setsid ());
          Unix.dup2 write_fd Unix.stdout;
          Unix.dup2 write_fd Unix.stderr;
          Unix.close write_fd;
          Unix.execv "/bin/sh" [| "/bin/sh"; "-c"; cmd |]
        with _ -> ()
      );
      exit 127
    );
    Unix.close write_fd;
    let buffer = Buffer.create 65536 in
    let chunk = Bytes.create 65536 in
    let deadline = Unix.gettimeofday () +. timeout in
    let rec drain () =
      let remaining = deadline -. Unix.gettimeofday () in
        if remaining <= 0. then `Deadline
        else
          match Unix.select [ read_fd ] [] [] remaining with
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> drain ()
          | [], _, _ -> `Deadline
          | _ -> (
              match Unix.read read_fd chunk 0 (Bytes.length chunk) with
              | exception Unix.Unix_error (Unix.EINTR, _, _) -> drain ()
              | 0 -> `Eof
              | n ->
                  Buffer.add_subbytes buffer chunk 0 n;
                  drain ()
            )
    in
    let verdict = drain () in
      Unix.close read_fd;
      let outcome =
        match verdict with
        | `Eof -> (
            match waitpid_no_eintr pid with
            | Unix.WEXITED code -> Exited code
            | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> Exited (-1)
          )
        | `Deadline ->
            (* Negative pid: the session the child made for itself, so mordor
               goes with the shell that started it. *)
            (try Unix.kill (-pid) Sys.sigkill with Unix.Unix_error _ -> ());
            ignore (waitpid_no_eintr pid);
            Timed_out timeout
      in
        (outcome, lines_of buffer)

(* Execute CLI command and capture result *)
let run_cli_episodicity filepath =
  (* Use dune exec to ensure we can find the executable regardless of context *)
  let cmd =
    Printf.sprintf
      "dune exec mordor -- episodicity --step-counter 2 --single \"%s\" 2>&1"
      filepath
  in
    run_capture ~timeout:episodicity_timeout cmd

(* Report the run itself, before anything is parsed out of it.

   A program that stops finishing fails its own test here and lets the rest of
   the suite run, which is the point of the deadline: hp-1 was held out of the
   suite entirely while its analysis did not terminate, because the alternative
   was a suite that hung. The tail of the output says how far it got. *)
let check_run_completed filepath (outcome, output) =
  match outcome with
  | Exited code ->
      Alcotest.(check int)
        (Printf.sprintf "CLI should exit successfully for %s" filepath)
        0 code
  | Timed_out seconds ->
      let tail =
        let n = List.length output in
          List.filteri (fun i _ -> i >= n - 10) output |> String.concat "\n"
      in
        Alcotest.fail
          (Printf.sprintf
             "%s: episodicity analysis did not finish within %.0f s (raise \
              MORDOR_EPISODICITY_TIMEOUT to allow longer). Last lines of \
              output:\n\
              %s"
             filepath seconds tail
          )

(* Per-loop expectation: check a specific loop by its id *)
type loop_expectation = {
  loop_id : int;
  expected_episodic : bool;
  expected_failing_conditions : int list;
      (* Condition numbers expected to fail for this loop *)
  expected_bisection_left_lines : int list option;
      (* Source lines of the events the reported bisection moves to the end of
         the iteration, when the boundary matters; None leaves it unchecked *)
}

(* Test specification type *)
type episodicity_test_spec = {
  filepath : string;
  loop_expectations : loop_expectation list;
      (* Per-loop expectations; loops not listed are not checked *)
  description : string;
}

(* Convenience constructors *)

(* Single-loop file where the one loop should be episodic *)
let single_episodic filepath description =
  {
    filepath;
    loop_expectations =
      [
        {
          loop_id = 1;
          expected_episodic = true;
          expected_failing_conditions = [];
          expected_bisection_left_lines = None;
        };
      ];
    description;
  }

(* Single-loop file where the one loop fails *)
let single_failing filepath failing_conditions description =
  {
    filepath;
    loop_expectations =
      [
        {
          loop_id = 1;
          expected_episodic = false;
          expected_failing_conditions = failing_conditions;
          expected_bisection_left_lines = None;
        };
      ];
    description;
  }

(* Predefined test specifications *)
let test_specifications =
  [
    (* register condition *)
    single_failing "programs/episodicity/register_condition/fail.lit" [ 1 ]
      "Register condition failure - loop reads pre-loop symbol without \
       separation";
    (* branch condition *)
    single_failing "programs/episodicity/branch_condition/fail.lit" [ 3 ]
      "Branch condition failure - constrains pre-loop symbol";
    (* Condition 3 alone. It used to fail 4 as well, on six po_iter pairs over
       two events that are not in the structure: events_in_loop folded the
       program-wide loop_indices table and reported loop 1's members as
       [8; 9; 12] where only 8 is in e. The bisection enumerated over all three
       and the events condition had no ppo that could order the other two. *)
    single_failing "programs/episodicity/branch_condition/nested_fail.lit" [ 3 ]
      "Branch condition failure - nested loop constrains pre-loop symbol";
    (* The loop's guard is one of an iteration's branching conditions, but has
       no branch event inside the loop; it is checked from loop_guards. *)
    single_failing "programs/episodicity/branch_condition/guard_fail.lit" [ 3 ]
      "Branch condition failure - the loop guard constrains a pre-loop symbol";
    single_episodic "programs/episodicity/valid/guard_in_if.lit"
      "A branch enclosing the loop is not a condition of its iterations";
    (* write condition *)
    single_failing "programs/episodicity/write_condition/fail.lit" [ 2 ]
      "Write condition failure - a read takes its value from a write of an \
       earlier iteration under every loop boundary";
    single_episodic "programs/episodicity/valid/rotated.lit"
      "Episodic once the loop boundary moves - a single satisfying bisection \
       suffices";
    (* Condition 2 case by case: (a) a write of the same iteration, (b) a
       write no iteration of the loop reaches, (c) a read-don't-modify-write
       derived from those. Each case has a loop it admits and one it fails. *)
    single_episodic "programs/episodicity/mem_cases/case_a_admits.lit"
      "Write condition case (a) - each read takes the write just before it";
    single_failing "programs/episodicity/mem_cases/case_a_fails.lit" [ 2 ]
      "Write condition case (a) fails - some read can only read from an \
       earlier iteration";
    single_episodic "programs/episodicity/mem_cases/case_b_admits.lit"
      "Write condition case (b) - the read takes another thread's write, which \
       no iteration reaches";
    (* By the definition case (b) fails here: an iteration's write reaches,
       through (dp u rf)+ via another thread, a write a later iteration reads.
       MoRDor reports the loop episodic, its write condition not following
       dp u rf through other threads; the test states what MoRDor does. *)
    single_episodic "programs/episodicity/mem_cases/case_b_fails.lit"
      "Write condition case (b) - not followed through other threads, so \
       MoRDor reports episodic where the definition fails case (b)";
    single_episodic "programs/episodicity/mem_cases/case_c_admits.lit"
      "Write condition case (c) - each iteration reads the previous one's \
       read-don't-modify-write";
    single_failing "programs/episodicity/mem_cases/case_c_fails.lit" [ 2 ]
      "Write condition case (c) fails - a modifying RMW's write is read by the \
       next iteration";
    (* A read-don't-modify-write is decided by the values: the write equals
       the read under the path condition and, for a CAS, its success
       condition. *)
    single_episodic "programs/episodicity/mem_cases/case_c_cas_admits.lit"
      "Write condition case (c) - a CAS whose expected and desired values \
       agree is a read-don't-modify-write";
    single_failing "programs/episodicity/mem_cases/case_c_cas_fails.lit" [ 2 ]
      "Write condition case (c) fails - a CAS writing a value other than the \
       one it read is read by the next iteration";
    single_episodic "programs/episodicity/mem_cases/case_c_fadd_path_zero.lit"
      "Write condition case (c) - fadd of an operand that is zero on its path \
       is a read-don't-modify-write";
    (* As case_b_fails: case (b) fails by the definition, through a
       (dp u rf)+ path via thread 2, and MoRDor reports the loop episodic.
       The relays show that no write storing a value derived from a read
       implies case (b): thread 2 relays by control or by data. *)
    single_episodic
      "programs/episodicity/caseb_no_derived_writes/relay_ctrl.lit"
      "Write condition case (b) - relayed by a control dependency through \
       another thread, not followed";
    single_episodic
      "programs/episodicity/caseb_no_derived_writes/relay_data.lit"
      "Write condition case (b) - relayed by a data dependency through another \
       thread, not followed";
    (* events condition *)
    single_failing "programs/episodicity/events_condition/two_reads_fail.lit"
      [ 4 ] "Event ordering failure - iterations don't separate two reads";
    single_episodic "programs/episodicity/events_condition/cas_inc_loop.lit"
      "Valid episodic loop with RMW events - should be episodic with no \
       failing conditions";
    (* Depends on a CAS's ppo_rmw: its write and branch are ordered before
       the next iteration's relaxed read only through its acquire read. With
       the CAS's condition decided under no assumptions it never held, the CAS
       contributed nothing, and this failed the events condition with those
       two pairs. *)
    single_episodic
      "programs/episodicity/events_condition/cas_orders_next_iteration.lit"
      "CAS ordering the next iteration - its write is ordered after its \
       acquire read";
    (* Conditions 1 and 2. It was called register_events_fail and failed the
       write condition rather than the events one, so it now carries the name
       of the pair it delivers: the trivial bisection fails the register and
       write conditions, and moving the boundary to [6] | [7] trades the write
       violation for a second register one. Condition 4 holds under both. *)
    single_failing "programs/episodicity/multiple/register_write_fail.lit"
      [ 1; 2 ]
      "Register and write condition failures - a register is read before it is \
       written within the iteration, and a read may take its value from the \
       loop's own write";
    (* Conditions 1 and 4, the pair nothing exercised until this fixture. It is
       two_reads_fail with a register dependency in front of the two loads:
       [rx := ry + 1] reads ry before the iteration writes it, and [ry := 2]
       then writes it, which is Condition 1; the loads are at two allocations
       and nothing orders them across the boundary, which is Condition 4.

       Both violations survive the rotation. The only boundary the bisection
       can move to falls between the two loads, leaving [rx := ry + 1] still
       ⊑-before [ry := 2], so the reported pair does not depend on which
       bisection the search keeps. The register conditions are pure register
       traffic and add no events, so Condition 4 sees the same two reads
       two_reads_fail does, unordered in both directions. *)
    single_failing "programs/episodicity/multiple/register_events_fail.lit"
      [ 1; 4 ]
      "Register and events condition failures - a register is read before it \
       is written within the iteration, and two reads of distinct allocations \
       are unordered across the loop boundary";
    (* valid cases *)
    single_episodic "programs/episodicity/valid/read.lit"
      "Valid episodic loop - should be episodic with no failing conditions";
    single_episodic "programs/episodicity/valid/write_only.lit"
      "Valid episodic loop with only writes - should be episodic with no \
       failing conditions";
    (* The self-incrementing loop, in three spellings of the same program: each
       iteration reads the counter and writes it back incremented, so a value
       crosses the loop boundary and none of them is episodic.

       They used to disagree. The do form was episodic because loop_conditions
       was never populated for a do-while, leaving Condition 2 vacuous; the
       while form was episodic because a rotating bisection satisfied Condition
       2 while Condition 1 still read the unrotated body; the hand-written
       rotation was correctly rejected. The verdict is pinned rather than the
       failing condition, because when no bisection is episodic the reported
       conditions are those of the last one tried: the rotated spelling fails
       Condition 1 on the trivial bisection and Condition 2 on the rotated one,
       and reports the latter. *)
    single_failing "programs/episodicity/self_increment/do.lit" []
      "Self-incrementing loop, do-while form - not episodic";
    single_failing "programs/episodicity/self_increment/while.lit" []
      "Self-incrementing loop, while form - must agree with the do form";
    single_failing "programs/episodicity/self_increment/rotated.lit" []
      "Self-incrementing loop, hand-rotated form - must agree with the do form";
    (* real-world locking protocols *)
    single_episodic "programs/episodicity/seqlock-1.lit"
      "Seqlock - Loop 1 is episodic";
    single_episodic "programs/episodicity/spinlock-1.lit"
      "Spinlock - Loop 1 is episodic";
    (* Both loops episodic, as the paper's table has them. Three separate
       things had to be fixed to get here, none of them the bisection
       enumeration that was suspected the longest:

       - the program's protect loop was not the protocol. It published into hp
         and compared hp-before against hp-after, never checking the published
         pointer against a later read of C, with the fence on the far side of
         the store where it separates nothing.
       - the events condition subtracted the whole program's po_iter from a ppo
         built from the loop's slice, so every pair outside the slice counted
         as unordered.
       - the write condition held a read against writes it conflicts with. The
         do-while encoding gives each loop a branch whose arms carry copies of
         the body, so a loop containing another sees the inner body once per
         arm and the copies conflict pairwise; all ten of loop 2's violations
         were a read in one copy against the publish in another. *)
    {
      filepath = "programs/episodicity/hp-1.lit";
      loop_expectations =
        [
          {
            loop_id = 1;
            expected_episodic = true;
            expected_failing_conditions = [];
            expected_bisection_left_lines = None;
          };
          {
            loop_id = 2;
            expected_episodic = true;
            expected_failing_conditions = [];
            expected_bisection_left_lines = None;
          };
        ];
      description = "Hazard pointers - both loops episodic";
    };
    (* Episodic. Its reads through the pointer the fetch-and-add returns were
       held to alias the writes into the rcu array, because nothing said an
       address inside one allocation is not an address inside another. See
       allocation_interiors_are_disjoint in the write condition.

       Episodic at the trivial bisection, which is tried first. Its events
       condition holds through the CAS's ppo_rmw: the CAS's write, and the
       write of *rn ordered before it by its release, are ordered with its
       acquire read and so before the next iteration's rcu marker writes. Until
       the episodicity check decided a CAS's condition where its write exists
       (under no assumptions it never held), the CAS gave no ppo_rmw, those six
       pairs were unordered, and the first bisection to pass was the one the
       paper's ex:episodic-rcu draws: the iteration starting at the
       fetch-and-add, with the marker writes of lines 21-22 moved to its end.
       That bisection still passes; it is no longer the first. *)
    {
      filepath = "programs/episodicity/rcu-1.lit";
      loop_expectations =
        [
          {
            loop_id = 1;
            expected_episodic = true;
            expected_failing_conditions = [];
            expected_bisection_left_lines = Some [];
          };
        ];
      description = "RCU increment loop - episodic at the trivial bisection";
    };
    (* Treiber stack: push and pop, each a read of top and a CAS on it. Both
       loops are episodic: neither iteration writes anything a later one
       reads, the push's write of its node's next pointer included, as the
       loop reads only top. *)
    {
      filepath = "programs/episodicity/treiber-1.lit";
      loop_expectations =
        [
          {
            loop_id = 1;
            expected_episodic = true;
            expected_failing_conditions = [];
            expected_bisection_left_lines = None;
          };
          {
            loop_id = 2;
            expected_episodic = true;
            expected_failing_conditions = [];
            expected_bisection_left_lines = None;
          };
        ];
      description = "Treiber stack - push and pop loops episodic";
    };
    (* Michael-Scott queue, one operation per file: the two together, enqueue
       then dequeue in one program, do not finish in 12 minutes, while each
       alone takes seconds. Both fail on the helping CAS that swings a
       lagging tail. In both the next iteration reads tail from it, failing the
       write condition. The dequeue used to fail the events condition too, with
       the helping CAS's write and branch unordered against the next
       iteration's acquire read of head. The CAS's ppo_rmw orders its write
       with its acquire read and so before that read; it was missing while the
       CAS's condition was decided under no assumptions. With the helping CAS
       left out, each loop is episodic. *)
    single_failing "programs/episodicity/msqueue-enqueue-1.lit" [ 2 ]
      "Michael-Scott queue enqueue - the helping CAS on tail fails the write \
       condition";
    single_failing "programs/episodicity/msqueue-dequeue-1.lit" [ 2 ]
      "Michael-Scott queue dequeue - the helping CAS on tail fails the write \
       condition";
    single_episodic "programs/episodicity/msqueue_without_helping/enqueue.lit"
      "Michael-Scott queue enqueue without helping - episodic";
    single_episodic "programs/episodicity/msqueue_without_helping/dequeue.lit"
      "Michael-Scott queue dequeue without helping - episodic";
  ]

(* Skipped where MORDOR_EPISODICITY_SKIP says.

   It lists, separated by commas or blanks, prefixes of the file names of the
   programs to skip: [rcu,hp] skips rcu-1, hp-1 and thread_local/rcu-2-inc*.
   Unset or empty, nothing is skipped. CI sets it to [rcu,hp]
   (integration-suite.yml): those programs take minutes on a runner.

   hp-1 and rcu-1 were once held out while their episodicity analysis did not
   finish. Both finish now:

     rcu-1     31 events   1.0 s   1 loop,  episodic
     hp-1      90 events    24 s   2 loops, both episodic

   rcu-inc and hp-inc are gone. They were the increment loop pruned out of each
   while the full programs were too slow to run, and once those were pruned to
   the retry loops the pairs differed only in the trailing release -- the rcu
   flag clear and the hazard pointer clear -- which has been folded back into
   the files the paper cites by name.

   A run that stops finishing fails its own test after
   MORDOR_EPISODICITY_TIMEOUT seconds instead of hanging the suite, so a fixture
   whose analysis regresses costs one red test rather than a wedged CI job. *)
let skipped_prefixes =
  match Sys.getenv_opt "MORDOR_EPISODICITY_SKIP" with
  | None -> []
  | Some s ->
      String.split_on_char ',' s
      |> List.concat_map (String.split_on_char ' ')
      |> List.map String.trim
      |> List.filter (( <> ) "")

let is_skipped filepath =
  let base = Filename.basename filepath in
    List.exists (fun prefix -> String.starts_with ~prefix base) skipped_prefixes

(* Test that checks episodicity analysis with expected results *)
let test_episodicity_spec spec () =
  let outcome, output = run_cli_episodicity spec.filepath in
  let output_str = String.concat "\n" output in

  Printf.printf "\n[DEBUG] Parsing output for %s\n"
    (Filename.basename spec.filepath);
  Printf.printf "[DEBUG] First 10 lines of output:\n";
  List.iteri
    (fun i line -> if i < 10 then Printf.printf "[DEBUG]   %d: %s\n" i line)
    output;
  Printf.printf "[DEBUG] Lines containing 'Loop':\n";
  List.iter
    (fun line ->
      if Str.string_match (Str.regexp ".*Loop.*") line 0 then
        Printf.printf "[DEBUG]   > %s\n" line
    )
    output;

  (* Check that the CLI ran to completion, and exited successfully *)
  check_run_completed spec.filepath (outcome, output);

  (* Check that we got some output *)
  Alcotest.(check bool)
    (Printf.sprintf "Output should contain results for %s" spec.filepath)
    true
    (String.length output_str > 0);

  (* Parse the episodicity results, indexed by loop_id for O(1) lookup *)
  let results = parse_episodicity_output output in
  let results_by_id =
    List.fold_left
      (fun acc (r : episodicity_result) -> List.cons (r.loop_id, r) acc)
      [] results
  in
  let find_loop id =
    try Some (List.assoc id results_by_id) with Not_found -> None
  in

  (* Debug: print parsing results *)
  if List.length results = 0 then
    Printf.printf "\n⚠ Warning: No results parsed from output for %s\n"
      (Filename.basename spec.filepath);

  (* Check that we got at least one loop analyzed *)
  Alcotest.(check bool)
    (Printf.sprintf "Should have analyzed at least one loop in %s" spec.filepath)
    true
    (List.length results > 0);

  (* Check each per-loop expectation independently *)
  List.iter
    (fun exp ->
      match find_loop exp.loop_id with
      | None ->
          Alcotest.fail
            (Printf.sprintf "Loop %d not found in output for %s" exp.loop_id
               (Filename.basename spec.filepath)
            )
      | Some result ->
          (* Check episodicity *)
          Alcotest.(check bool)
            (Printf.sprintf "%s: Loop %d should %sbe episodic"
               (Filename.basename spec.filepath)
               exp.loop_id
               (if exp.expected_episodic then "" else "not ")
            )
            exp.expected_episodic result.is_episodic;

          (* Report *)
          if result.is_episodic then
            Printf.printf "✓ %s: Loop %d is EPISODIC\n"
              (Filename.basename spec.filepath)
              result.loop_id
          else
            Printf.printf "✗ %s: Loop %d is NOT EPISODIC (expected)\n"
              (Filename.basename spec.filepath)
              result.loop_id;

          (* Check the boundary, where the expectation names one *)
          Option.iter
            (fun expected ->
              Alcotest.(check (list int))
                (Printf.sprintf
                   "%s: Loop %d's bisection should move lines %s to the end"
                   (Filename.basename spec.filepath)
                   exp.loop_id
                   (String.concat ", " (List.map string_of_int expected))
                )
                expected
                (List.sort_uniq compare result.bisection_left_lines)
            )
            exp.expected_bisection_left_lines;

          (* Check failing conditions if any are expected *)
          if exp.expected_failing_conditions <> [] then (
            let failing_conditions =
              List.filter (fun c -> not c.satisfied) result.conditions
              |> List.map (fun c -> c.condition_num)
            in
            let expected_set =
              List.sort compare exp.expected_failing_conditions
            in
            let actual_set = List.sort compare failing_conditions in
              Alcotest.(check (list int))
                (Printf.sprintf
                   "%s: Loop %d should have expected failing conditions"
                   (Filename.basename spec.filepath)
                   exp.loop_id
                )
                expected_set actual_set;

              List.iter
                (fun c ->
                  if not c.satisfied then
                    Printf.printf "  Loop %d: %s violated (%s)\n" result.loop_id
                      (describe_condition_num c.condition_num)
                      (violation_count_phrase c.violation_count)
                )
                result.conditions
          )
    )
    spec.loop_expectations

(* Test that only checks for successful execution without specific expectations *)
let test_episodicity_file filepath () =
  let outcome, output = run_cli_episodicity filepath in
  let output_str = String.concat "\n" output in

  (* Check that the CLI ran to completion, and exited successfully *)
  check_run_completed filepath (outcome, output);

  (* Check that we got some output *)
  Alcotest.(check bool)
    (Printf.sprintf "Output should contain results for %s" filepath)
    true
    (String.length output_str > 0);

  (* Parse and report the episodicity results *)
  let results = parse_episodicity_output output in

  (* Report results *)
  List.iter
    (fun result ->
      if result.is_episodic then
        Printf.printf "✓ %s: Loop %d is EPISODIC\n"
          (Filename.basename filepath)
          result.loop_id
      else (
        Printf.printf "✗ %s: Loop %d is NOT EPISODIC\n"
          (Filename.basename filepath)
          result.loop_id;

        (* Report which conditions failed *)
        List.iter
          (fun c ->
            if not c.satisfied then
              Printf.printf "  %s violated (%s)\n"
                (describe_condition_num c.condition_num)
                (violation_count_phrase c.violation_count)
          )
          result.conditions
      )
    )
    results

(* Generate test cases from specifications *)
let spec_test_cases =
  (* Only create tests if files actually exist *)
  List.filter_map
    (fun spec ->
      if Sys.file_exists spec.filepath && not (is_skipped spec.filepath) then
        Some
          (let test_name =
             Printf.sprintf "%s - %s" spec.filepath spec.description
           in
             Alcotest.test_case test_name `Quick (test_episodicity_spec spec)
          )
      else None
    )
    test_specifications

(* Generate test cases from litmus files in directory *)
let litmus_test_cases =
  let files = read_litmus_files episodicity_dir in
  (* Filter out files already covered by specifications *)
  let spec_files =
    List.map (fun spec -> spec.filepath) test_specifications
    |> List.sort compare
  in
  let additional_files =
    List.filter
      (fun filepath ->
        (not (List.mem filepath spec_files)) && not (is_skipped filepath)
      )
      files
    |> List.sort compare
  in
    if files = [] then
      (* A missing corpus is a failure, not a suite of no cases that passes. *)
      [
        Alcotest.test_case "episodicity corpus present" `Quick (fun () ->
            Alcotest.failf "no .lit files under %s (working directory %s)"
              episodicity_dir (Sys.getcwd ())
        );
      ]
    else
      List.map
        (fun filepath ->
          let test_name = filepath in
            Alcotest.test_case test_name `Quick (test_episodicity_file filepath)
        )
        additional_files

(* Test suites *)
let suite_spec =
  ("Integration Tests - Episodicity (With Expectations)", spec_test_cases)

let suite_discovery =
  ("Integration Tests - Episodicity (Discovery)", litmus_test_cases)

(* Combined suite *)
let suite =
  ("Integration Tests - Episodicity", spec_test_cases @ litmus_test_cases)

(* Utility function to create episodicity directory structure if it doesn't exist *)
let ensure_episodicity_dir () =
  (* Try to find the project root by looking for dune-project *)
  let find_project_root () =
    let rec go path depth =
      if depth > 5 then None (* Don't search too deep *)
      else if Sys.file_exists (Filename.concat path "dune-project") then
        Some path
      else go (Filename.concat path "..") (depth + 1)
    in
      go "." 0
  in

  match find_project_root () with
  | Some root -> (
      let full_path = Filename.concat root episodicity_dir in
        try
          if not (Sys.file_exists full_path) then Unix.mkdir full_path 0o755;

          (* Create subdirectories for organizing tests *)
          let subdirs =
            [
              "valid";
              (* Episodic loops *)
              "register_violations";
              (* Condition 1 failures *)
              "write_violations";
              (* Condition 2 failures *)
              "branch_violations";
              (* Condition 3 failures *)
              "events_condition";
              (* Condition 4 failures *)
            ]
          in
            List.iter
              (fun subdir ->
                let path = Filename.concat full_path subdir in
                  if not (Sys.file_exists path) then Unix.mkdir path 0o755
              )
              subdirs
        with Unix.Unix_error (err, fn, param) ->
          Printf.eprintf
            "Warning: Could not create episodicity directory: %s %s %s\n"
            (Unix.error_message err) fn param
    )
  | None ->
      Printf.eprintf
        "Warning: Could not find project root (no dune-project found)\n"

(* Call this function explicitly when you want to run the tests *)
let initialize () = ensure_episodicity_dir ()
