(* A simple lexer for lambda calculus interpreter, wild.
By Jenny Vermeltfoort, s3787494, Leiden University. 
Assignment: 2, Group: 34 *)

type token_type =
  | LEFT_PARENTHESIS
  | RIGHT_PARENTHESIS
  | LAMBDA
  | VARIABLE
  | INVALID

type token = { name : char list; symbol : token_type; line : int; pos : int }
type var = char list

type expr =
  | Var of var
  | Lambda of var * expr
  | Split of expr * expr
  | Group of expr
  | Empty

exception Invalid_syntax of (string * int * int)
exception Intepret_error of (string * expr)

let rec string_consume_whitespace (string : char list) : char list * int =
  match string with
  | e :: l
    when e = ' ' || e = '\n' || e = '\r' || e = '\t' || e = '\011' || e = '\012'
    ->
      let s, c = string_consume_whitespace l in
      (s, c + 1)
  | _ -> (string, 0)

let rec string_to_token (string : char list) (line : int) (pos : int)
    (acc : token list) : token list =
  let rec string_consume_till_whitespace (string : char list) : char list * int =
    match string with
    | e :: _
      when e = ' ' || e = '\n' || e = '\r' || e = '\t' || e = '\011'
           || e = '\012' || e = ')' || e = '(' ->
        (string, 0)
    | _ :: l ->
        let s, c = string_consume_till_whitespace l in
        (s, c + 1)
    | [] -> (string, 0)
  and string_read_till_whitespace (string : char list) (acc : var) : var =
    match string with
    | e :: _
      when e = ' ' || e = '\n' || e = '\r' || e = '\t' || e = ')' || e = '(' ->
        acc
    | e :: l -> string_read_till_whitespace l (acc @ [ e ])
    | [] -> acc
  in

  let char_to_token (c : char) : token_type =
    match c with
    | '(' -> LEFT_PARENTHESIS
    | ')' -> RIGHT_PARENTHESIS
    | '\\' -> LAMBDA
    | _ when c >= 'a' && c <= 'z' -> VARIABLE
    | _ when c >= 'A' && c <= 'Z' -> VARIABLE
    | _ -> INVALID
  in

  match string with
  | e :: l -> (
      let sym : token_type = char_to_token e in
      match sym with
      | INVALID ->
          raise
            (Invalid_syntax
               ( "Invalid token found, token: '" ^ Char.escaped e ^ "'",
                 line,
                 pos ));
      | VARIABLE ->
          let t =
            {
              name = string_read_till_whitespace string [];
              symbol = sym;
              line;
              pos;
            }
          in
          let s, c1 = string_consume_till_whitespace l in
          let s, c2 = string_consume_whitespace s in
          string_to_token s line (pos + c1 + c2 + 1) (acc @ [ t ])
      | LAMBDA ->
          let t = { name = [ e ]; symbol = sym; line; pos } in
          string_to_token l line (pos + 1) (acc @ [ t ])
      | _ ->
          let t = { name = [ e ]; symbol = sym; line; pos } in
          let s, c = string_consume_whitespace l in
          string_to_token s line (pos + c + 1) (acc @ [ t ])
  )
  | [] -> acc

let string_to_char_list s = List.init (String.length s) (String.get s)

let rec string_list_to_token_list (strings : string list)
    (acc : token list list) (line : int) : token list list =
  let rec compute_parenthesis_balance (tokens : token list) : int =
    match tokens with
    | { symbol = LEFT_PARENTHESIS; _ } :: l ->
        -1 + compute_parenthesis_balance l
    | { symbol = RIGHT_PARENTHESIS; _ } :: l ->
        1 + compute_parenthesis_balance l
    | _ :: l -> compute_parenthesis_balance l
    | [] -> 0
  in

  match strings with
  | e :: l ->
      let tokens : token list =
        let s, c = string_consume_whitespace (string_to_char_list e) in
        string_to_token s line c []
      in
      if compute_parenthesis_balance tokens != 0 then
        raise (Invalid_syntax ("Parenthesis off balance.", line, 0))
      else string_list_to_token_list l (tokens :: acc) (line + 1)
  | [] -> acc

let rec expr_to_string_polish (expr : expr) : string =
  (* Convert an expression tree to a string in polish format. *)
  let var_to_string n = String.of_seq (List.to_seq n) in
  match expr with
  | Var n -> var_to_string n
  | Lambda (n, e) ->
      Printf.sprintf "\\%s %s" (var_to_string n) (expr_to_string_polish e)
  | Split (e1, e2) ->
      Printf.sprintf "o %s %s" (expr_to_string_polish e1) (expr_to_string_polish e2)
  | Group e -> Printf.sprintf "%s" (expr_to_string_polish e)
  | Empty -> ""

let rec expr_parse (tokens : token list) (pitem : expr) : expr * token list =
  let rec token_list_split_by_parenthesis (tokens : token list)
      (left : token list) (cl : int) : token list * token list =
    match tokens with
    | e :: l when e.symbol = RIGHT_PARENTHESIS && cl = 0 -> (left, l)
    | e :: l when e.symbol = RIGHT_PARENTHESIS ->
        token_list_split_by_parenthesis l (left @ [ e ]) (cl - 1)
    | e :: l when e.symbol = LEFT_PARENTHESIS ->
        token_list_split_by_parenthesis l (left @ [ e ]) (cl + 1)
    | e :: l -> token_list_split_by_parenthesis l (left @ [ e ]) cl
    | [] -> ([], [])
  in

  match tokens with
  (* <abstraction> := \ <var> <expr> *)
  | e1 :: e2 :: _
    when e1.symbol = LAMBDA && e2.symbol = VARIABLE && e2.name = [] ->
      (Empty, e1 :: [])
  | e1 :: e2 :: l
    when e1.symbol = LAMBDA && e2.symbol = VARIABLE && pitem = Empty ->
      let expr, toks = expr_parse l Empty in
      if expr != Empty then (Lambda (e2.name, expr), toks)
      else (Empty, e1 :: toks)
  | e1 :: e2 :: l when e1.symbol = LAMBDA && e2.symbol = VARIABLE ->
      let expr, toks = expr_parse l Empty in
      if expr != Empty then (Split (pitem, Lambda (e2.name, expr)), toks)
      else (Empty, e1 :: toks)
  (* <var> *)
  | e :: [] when e.symbol = VARIABLE && pitem = Empty -> (Var e.name, [])
  (* <item>* <var> *)
  | e :: [] when e.symbol = VARIABLE -> (Split (pitem, Var e.name), [])
  (* <var> <application>* *)
  | e :: l when e.symbol = VARIABLE && pitem = Empty ->
      let expr, toks = expr_parse l (Var e.name) in
      (expr, toks)
  (* <item>* <var> <application>* *)
  | e :: l when e.symbol = VARIABLE -> expr_parse l (Split (pitem, Var e.name))
  (* <group> <application>* *)
  | e :: l when e.symbol = LEFT_PARENTHESIS && pitem = Empty ->
      let inner, outer = token_list_split_by_parenthesis l [] 0 in
      if inner = [] then (Empty, e :: [])
      else if outer = [] then
        let el, tl = expr_parse inner Empty in
        (el, tl)
      else
        let el, tl = expr_parse inner Empty in
        let ea, ta = expr_parse outer el in
        (ea, tl @ ta)
  (* <item>* <group> <application>* *)
  | e :: l when e.symbol = LEFT_PARENTHESIS ->
      let inner, outer = token_list_split_by_parenthesis l [] 0 in
      if inner = [] then (Empty, e :: [])
      else if outer = [] then
        let el, tl = expr_parse inner Empty in
        (Split (Group pitem, Group el), tl)
      else
        let el, tl = expr_parse inner Empty in
        let ea, ta = expr_parse outer (Split (Group pitem, Group el)) in
        (ea, tl @ ta)
  (* Invalid grammars. *)
  | e :: _ -> (Empty, e :: [])
  | [] -> (Empty, [])

let expr_aplha_reduce (app : expr) (abs : expr) : expr =
  (* Aplha reduce the expression by finding the free variables within 'app', the bound variables within 'abs' and 
   substituting any variables that are bound by 'abs', that are also free in 'app', by a variable that is not bound.
   The function adds a numerical value as a suffix of the variable. *)
  let rec expr_find_app_variables (tree : expr) : var list =
    match tree with
    | Split (e1, e2) -> expr_find_app_variables e1 @ expr_find_app_variables e2
    | Var n -> [ n ]
    | _ -> []
  and var_list_differentiate (la : var list) (lbo : var list) (lb : var list) =
    match la with
    | ea :: ta -> (
        match lb with
        | eb :: _ when ea = eb -> var_list_differentiate ta lbo lb
        | _ :: tb -> var_list_differentiate la lbo tb
        | [] -> [ ea ] @ var_list_differentiate ta lbo lbo)
    | [] -> []
  and var_list_is_in (v : var) (vl : var list) : bool =
    match vl with
    | e :: _ when e = v -> true
    | _ :: l -> var_list_is_in v l
    | [] -> false
  and sub_list_is_in (v : var) (vl : (var * var) list) : bool =
    match vl with
    | (e, _) :: _ when e = v -> true
    | _ :: l -> sub_list_is_in v l
    | [] -> false
  and sub_list_get_subval (v : var) (vl : (var * var) list) : var =
    match vl with
    | (e, e1) :: _ when e = v -> e1
    | _ :: l -> sub_list_get_subval v l
    | [] -> []
  and expr_find_bound_and_app_variables (tree : expr) : var list * var list =
    match tree with
    | Lambda (n, e) ->
        let b, a = expr_find_bound_and_app_variables e in
        ([ n ] @ b, a)
    | _ -> ([], expr_find_app_variables tree)
  and expr_find_bound_variables (tree : expr) : var list =
    match tree with
    | Lambda (n, e) -> [ n ] @ expr_find_bound_variables e
    | _ -> []
  and var_add_available_suffix (v : var) (bounds : var list) : var =
    let rec change_number (v : var) : var =
      match v with
      | e :: [] ->
          let i : int = Char.code e in
          if i + 1 > Char.code '9' then [ '1' ] @ [ '0' ]
          else [ Char.chr (i + 1) ]
      | e :: l -> [ e ] @ change_number l
      | _ -> []
    in
    let ev = change_number v in
    if var_list_is_in ev bounds then var_add_available_suffix ev bounds else ev
  and var_list_substitute_all_variables (frees : var list) (bounds : var list) :
      (var * var) list =
    match frees with
    | e :: l when var_list_is_in e bounds ->
        let ev = var_add_available_suffix (e @ [ '0' ]) bounds in
        [ (e, ev) ] @ var_list_substitute_all_variables l bounds
    | _ :: l -> var_list_substitute_all_variables l bounds
    | [] -> []
  and expr_substitute_app (a : expr) (subs : (var * var) list) : expr =
    match a with
    | Group e -> Group (expr_substitute_app e subs)
    | Split (e1, e2) ->
        Split (expr_substitute_app e1 subs, expr_substitute_app e2 subs)
    | Var n when sub_list_is_in n subs -> Var (sub_list_get_subval n subs)
    | _ -> a
  and expr_substitute (e : expr) (subs : (var * var) list) : expr =
    match e with
    | Lambda (n, e) -> Lambda (n, expr_substitute e subs)
    | _ -> expr_substitute_app e subs
  in

  let expr_find_free_variables (tree : expr) : var list =
    match tree with
    | Lambda _ ->
        let b, a = expr_find_bound_and_app_variables tree in
        var_list_differentiate a b b
    | _ -> expr_find_app_variables tree
  in

  match abs with
  | Lambda (_, e) ->
      let f = expr_find_free_variables app in
      let b = expr_find_bound_variables e in
      let s = var_list_substitute_all_variables f b in
      expr_substitute app s
  | _ -> app

let rec expr_beta_reduce (v : var) (abs : expr) (app : expr) : expr =
  (* Beta reduce the abstraction by replacing all variables within 'abs' that are named 'v' by the 'app' *)
  match abs with
  | Var n when n = v -> app
  | Lambda (n, e) -> Lambda (n, expr_beta_reduce v e app)
  | Split (e1, e2) ->
      Split (expr_beta_reduce v e1 app, expr_beta_reduce v e2 app)
  | Group e -> Group (expr_beta_reduce v e app)
  | _ -> abs

let rec expr_interpret (ex : expr) (lim : int) : expr =
  (* Interpret a tree by applying applications to abstractions. The tree is interpreted breath first, 
    and does uses the reduction strategy Call by Value. Applications are alpha reduced before beta reduction. *)
  match lim with
  | 999 ->
      raise (Intepret_error ("Maximum amount of reduction steps reached", ex))
  | _ -> (
      match ex with
      | Split (Group (Lambda (n, e) as abs), Split ((Group _ as e1), e2))
      | Split ((Lambda (n, e) as abs), Split ((Group _ as e1), e2)) ->
          let e1a = expr_interpret (expr_aplha_reduce e1 abs) lim in
          let ae = expr_beta_reduce n e e1a in
          expr_interpret (Split (ae, e2)) (lim + 1)
      | Split (Group (Lambda (n, e) as abs), app)
      | Split ((Lambda (n, e) as abs), app) ->
          let ea = expr_interpret (expr_aplha_reduce app abs) lim in
          let eb = expr_beta_reduce n e ea in
          if eb = (Split(abs, app)) || eb = (Split(Group(abs), app)) then eb
          else expr_interpret eb (lim + 1)
      | Split (e1, e2) ->
          let ee1 = expr_interpret e1 lim in
          if ee1 = e1 then Split (ee1, expr_interpret e2 lim)
          else expr_interpret (Split (ee1, e2)) lim
      | Group (Var _ as e) -> e
      | Group e -> Group (expr_interpret e lim)
      | Lambda (n, e) -> Lambda (n, expr_interpret e lim)
      | _ -> ex)

let char_to_int (c : char) : int = Char.code c - Char.code '0'

let rec string_to_int (s : char list) : int * int =
  match s with
  | e :: _ when e < '0' || e > '9' ->
      raise (Invalid_syntax ("Should be number.", 0, 0))
  | e :: [] -> (char_to_int e, 1)
  | e :: l ->
      let a, c = string_to_int l in
      ((char_to_int e * 10 * c) + a, c + 1)
  | _ -> (0, 0)

let int_to_church (i : int) : expr =
  let rec int_app (i : int) : expr =
    match i with
    | 0 -> Group (Var [ 'x' ])
    | _ -> Split (Var [ 'f' ], Group (int_app (i - 1)))
  in
  Lambda ([ 'f' ], Lambda ([ 'x' ], int_app i))

let church_addition : expr =
  Lambda( [ 'm' ],
  Lambda( [ 'n' ],
  Lambda( [ 'f' ],
  Lambda( [ 'x' ],
    Split( 
      Group(Split (Var [ 'n' ], Var [ 'f' ])),
      Group(Split( 
        Group (Split (Var [ 'm' ], Var [ 'f' ])),
        Var [ 'x' ] )
      ) 
    ) 
  ))))

let church_multiplication : expr =
  Lambda( [ 'm' ],
  Lambda( [ 'n' ],
  Lambda( [ 'f' ],
  Lambda( [ 'x' ],
    Split( 
      Split(
        Var [ 'm' ], 
        Group (Split (Var [ 'n' ], Var [ 'f' ]))
      ),
      Var [ 'x' ]
    )
  ))))

let () =
  try
    if Array.length Sys.argv = 4 then
      let a, _ = string_to_int (string_to_char_list Sys.argv.(1)) in
      let b, _ = string_to_int (string_to_char_list Sys.argv.(3)) in
      let ac = int_to_church a in
      let bc = int_to_church b in

      let get_op : expr =
        match Sys.argv.(2) with
        | "+" -> church_addition
        | "*" -> church_multiplication
        | _ ->
            raise
              (Invalid_syntax
                 ( "Should be '+' or '*', for bash put the operator between \
                    quotes.",
                   0,
                   0 ))
      in
      let result : expr =
        let op = get_op in
        let e = Split (op, Split (Group ac, Group bc)) in
        expr_interpret e 0
      in

      Printf.printf "%s\n" (expr_to_string_polish result)
    else if Array.length Sys.argv = 2 then
      let file_read_lines (name : string) : string list =
        let ic = open_in name in
        let try_read () = try Some (input_line ic) with End_of_file -> None in
        let rec loop acc =
          match try_read () with
          | Some s -> loop (acc @ [ s ])
          | None ->
              close_in ic;
              acc
        in
        loop []
      in

      let strings = file_read_lines Sys.argv.(1) in
      let tokens = string_list_to_token_list strings [] 0 in

      let rec parse_token_list (tks : token list list) (acce : expr list)
          (acct : token list) : expr list * token list =
        match tks with
        | e :: l ->
            let (e, t) : expr * token list = expr_parse e Empty in
            parse_token_list l (e :: acce) (t @ acct)
        | [] -> (acce, acct)
      in

      let parsed, unparsed = parse_token_list tokens [] [] in
      if unparsed != [] then
        let t = List.hd unparsed in
        raise
          (Invalid_syntax
             ( "Invalid grammar: '" ^ String.of_seq (List.to_seq t.name) ^ "'",
               t.line,
               t.pos ))
      else
        let rec print_expr_list (tks : expr list) =
          match tks with
          | Empty :: l -> print_expr_list l
          | e :: l ->
              Printf.printf "%s\n" (expr_to_string_polish e);
              print_expr_list l
          | [] -> ()
        in

        let rec interpret_expr_list (tks : expr list) =
          match tks with
          | e :: l -> [ expr_interpret e 0 ] @ interpret_expr_list l
          | [] -> []
        in
        let e = interpret_expr_list parsed in
        print_expr_list e
    else
      Printf.eprintf "%s\n%s\n"
        "Usage church calculator: dune exec ass1 <num> \"<op>\" <num>"
        "Usage lambda parser: dune exec ass1 <file>"
  with
  | Invalid_syntax (msg, line, pos) ->
      Printf.eprintf "%s: line: %d, pos: %d.\n" msg line pos
  | Intepret_error (msg, ex) ->
      Printf.eprintf "%s: expression: '%s'\n" msg (expr_to_string_polish ex)
  | Sys_error msg -> Printf.eprintf "Failed to open file: '%s'\n" msg