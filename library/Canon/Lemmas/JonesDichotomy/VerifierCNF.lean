import Canon.Complexity.Counting
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesCounting.Verifier
import Canon.Lemmas.JonesDichotomy.CodeOps
import Canon.Lemmas.Quantum.Wire.Counting

/-!
# The verifier of a counting function as a formula in conjunctive normal form

A program of controlled negations (`Quantum.Wire.runOps`) with certificate wires `1, …, e` and
answer wire `out` is written as a formula in conjunctive normal form,
`JonesDichotomy.verifierCNF e out ops`: one variable for each wire `0, …, max e out` at the
start, one new variable for each controlled negation, which holds the new value of its last
wire, the clauses that say so (`JonesDichotomy.opClauses`), unit clauses that force `false` at
the start on the wire `0` and on the wires after `e`, and a unit clause that forces `true` on
the answer wire at the end. The formula is written by a fold along the program
(`JonesDichotomy.cnfStep`) whose state holds the current variables of the wires.

The proofs go through a description of the same formula without a state
(`JonesDichotomy.verifierCNF_eq`): the variable that holds the value of a wire after some steps
is `JonesDichotomy.curVar`, the new variable of the last earlier controlled negation that ends
on this wire, and the clauses of a program are `JonesDichotomy.progClauses`.

## Main statements

* `JonesDichotomy.numSat_verifierCNF`: the formula has as many satisfying assignments as there
  are words `y` of `e` bits from which the program leads to `true` on the wire `out`.
* `JonesDichotomy.fst_lt_of_mem_verifierCNF`, `JonesDichotomy.length_le_of_mem_verifierCNF`:
  the variables of the formula are below its number of variables, and for controlled negations
  with at most three wires every clause has at most four literals.
* `JonesDichotomy.polyTime_verifierCNF`: the formula is written in polynomial time.
* `JonesDichotomy.exists_cnf_of_sharpP`: every function in #P is the number of satisfying
  assignments of formulas with at most four literals in each clause, written in polynomial
  time.
-/

namespace JonesDichotomy

open Quantum.Wire

/-! ### The value of a formula -/

/-- The value of a clause under the values `σ` of the variables: some literal `(v, b)` of the
clause has `σ v = b`. -/
def clauseEval (σ : ℕ → Bool) (c : List (ℕ × Bool)) : Bool :=
  c.any fun l => σ l.1 == l.2

/-- The value of a formula in conjunctive normal form under the values `σ` of the variables:
every clause holds. -/
def cnfEval (σ : ℕ → Bool) (Φ : CNF) : Bool :=
  Φ.all (clauseEval σ)

/-- A clause holds exactly when one of its literals does. -/
theorem clauseEval_eq_true_iff {σ : ℕ → Bool} {c : List (ℕ × Bool)} :
    clauseEval σ c = true ↔ ∃ l ∈ c, σ l.1 = l.2 := by
  simp [clauseEval]

/-- A formula holds exactly when all its clauses do. -/
theorem cnfEval_eq_true_iff {σ : ℕ → Bool} {Φ : CNF} :
    cnfEval σ Φ = true ↔ ∀ c ∈ Φ, clauseEval σ c = true := by
  simp [cnfEval]

/-- The conjunction of two formulas. -/
theorem cnfEval_append (σ : ℕ → Bool) (Φ Ψ : CNF) :
    cnfEval σ (Φ ++ Ψ) = (cnfEval σ Φ && cnfEval σ Ψ) := by
  simp [cnfEval]

/-- The number of satisfying assignments of a formula on the variables below `V`, as the number
of the bit strings of length `V` whose extension by `false` gives the formula the value
`true`. -/
theorem numSat_eq_natCard {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    numSat V Φ = Nat.card {σ : Fin V → Bool // cnfEval (extend σ) Φ = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, numSat]
  congr 1
  refine Finset.filter_congr fun σ _ => ?_
  rw [cnfEval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  rw [clauseEval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, h, hσ⟩
    exact ⟨l, hl, by rw [extend_of_lt _ h]; exact hσ⟩
  · rintro ⟨l, hl, hσ⟩
    exact ⟨l, hl, hΦ c hc l hl, by rw [← extend_of_lt σ (hΦ c hc l hl)]; exact hσ⟩

/-! ### The clauses of a controlled negation -/

/-- The clauses that say that the variable `n` is the variable `t` negated when all the variables
of `ctrl` hold, and `t` otherwise. -/
def opClauses (ctrl : List ℕ) (t n : ℕ) : CNF :=
  [ctrl.map (fun a => (a, false)) ++ [(t, true), (n, true)],
    ctrl.map (fun a => (a, false)) ++ [(t, false), (n, false)]] ++
  ctrl.flatMap fun a => [[(a, true), (t, false), (n, true)], [(a, true), (t, true), (n, false)]]

/-- The clauses of a controlled negation hold exactly when the new variable is the old one,
negated when all the controls hold `true`. -/
theorem cnfEval_opClauses (σ : ℕ → Bool) (ctrl : List ℕ) (t n : ℕ) :
    cnfEval σ (opClauses ctrl t n) = true ↔ σ n = xor (σ t) (ctrl.all σ) := by
  have hall : ctrl.all σ = true ↔ ∀ a ∈ ctrl, σ a = true := List.all_eq_true
  by_cases hcs : ∀ a ∈ ctrl, σ a = true
  · rw [hall.2 hcs]
    cases hn : σ n <;> cases ht : σ t <;>
      simpa [opClauses, cnfEval, clauseEval, hn, ht] using hcs
  · have hf : ctrl.all σ = false := by
      rw [← Bool.not_eq_true, hall]
      exact hcs
    have hex : ∃ a ∈ ctrl, σ a = false := by
      by_contra hcon
      refine hcs fun a ha => ?_
      cases h : σ a
      · exact absurd ⟨a, ha, h⟩ hcon
      · rfl
    rw [hf]
    cases hn : σ n <;> cases ht : σ t <;>
      simpa [opClauses, cnfEval, clauseEval, hn, ht] using hex

/-- Every clause of a controlled negation has at most two literals more than there are controls,
on the new variable, the old one and the controls. -/
theorem forall_mem_opClauses (ctrl : List ℕ) (t n : ℕ) :
    ∀ c ∈ opClauses ctrl t n,
      c.length ≤ ctrl.length + 2 ∧ ∀ l ∈ c, l.1 = n ∨ l.1 = t ∨ l.1 ∈ ctrl := by
  intro c hc
  simp only [opClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hc
  rcases hc with (rfl | rfl) | ⟨a, ha, rfl | rfl⟩
  · refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨a, ha, rfl⟩ | rfl | rfl
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · refine ⟨?_, fun l hl => ?_⟩
    · have := List.length_pos_of_mem ha
      simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  · refine ⟨?_, fun l hl => ?_⟩
    · have := List.length_pos_of_mem ha
      simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

/-! ### The formula of a program -/

/-- One controlled negation in the translation of a program. The state is the list of the
current variables of the wires, the next unused variable and the clauses so far: the negated
wire gets a new variable. -/
def cnfStep (s : List ℕ × ℕ × CNF) (op : List ℕ) : List ℕ × ℕ × CNF :=
  match op.getLast? with
  | none => s
  | some c =>
    (s.1.set c s.2.1, s.2.1 + 1,
      s.2.2 ++ opClauses (op.dropLast.map fun a => s.1.getD a 0) (s.1.getD c 0) s.2.1)

/-- The formula of a program with certificate wires `1, …, e` and answer wire `out`: the number
of its variables and its clauses. The wires `0, …, max e out` start with the variables of the
same numbers; the wire `0` and the wires after `e` start `false`; the answer wire ends `true`. -/
def verifierCNF (e out : ℕ) (ops : List (List ℕ)) : ℕ × CNF :=
  let s := ops.foldl cnfStep (List.range (max e out + 1), max e out + 1,
    ((List.range (max e out + 1)).filter fun w => decide (w = 0 ∨ e < w)).map fun w => [(w, false)])
  (s.2.1, s.2.2 ++ [[(s.1.getD out 0, true)]])

/-! ### The formula without a state -/

/-- The variable that holds the value of the wire `w < B` after the first `i` controlled
negations of the program `ops`, when the variables below `B` hold the values of the wires at
the start and the variable `B + j` holds the new value of the last wire of the controlled
negation of index `j`: the variable of the last of these controlled negations whose last wire
is `w`, and `w` itself if there is none. For `B ≤ w` the value is `0`. -/
def curVar (B : ℕ) (ops : List (List ℕ)) (i w : ℕ) : ℕ :=
  if w < B then
    ((((ops.take i).zipIdx.filter fun p => p.1.getLast? == some w).map
      fun p => B + p.2).getLast?).getD w
  else 0

/-- At the start the variable of a wire is the wire. -/
theorem curVar_zero {B : ℕ} (ops : List (List ℕ)) {w : ℕ} (hw : w < B) :
    curVar B ops 0 w = w := by
  simp [curVar, hw]

/-- The controlled negation of index `i` moves its last wire to the variable `B + i` and leaves
the variables of the other wires. -/
theorem curVar_succ {B : ℕ} {ops : List (List ℕ)} {i : ℕ} (hi : i < ops.length) {w : ℕ}
    (hw : w < B) :
    curVar B ops (i + 1) w =
      if ops[i].getLast? = some w then B + i else curVar B ops i w := by
  unfold curVar
  rw [if_pos hw, if_pos hw, List.take_succ_eq_append_getElem hi, List.zipIdx_append,
    List.filter_append, List.map_append]
  have hlen : (List.take i ops).length = i := List.length_take_of_le hi.le
  by_cases h : ops[i].getLast? = some w
  · simp [h, hlen]
  · simp [h]

/-- After `i` controlled negations the variable of a wire below `B` is below `B + i`. -/
theorem curVar_lt {B : ℕ} {ops : List (List ℕ)} {i : ℕ} (hi : i ≤ ops.length) {w : ℕ}
    (hw : w < B) : curVar B ops i w < B + i := by
  induction i with
  | zero => rw [curVar_zero ops hw]; exact hw
  | succ i ih =>
    rw [curVar_succ hi hw]
    split_ifs
    · omega
    · have := ih (Nat.le_of_succ_le hi)
      omega

/-- The variable of a wire after `i` steps depends only on the first `i` controlled
negations. -/
theorem curVar_append (B : ℕ) {l : List (List ℕ)} (l' : List (List ℕ)) {i : ℕ}
    (hi : i ≤ l.length) (w : ℕ) : curVar B (l ++ l') i w = curVar B l i w := by
  unfold curVar
  rw [List.take_append_of_le_length hi]

/-- The list of the variables of the wires below `B`, read at a wire; the value is `0` beyond
the wires. -/
theorem getD_map_curVar (B : ℕ) (ops : List (List ℕ)) (i a : ℕ) :
    ((List.range B).map (curVar B ops i)).getD a 0 = curVar B ops i a := by
  by_cases ha : a < B
  · rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using ha), curVar, if_neg ha]

/-- The clauses of the controlled negations of a program, the wires being the variables below
`B` at the start: the clauses of the controlled negation of index `i` are on the variables that
hold the values of its wires just before it and on its new variable `B + i`. -/
def progClauses (B : ℕ) (ops : List (List ℕ)) : CNF :=
  ops.zipIdx.flatMap fun p =>
    opClauses (p.1.dropLast.map (curVar B ops p.2)) (curVar B ops p.2 (p.1.getLast?.getD 0))
      (B + p.2)

/-- The clauses of a program followed by one more controlled negation. -/
theorem progClauses_append_singleton (B : ℕ) (l : List (List ℕ)) (op : List ℕ) :
    progClauses B (l ++ [op]) = progClauses B l ++
      opClauses (op.dropLast.map (curVar B l l.length)) (curVar B l l.length (op.getLast?.getD 0))
        (B + l.length) := by
  unfold progClauses
  rw [List.zipIdx_append, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun p hp => ?_
    have hp2 : p.2 ≤ l.length := by
      rw [List.mem_zipIdx_iff_getElem?] at hp
      exact (List.getElem?_eq_some_iff.1 hp).1.le
    rw [curVar_append B [op] hp2]
    congr 2
    funext a
    exact curVar_append B [op] hp2 a
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.zero_add]
    rw [curVar_append B [op] le_rfl]
    congr 2
    funext a
    exact curVar_append B [op] le_rfl a

/-- **The fold without its state.** Along a program of nonempty controlled negations, started
with the wires below `B` as their own variables, the state of the translation holds the
variables of the wires, the number of variables used and the clauses of the program. -/
theorem foldl_cnfStep (B : ℕ) {ops : List (List ℕ)} (hne : ∀ op ∈ ops, op ≠ []) (Φ₀ : CNF) :
    ops.foldl cnfStep (List.range B, B, Φ₀) =
      ((List.range B).map (curVar B ops ops.length), B + ops.length,
        Φ₀ ++ progClauses B ops) := by
  induction ops using List.reverseRecOn with
  | nil =>
    have h : (List.range B).map (curVar B [] 0) = List.range B := by
      conv_rhs => rw [← List.map_id (List.range B)]
      exact List.map_congr_left fun w hw => curVar_zero [] (List.mem_range.1 hw)
    simp [progClauses, h]
  | append_singleton l op ih =>
    have hop : op ≠ [] := hne op (by simp)
    rw [List.foldl_append, ih fun op' h => hne op' (List.mem_append_left _ h), List.foldl_cons,
      List.foldl_nil, progClauses_append_singleton, cnfStep,
      List.getLast?_eq_some_getLast hop]
    simp only [getD_map_curVar, Option.getD_some, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add]
    refine Prod.ext ?_ (Prod.ext (Nat.add_assoc _ _ _) (List.append_assoc _ _ _))
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    have hk : k < B := by simpa using h₂
    have hl : l.length < (l ++ [op]).length := by simp
    rw [List.getElem_set, List.getElem_map, List.getElem_map, List.getElem_range,
      curVar_succ hl hk, curVar_append B [op] le_rfl]
    have hop' : (l ++ [op])[l.length] = op := by simp
    rw [hop', List.getLast?_eq_some_getLast hop]
    by_cases hc : op.getLast hop = k
    · rw [if_pos hc, if_pos (by rw [hc])]
    · rw [if_neg hc, if_neg (by simpa using hc)]

/-- The empty controlled negations of a program do not change its translation. -/
theorem foldl_cnfStep_filter (ops : List (List ℕ)) (s : List ℕ × ℕ × CNF) :
    ops.foldl cnfStep s = (ops.filter fun op => !op.isEmpty).foldl cnfStep s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | nil => exact ih s
    | cons a op => exact ih _

/-- The empty controlled negations of a program do not change its effect. -/
theorem runOps_filter (ops : List (List ℕ)) (s : ℕ → Bool) :
    runOps ops s = runOps (ops.filter fun op => !op.isEmpty) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | nil => exact ih s
    | cons a op => exact ih _

/-- The formula of a program of nonempty controlled negations on the wires `0, …, max e out`,
without a state: a unit clause that forces `false` at the start on the wire `0` and on each
wire after `e`, the clauses of the controlled negations, and a unit clause that forces `true`
on the variable that holds the value of the wire `out` at the end. -/
def wireCNF (e out : ℕ) (ops : List (List ℕ)) : CNF :=
  (((List.range (max e out + 1)).filter fun w => decide (w = 0 ∨ e < w)).map
      fun w => [(w, false)]) ++ progClauses (max e out + 1) ops ++
    [[(curVar (max e out + 1) ops ops.length out, true)]]

/-- **The formula of a program without a state**: its variables are the wires `0, …, max e out`
and one more for each nonempty controlled negation, and its clauses are those of the program
without its empty controlled negations. -/
theorem verifierCNF_eq (e out : ℕ) (ops : List (List ℕ)) :
    verifierCNF e out ops =
      (max e out + 1 + (ops.filter fun op => !op.isEmpty).length,
        wireCNF e out (ops.filter fun op => !op.isEmpty)) := by
  have hne : ∀ op ∈ ops.filter fun op => !op.isEmpty, op ≠ [] := fun op hop => by
    simpa using (List.mem_filter.1 hop).2
  unfold verifierCNF
  simp only
  rw [foldl_cnfStep_filter, foldl_cnfStep _ hne]
  simp only [getD_map_curVar]
  rfl

/-! ### The satisfying assignments are the runs -/

/-- A property of the members of a list paired with their indices holds for all the pairs
exactly when it holds at every index. -/
theorem forall_mem_zipIdx {α : Type*} (l : List α) (P : α × ℕ → Prop) :
    (∀ p ∈ l.zipIdx, P p) ↔ ∀ i (hi : i < l.length), P (l[i], i) := by
  constructor
  · intro h i hi
    exact h _ (by simp [List.mem_zipIdx_iff_getElem?])
  · rintro h ⟨a, i⟩ hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    obtain ⟨hi, h'⟩ := List.getElem?_eq_some_iff.1 hp
    have := h i hi
    rwa [show l[i] = a from h'] at this

/-- The formula of a program holds exactly when the variables of the wire `0` and of the wires
after `e` hold `false` at the start, the new variable of each controlled negation holds the
value of its last wire, negated when its controls hold `true`, and the variable of the wire
`out` at the end holds `true`. -/
theorem cnfEval_wireCNF (σ : ℕ → Bool) (e out : ℕ) (ops : List (List ℕ)) :
    cnfEval σ (wireCNF e out ops) = true ↔
      (∀ w, w ≤ max e out → w = 0 ∨ e < w → σ w = false) ∧
      (∀ i (hi : i < ops.length), σ (max e out + 1 + i) =
          xor (σ (curVar (max e out + 1) ops i (ops[i].getLast?.getD 0)))
            ((ops[i].dropLast.map (curVar (max e out + 1) ops i)).all σ)) ∧
      σ (curVar (max e out + 1) ops ops.length out) = true := by
  unfold wireCNF
  rw [cnfEval_append, cnfEval_append, Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [cnfEval_eq_true_iff, List.mem_map, List.mem_filter, List.mem_range,
      forall_exists_index, and_imp, decide_eq_true_iff]
    constructor
    · intro h w hw hwe
      have := h [(w, false)] w (Nat.lt_succ_of_le hw) hwe rfl
      simpa [clauseEval] using this
    · rintro h c w hw hwe rfl
      have := h w (Nat.le_of_lt_succ hw) hwe
      simpa [clauseEval] using this
  · have : cnfEval σ (progClauses (max e out + 1) ops) = true ↔
        ∀ p ∈ ops.zipIdx, cnfEval σ (opClauses (p.1.dropLast.map (curVar (max e out + 1) ops p.2))
          (curVar (max e out + 1) ops p.2 (p.1.getLast?.getD 0)) (max e out + 1 + p.2)) = true := by
      simp [progClauses, cnfEval, List.all_flatMap]
    rw [this, forall_mem_zipIdx]
    exact forall₂_congr fun i hi => cnfEval_opClauses σ _ _ _
  · simp [cnfEval, clauseEval]

/-- Let the variables below `B` hold the values `s` of the wires at the start, and let the new
variable of each of the first `i` controlled negations hold the value of its last wire after
it. Then after `i` controlled negations the variable of each wire below `B` holds the value of
that wire. -/
theorem apply_curVar_eq {B : ℕ} {ops : List (List ℕ)} {σ s : ℕ → Bool}
    (h₀ : ∀ w < B, σ w = s w) {i : ℕ} (hi : i ≤ ops.length)
    (h : ∀ j (hj : j < ops.length), j < i →
      σ (B + j) = runOps (ops.take (j + 1)) s (ops[j].getLast?.getD 0))
    {w : ℕ} (hw : w < B) : σ (curVar B ops i w) = runOps (ops.take i) s w := by
  induction i generalizing w with
  | zero => rw [curVar_zero ops hw, List.take_zero, runOps_nil]; exact h₀ w hw
  | succ i ih =>
    have hi' : i < ops.length := hi
    rw [curVar_succ hi' hw]
    split_ifs with hlast
    · rw [h i hi' i.lt_succ_self, hlast, Option.getD_some]
    · rw [ih hi'.le (fun j hj hji => h j hj (hji.trans i.lt_succ_self)) hw,
        List.take_succ_eq_append_getElem hi', runOps_append, runOps_cons, runOps_nil]
      refine (applyOp_of_ne _ fun c hc hwc => hlast ?_).symm
      rw [hwc]
      exact hc

/-- Let the variables below `B` hold the values `s` of the wires at the start, and let the new
variable of each of the first `i` controlled negations hold the value of its last wire after
it. Then the value that the clauses of the controlled negation of index `i` ask of its new
variable is the value of its last wire after it. -/
theorem xor_apply_curVar_eq {B : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a < B) {σ s : ℕ → Bool}
    (h₀ : ∀ w < B, σ w = s w) {i : ℕ} (hi : i < ops.length)
    (h : ∀ j (hj : j < ops.length), j < i →
      σ (B + j) = runOps (ops.take (j + 1)) s (ops[j].getLast?.getD 0)) :
    xor (σ (curVar B ops i (ops[i].getLast?.getD 0)))
        ((ops[i].dropLast.map (curVar B ops i)).all σ) =
      runOps (ops.take (i + 1)) s (ops[i].getLast?.getD 0) := by
  obtain ⟨hne, hlt⟩ := hops _ (List.getElem_mem hi)
  have hlast : ops[i].getLast?.getD 0 = ops[i].getLast hne := by
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
  have hall : (ops[i].dropLast.map (curVar B ops i)).all σ =
      ops[i].dropLast.all (runOps (ops.take i) s) := by
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun a ha => by
      rw [Function.comp_apply, apply_curVar_eq h₀ hi.le h (hlt a (List.mem_of_mem_dropLast ha))]
  rw [List.take_succ_eq_append_getElem hi, runOps_append, runOps_cons, runOps_nil, hlast,
    applyOp_getLast hne, hall,
    apply_curVar_eq h₀ hi.le h (hlt _ (List.getLast_mem hne))]

/-- Let the variables below `B` hold the values `s` of the wires at the start. The new variable
of each controlled negation satisfies its clauses exactly when it holds the value of the last
wire of that controlled negation after it, in the run of the program from `s`. -/
theorem forall_apply_eq_xor_iff {B : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a < B) {σ s : ℕ → Bool}
    (h₀ : ∀ w < B, σ w = s w) :
    (∀ i (hi : i < ops.length), σ (B + i) =
        xor (σ (curVar B ops i (ops[i].getLast?.getD 0)))
          ((ops[i].dropLast.map (curVar B ops i)).all σ)) ↔
      ∀ i (hi : i < ops.length),
        σ (B + i) = runOps (ops.take (i + 1)) s (ops[i].getLast?.getD 0) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [h i hi, xor_apply_curVar_eq hops h₀ hi fun j hj hji => ih j hji hj]
  · intro h i hi
    rw [h i hi, xor_apply_curVar_eq hops h₀ hi fun j hj _ => h j hj]

/-- Values of the variables below `B` that are `false` at `0` and after `e` are the values of
the wires when the word of the values of the variables `1, …, e` is written from the wire `1`
on. -/
theorem eq_loadWord_ofFn {e B : ℕ} {τ : ℕ → Bool}
    (h : ∀ w, w < B → w = 0 ∨ e < w → τ w = false) {w : ℕ} (hw : w < B) :
    τ w = loadWord 1 (List.ofFn fun k : Fin e => τ (1 + k)) w := by
  unfold loadWord
  by_cases h1 : w = 0 ∨ e < w
  · rw [h w hw h1]
    by_cases h2 : 1 ≤ w
    · have hge : (List.ofFn fun k : Fin e => τ (1 + k)).length ≤ w - 1 := by
        rw [List.length_ofFn]
        omega
      rw [List.getD_eq_default _ _ hge, Bool.and_false]
    · rw [decide_eq_false h2, Bool.false_and]
  · have hlt : w - 1 < (List.ofFn fun k : Fin e => τ (1 + k)).length := by
      rw [List.length_ofFn]
      omega
    rw [decide_eq_true (by omega : 1 ≤ w), Bool.true_and, List.getD_eq_getElem _ _ hlt,
      List.getElem_ofFn]
    congr 1
    simp only
    omega

/-- A word of `e` bits written from the wire `1` on leaves `false` on the wire `0` and on the
wires after `e`. -/
theorem loadWord_eq_false_of_or {e : ℕ} {y : List Bool} (hy : y.length = e) {w : ℕ}
    (hw : w = 0 ∨ e < w) : loadWord 1 y w = false := by
  unfold loadWord
  by_cases h2 : 1 ≤ w
  · rw [List.getD_eq_default _ _ (by omega), Bool.and_false]
  · rw [decide_eq_false h2, Bool.false_and]

/-- A word of `e` bits written from the wire `1` on is read back from the wires `1, …, e`. -/
theorem ofFn_loadWord {e : ℕ} {y : List Bool} (hy : y.length = e) :
    (List.ofFn fun k : Fin e => loadWord 1 y (1 + k)) = y := by
  refine List.ext_getElem (by rw [List.length_ofFn, hy]) fun k h₁ h₂ => ?_
  rw [List.getElem_ofFn, loadWord_add, List.getD_eq_getElem _ _ h₂]

/-- **The satisfying assignments are the runs.** Let every controlled negation of the program
`ops` be nonempty with wires at most `max e out`. The formula of the program holds under the
values `σ` exactly when the variables of the wire `0` and of the wires after `e` hold `false`,
the new variable of each controlled negation holds the value of its last wire after it, in the
run of the program from the word `y` of the values of the variables `1, …, e` written from the
wire `1` on, and this run ends with `true` on the wire `out`. -/
theorem cnfEval_wireCNF_iff {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out) (σ : ℕ → Bool) :
    cnfEval σ (wireCNF e out ops) = true ↔
      (∀ w, w ≤ max e out → w = 0 ∨ e < w → σ w = false) ∧
      (∀ i (hi : i < ops.length), σ (max e out + 1 + i) =
        runOps (ops.take (i + 1)) (loadWord 1 (List.ofFn fun k : Fin e => σ (1 + k)))
          (ops[i].getLast?.getD 0)) ∧
      runOps ops (loadWord 1 (List.ofFn fun k : Fin e => σ (1 + k))) out = true := by
  have hops' : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a < max e out + 1 := fun op hop =>
    ⟨(hops op hop).1, fun a ha => Nat.lt_succ_of_le ((hops op hop).2 a ha)⟩
  rw [cnfEval_wireCNF]
  refine and_congr_right fun h1 => ?_
  have h₀ : ∀ w < max e out + 1,
      σ w = loadWord 1 (List.ofFn fun k : Fin e => σ (1 + k)) w := fun w hw =>
    eq_loadWord_ofFn (fun w hw => h1 w (Nat.le_of_lt_succ hw)) hw
  rw [forall_apply_eq_xor_iff hops' h₀]
  refine and_congr_right fun h2 => ?_
  rw [apply_curVar_eq h₀ le_rfl (fun j hj _ => h2 j hj)
    (Nat.lt_succ_of_le (le_max_right e out)), List.take_length]

/-- Two satisfying assignments of the formula of a program with the same values on the
variables `1, …, e` have the same values on all the variables of the formula. -/
theorem eq_of_cnfEval_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out) {σ σ' : ℕ → Bool}
    (hσ : cnfEval σ (wireCNF e out ops) = true) (hσ' : cnfEval σ' (wireCNF e out ops) = true)
    (h : (List.ofFn fun k : Fin e => σ (1 + k)) = List.ofFn fun k : Fin e => σ' (1 + k))
    {v : ℕ} (hv : v < max e out + 1 + ops.length) : σ v = σ' v := by
  obtain ⟨h1, h2, -⟩ := (cnfEval_wireCNF_iff hops σ).1 hσ
  obtain ⟨h1', h2', -⟩ := (cnfEval_wireCNF_iff hops σ').1 hσ'
  by_cases hvB : v < max e out + 1
  · rw [eq_loadWord_ofFn (τ := σ) (fun w hw => h1 w (Nat.le_of_lt_succ hw)) hvB,
      eq_loadWord_ofFn (τ := σ') (fun w hw => h1' w (Nat.le_of_lt_succ hw)) hvB, h]
  · obtain ⟨i, rfl⟩ : ∃ i, v = max e out + 1 + i := ⟨v - (max e out + 1), by omega⟩
    have hi : i < ops.length := by omega
    rw [h2 i hi, h2' i hi, h]

/-- Every word `y` of `e` bits from which the program leads to `true` on the wire `out` is the
word of the values of the variables `1, …, e` in a satisfying assignment of the formula. -/
theorem exists_cnfEval_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out) {y : List Bool} (hy : y.length = e)
    (hR : runOps ops (loadWord 1 y) out = true) :
    ∃ σ : Fin (max e out + 1 + ops.length) → Bool,
      cnfEval (extend σ) (wireCNF e out ops) = true ∧
        (List.ofFn fun k : Fin e => extend σ (1 + k)) = y := by
  let σ : Fin (max e out + 1 + ops.length) → Bool := fun v =>
    if h : (v : ℕ) < max e out + 1 then loadWord 1 y v
    else runOps (ops.take ((v : ℕ) - (max e out + 1) + 1)) (loadWord 1 y)
      ((ops[(v : ℕ) - (max e out + 1)]'(by omega)).getLast?.getD 0)
  have hlow : ∀ w, w < max e out + 1 → extend σ w = loadWord 1 y w := fun w hw => by
    rw [extend, dif_pos (by omega)]
    exact dif_pos hw
  have hhigh : ∀ i (hi : i < ops.length), extend σ (max e out + 1 + i) =
      runOps (ops.take (i + 1)) (loadWord 1 y) (ops[i].getLast?.getD 0) := fun i hi => by
    rw [extend, dif_pos (by omega)]
    simp only [σ]
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have hy' : (List.ofFn fun k : Fin e => extend σ (1 + k)) = y := by
    have h : (fun k : Fin e => extend σ (1 + k)) = fun k : Fin e => loadWord 1 y (1 + k) :=
      funext fun k => hlow _ (by have := le_max_left e out; omega)
    rw [h, ofFn_loadWord hy]
  refine ⟨σ, (cnfEval_wireCNF_iff hops _).2 ⟨fun w hw hwe => ?_, fun i hi => ?_, ?_⟩, hy'⟩
  · rw [hlow w (Nat.lt_succ_of_le hw)]
    exact loadWord_eq_false_of_or hy hwe
  · rw [hy', hhigh i hi]
  · rw [hy']
    exact hR

/-- **The number of satisfying assignments.** Let every controlled negation of the program
`ops` be nonempty with wires at most `max e out`. The formula of the program, on its
`max e out + 1 + ops.length` variables, has as many satisfying assignments as there are words
`y` of `e` bits such that the program, started with `y` on the wires `1, …, e` and `false` on
every other wire, leaves `true` on the wire `out`. -/
theorem natCard_cnfEval_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out) :
    Nat.card {σ : Fin (max e out + 1 + ops.length) → Bool //
        cnfEval (extend σ) (wireCNF e out ops) = true} =
      Nat.card {y : List Bool // y.length = e ∧ runOps ops (loadWord 1 y) out = true} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun σ => ⟨List.ofFn fun k : Fin e => extend σ.1 (1 + k), List.length_ofFn,
      ((cnfEval_wireCNF_iff hops _).1 σ.2).2.2⟩) ⟨fun σ σ' h => ?_, fun y => ?_⟩)
  · refine Subtype.ext (funext fun v => ?_)
    rw [← extend_val σ.1 v, ← extend_val σ'.1 v]
    exact eq_of_cnfEval_wireCNF hops σ.2 σ'.2 (congrArg Subtype.val h) v.2
  · obtain ⟨σ, hσ, hσy⟩ := exists_cnfEval_wireCNF hops y.2.1 y.2.2
    exact ⟨⟨σ, hσ⟩, Subtype.ext hσy⟩

/-- The variables of the formula of a program of nonempty controlled negations with wires at
most `max e out` are below `max e out + 1 + ops.length`. -/
theorem fst_lt_of_mem_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out) :
    ∀ c ∈ wireCNF e out ops, ∀ l ∈ c, l.1 < max e out + 1 + ops.length := by
  intro c hc l hl
  unfold wireCNF at hc
  rw [List.mem_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
    have hw' := List.mem_range.1 (List.mem_filter.1 hw).1
    rw [List.mem_singleton] at hl
    rw [hl]
    exact hw'.trans_le (Nat.le_add_right _ _)
  · obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
    rw [List.mem_zipIdx_iff_getElem?] at hp
    obtain ⟨hi, hp⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨hne, hle⟩ := hops p.1 (hp ▸ List.getElem_mem hi)
    rcases (forall_mem_opClauses _ _ _ c hc).2 l hl with h | h | h
    · rw [h]
      omega
    · rw [h]
      have := curVar_lt (B := max e out + 1) hi.le (w := p.1.getLast?.getD 0) (by
        rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
        exact Nat.lt_succ_of_le (hle _ (List.getLast_mem hne)))
      omega
    · obtain ⟨a, ha, h⟩ := List.mem_map.1 h
      rw [← h]
      have := curVar_lt (B := max e out + 1) hi.le (w := a)
        (Nat.lt_succ_of_le (hle a (List.mem_of_mem_dropLast ha)))
      omega
  · rw [List.mem_singleton] at hc
    rw [hc, List.mem_singleton] at hl
    rw [hl]
    exact curVar_lt le_rfl (Nat.lt_succ_of_le (le_max_right e out))

/-- The clauses of the formula of a program of controlled negations with at most three wires
have at most four literals. -/
theorem length_le_of_mem_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.length ≤ 3) : ∀ c ∈ wireCNF e out ops, c.length ≤ 4 := by
  intro c hc
  unfold wireCNF at hc
  rw [List.mem_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hc
    simp
  · obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
    rw [List.mem_zipIdx_iff_getElem?] at hp
    obtain ⟨hi, hp⟩ := List.getElem?_eq_some_iff.1 hp
    have hlen := hops p.1 (hp ▸ List.getElem_mem hi)
    have h₂ := (forall_mem_opClauses _ _ _ c hc).1
    rw [List.length_map, List.length_dropLast] at h₂
    omega
  · rw [List.mem_singleton] at hc
    rw [hc]
    simp

/-! ### The four statements on the formula of a program -/

/-- The nonempty controlled negations of a program whose wires are at most `max e out`. -/
theorem forall_mem_filter_isEmpty {b : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, ∀ a ∈ op, a ≤ b) :
    ∀ op ∈ ops.filter fun op => !op.isEmpty, op ≠ [] ∧ ∀ a ∈ op, a ≤ b := fun op hop =>
  ⟨by simpa using (List.mem_filter.1 hop).2, hops op (List.mem_filter.1 hop).1⟩

/-- **L1.** The formula of a program has as many satisfying assignments as the program has
words `y` of `e` bits that it accepts. -/
theorem numSat_verifierCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, ∀ a ∈ op, a ≤ max e out) :
    numSat (verifierCNF e out ops).1 (verifierCNF e out ops).2 =
      Nat.card {y : List Bool // y.length = e ∧ runOps ops (loadWord 1 y) out = true} := by
  have hops' := forall_mem_filter_isEmpty hops
  rw [verifierCNF_eq]
  refine (numSat_eq_natCard (fst_lt_of_mem_wireCNF hops')).trans
    ((natCard_cnfEval_wireCNF hops').trans ?_)
  simp only [← runOps_filter]

/-- The variables of the formula of a program are below its number of variables. -/
theorem fst_lt_of_mem_verifierCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, ∀ a ∈ op, a ≤ max e out) :
    ∀ c ∈ (verifierCNF e out ops).2, ∀ l ∈ c, l.1 < (verifierCNF e out ops).1 := by
  rw [verifierCNF_eq]
  exact fst_lt_of_mem_wireCNF (forall_mem_filter_isEmpty hops)

/-- The clauses of the formula of a program of controlled negations with at most three wires
have at most four literals. -/
theorem length_le_of_mem_verifierCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.length ≤ 3) :
    ∀ c ∈ (verifierCNF e out ops).2, c.length ≤ 4 := by
  rw [verifierCNF_eq]
  exact length_le_of_mem_wireCNF fun op hop => hops op (List.mem_filter.1 hop).1

/-! ### The formula is written in polynomial time -/

section PolyTime

open Complexity

variable {γ : Type} [PCode γ]

/-- The clauses of a controlled negation are written in polynomial time. -/
theorem polyTime_opClauses {ctrl : γ → List ℕ} {t n : γ → ℕ} (hctrl : PolyTime ctrl)
    (ht : PolyTime t) (hn : PolyTime n) : PolyTime fun c => opClauses (ctrl c) (t c) (n c) := by
  unfold opClauses
  fun_prop

/-- The test that the last member of a list is `w`, through the first member of the mirror
image. -/
theorem getLast?_beq_some (op : List ℕ) (w : ℕ) :
    (op.getLast? == some w) = (!op.isEmpty && decide (op.reverse.head?.getD 0 = w)) := by
  cases op using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a => simp [beq_eq_decide]

/-- The variable of a wire through the functions on lists of the polynomial-time layer: the
first `i` controlled negations are taken by a number at most the length of the program. -/
theorem curVar_eq (B : ℕ) (ops : List (List ℕ)) (i w : ℕ) :
    curVar B ops i w =
      if w < B then
        ((((ops.take (min i ops.length)).zip (List.range (min i ops.length))).filter fun p =>
          !p.1.isEmpty && decide (p.1.reverse.head?.getD 0 = w)).map
            fun p => B + p.2).reverse.head?.getD w
      else 0 := by
  unfold curVar
  rw [List.head?_reverse, List.zipIdx_eq_zip_range', List.length_take, ← List.range_eq_range',
    ← List.take_eq_take_min]
  congr 5
  funext p
  exact getLast?_beq_some p.1 w

/-- The variable that holds the value of a wire after some steps is computed in polynomial
time. -/
theorem polyTime_curVar {B i w : γ → ℕ} {ops : γ → List (List ℕ)} (hB : PolyTime B)
    (hops : PolyTime ops) (hi : PolyTime i) (hw : PolyTime w) :
    PolyTime fun c => curVar (B c) (ops c) (i c) (w c) := by
  have hm : PolyTime fun c => List.replicate (min (i c) (ops c).length) () :=
    PolyTime.unaryMin hi hops.length
  simp only [curVar_eq]
  have h1 : PolyTime fun c => (ops c).take (min (i c) (ops c).length) := PolyTime.take hm hops
  have h2 : PolyTime fun c => List.range (min (i c) (ops c).length) := PolyTime.listRange hm
  have h3 : PolyTime fun c => ((ops c).take (min (i c) (ops c).length)).zip
      (List.range (min (i c) (ops c).length)) := h1.zip h2
  have h4 : PolyTime fun x : γ × (List ℕ × ℕ) =>
      !x.2.1.isEmpty && decide (x.2.1.reverse.head?.getD 0 = w x.1) := by
    fun_prop
  have h5 : PolyTime fun c => (((ops c).take (min (i c) (ops c).length)).zip
      (List.range (min (i c) (ops c).length))).filter fun p =>
        !p.1.isEmpty && decide (p.1.reverse.head?.getD 0 = w c) :=
    PolyTime.filter (p := fun c (p : List ℕ × ℕ) =>
      !p.1.isEmpty && decide (p.1.reverse.head?.getD 0 = w c)) h4 h3
  have h6 : PolyTime fun c => ((((ops c).take (min (i c) (ops c).length)).zip
      (List.range (min (i c) (ops c).length))).filter fun p =>
        !p.1.isEmpty && decide (p.1.reverse.head?.getD 0 = w c)).map fun p => B c + p.2 :=
    PolyTime.map (g := fun c (p : List ℕ × ℕ) => B c + p.2) (by fun_prop) h5
  exact PolyTime.ite (PolyTime.natLT hw hB) ((h6.reverse.head?).getD hw) (polyTime_const 0)

/-- The clauses of the controlled negations of a program are written in polynomial time. -/
theorem polyTime_progClauses {B : γ → ℕ} {ops : γ → List (List ℕ)} (hB : PolyTime B)
    (hops : PolyTime ops) : PolyTime fun c => progClauses (B c) (ops c) := by
  have hz : PolyTime fun c => (ops c).zip (List.range (ops c).length) :=
    hops.zip (PolyTime.listRange hops.length)
  have hcs : PolyTime fun x : γ × (List ℕ × ℕ) =>
      x.2.1.reverse.tail.reverse.map (curVar (B x.1) (ops x.1) x.2.2) :=
    PolyTime.map (g := fun (x : γ × (List ℕ × ℕ)) (a : ℕ) => curVar (B x.1) (ops x.1) x.2.2 a)
      (polyTime_curVar (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop)
  have ht : PolyTime fun x : γ × (List ℕ × ℕ) =>
      curVar (B x.1) (ops x.1) x.2.2 (x.2.1.reverse.head?.getD 0) :=
    polyTime_curVar (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hg : PolyTime fun x : γ × (List ℕ × ℕ) =>
      opClauses (x.2.1.reverse.tail.reverse.map (curVar (B x.1) (ops x.1) x.2.2))
        (curVar (B x.1) (ops x.1) x.2.2 (x.2.1.reverse.head?.getD 0)) (B x.1 + x.2.2) :=
    polyTime_opClauses hcs ht (by fun_prop)
  refine (PolyTime.flatMap (g := fun c (p : List ℕ × ℕ) =>
    opClauses (p.1.reverse.tail.reverse.map (curVar (B c) (ops c) p.2))
      (curVar (B c) (ops c) p.2 (p.1.reverse.head?.getD 0)) (B c + p.2)) hg hz).congr fun c => ?_
  unfold progClauses
  rw [List.zipIdx_eq_zip_range', ← List.range_eq_range']
  refine List.flatMap_congr fun p _ => ?_
  rw [List.tail_reverse, List.reverse_reverse, List.head?_reverse]

/-- The larger of two numbers computed in unary is computed in unary in polynomial time. -/
theorem polyTime_unaryMax {e out : γ → ℕ} (he : PolyTime fun c => List.replicate (e c) ())
    (hout : PolyTime fun c => List.replicate (out c) ()) :
    PolyTime fun c => List.replicate (max (e c) (out c)) () :=
  (he.append (PolyTime.drop he hout)).congr fun c => by
    rw [List.drop_replicate, List.replicate_append_replicate]
    congr 1
    omega

/-- The formula of a program without a state is written in polynomial time from the program,
the number of certificate wires in unary and the answer wire in unary. -/
theorem polyTime_wireCNF {e out : γ → ℕ} {ops : γ → List (List ℕ)}
    (he : PolyTime fun c => List.replicate (e c) ())
    (hout : PolyTime fun c => List.replicate (out c) ()) (hops : PolyTime ops) :
    PolyTime fun c => wireCNF (e c) (out c) (ops c) := by
  have hBu : PolyTime fun c => List.replicate (max (e c) (out c) + 1) () :=
    ((polyTime_unaryMax he hout).append (polyTime_const (List.replicate 1 ()))).congr fun c => by
      rw [List.replicate_append_replicate]
  have hB : PolyTime fun c => max (e c) (out c) + 1 := PolyTime.of_unary hBu
  have he' : PolyTime e := PolyTime.of_unary he
  have hout' : PolyTime out := PolyTime.of_unary hout
  have h1 : PolyTime fun c => ((List.range (max (e c) (out c) + 1)).filter fun w =>
      decide (w = 0 ∨ e c < w)).map fun w => [(w, false)] := by
    have hp : PolyTime fun x : γ × ℕ => decide (x.2 = 0 ∨ e x.1 < x.2) := by
      have : PolyTime fun x : γ × ℕ => !(decide (1 ≤ x.2) && decide (x.2 ≤ e x.1)) := by
        fun_prop
      refine this.congr fun x => ?_
      rw [← Bool.decide_and, ← decide_not]
      exact decide_eq_decide.2 (by omega)
    exact PolyTime.map (g := fun (_ : γ) (w : ℕ) => [(w, false)]) (by fun_prop)
      (PolyTime.filter (p := fun c w => decide (w = 0 ∨ e c < w)) hp (PolyTime.listRange hBu))
  have h3 : PolyTime fun c =>
      [[(curVar (max (e c) (out c) + 1) (ops c) (ops c).length (out c), true)]] := by
    have := polyTime_curVar hB hops hops.natLength hout'
    fun_prop
  exact (h1.append (polyTime_progClauses hB hops)).append h3

/-- The formula of a program is written in polynomial time, its number of variables in unary. -/
theorem polyTime_verifierCNF {e out : γ → ℕ} {ops : γ → List (List ℕ)}
    (he : PolyTime fun c => List.replicate (e c) ())
    (hout : PolyTime fun c => List.replicate (out c) ()) (hops : PolyTime ops) :
    (PolyTime fun c => (verifierCNF (e c) (out c) (ops c)).2) ∧
      PolyTime fun c => List.replicate (verifierCNF (e c) (out c) (ops c)).1 () := by
  have hops' : PolyTime fun c => (ops c).filter fun op => !op.isEmpty :=
    PolyTime.filter (p := fun (_ : γ) (op : List ℕ) => !op.isEmpty) (by fun_prop) hops
  constructor
  · exact (polyTime_wireCNF he hout hops').congr fun c => by rw [verifierCNF_eq]
  · refine ((((polyTime_unaryMax he hout).append (polyTime_const (List.replicate 1 ()))).append
      hops'.length).congr fun c => ?_)
    rw [verifierCNF_eq, List.replicate_append_replicate, List.replicate_append_replicate]

/-- **Counting functions count satisfying assignments.** For every function `g` in #P there are
formulas in conjunctive normal form `Φ x` on `V x ≥ 1` variables, written in polynomial time
(the number of variables in unary), in which every clause has at most four literals, such that
`g x` is the number of satisfying assignments of `Φ x`. -/
theorem exists_cnf_of_sharpP {g : List Bool → ℕ} (hg : SharpP g) :
    ∃ (Φ : List Bool → CNF) (V : List Bool → ℕ),
      PolyTime Φ ∧ PolyTime (fun x => List.replicate (V x) ()) ∧
      ∀ x, 0 < V x ∧ (∀ c ∈ Φ x, c.length ≤ 4 ∧ ∀ l ∈ c, l.1 < V x) ∧
        numSat (V x) (Φ x) = g x := by
  obtain ⟨R, q, hR, hg⟩ := hg
  obtain ⟨ops, out, hops, hout, h⟩ := JonesCounting.exists_verifierOps_of_inFP hR q
  have he : PolyTime fun x : List Bool => List.replicate (q.eval x.length) () :=
    ((polyTime_unary_eval q).comp polyTime_length).congr fun x => by rw [List.length_replicate]
  have hle : ∀ x, ∀ op ∈ ops x, ∀ a ∈ op, a ≤ max (q.eval x.length) (out x) := fun x op hop a ha =>
    (((h x).2.1 op hop).2.2.2 a ha).2.trans (le_max_right _ _)
  refine ⟨fun x => (verifierCNF (q.eval x.length) (out x) (ops x)).2,
    fun x => (verifierCNF (q.eval x.length) (out x) (ops x)).1,
    (polyTime_verifierCNF he hout hops).1, (polyTime_verifierCNF he hout hops).2,
    fun x => ⟨?_, fun c hc => ⟨?_, fst_lt_of_mem_verifierCNF (hle x) c hc⟩, ?_⟩⟩
  · change 0 < (verifierCNF (q.eval x.length) (out x) (ops x)).1
    rw [verifierCNF_eq]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
  · exact length_le_of_mem_verifierCNF (fun op hop => ((h x).2.1 op hop).2.1) c hc
  · rw [numSat_verifierCNF (hle x), hg x]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => and_congr_right fun hy => ?_)
    rw [(h x).2.2 y hy]

end PolyTime

end JonesDichotomy
