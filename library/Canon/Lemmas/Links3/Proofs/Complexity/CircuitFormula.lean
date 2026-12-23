import Canon.Lemmas.JonesDichotomy.VerifierCNF
import Canon.Published3.Complexity.TseitinFormula

/-!
# The formula of a circuit, twice

The formulas of `Canon.Lemmas.JonesDichotomy` are lists of clauses, with numbers as variables, and a
circuit is a list of controlled negations, given by the lists of their wires.  They are compared
with the formulas `Std.Sat.CNF` of the standard library and with the official formula of a
reversible circuit, whose variables are the inputs of the circuit and the outputs of its gates.

## Main results

* `Published3.Links.CircuitFormula.cnfEval_eq`: the value of a formula.
* `Published3.Links.CircuitFormula.toffoliFormula_perm`: the clauses of one gate.
* `Published3.Links.CircuitFormula.clauses_wireCNF`,
  `Published3.Links.CircuitFormula.verifierCNF_eq`: the formula of a circuit.
-/

namespace Published3.Links.CircuitFormula

open JonesDichotomy

/-- The formula of the standard library with the given clauses. -/
def formula (Φ : JonesDichotomy.CNF) : Std.Sat.CNF ℕ := ⟨Φ.toArray⟩

/-- **The value of a formula** under the values of its variables is that of the standard library. -/
theorem cnfEval_eq (σ : ℕ → Bool) (Φ : JonesDichotomy.CNF) :
    cnfEval σ Φ = (formula Φ).eval σ := by
  simp only [cnfEval, Std.Sat.CNF.eval, formula, List.all_toArray]
  rfl

/-- The clauses of a formula, without regard to the order of the clauses or of the literals of a
clause. -/
def clauses {α : Type*} (Φ : Std.Sat.CNF α) : Multiset (Multiset (α × Bool)) :=
  (Φ.clauses.toList.map (↑) : List (Multiset (α × Bool)))

/-- The clauses of a conjunction of two formulas. -/
theorem clauses_append {α : Type*} (Φ Ψ : Std.Sat.CNF α) :
    clauses (Φ ++ Ψ) = clauses Φ + clauses Ψ := by
  simp [clauses, Std.Sat.CNF.Internal.clauses_append]

/-- The clauses of a conjunction of several formulas, after a change of the names of the
variables. -/
theorem clauses_relabel_foldr {α β : Type*} (f : α → β) (L : List (Std.Sat.CNF α)) :
    clauses ((L.foldr (· ++ ·) Std.Sat.CNF.empty).relabel f) =
      (L.map fun Φ => clauses (Φ.relabel f)).sum := by
  induction L with
  | nil => rw [List.foldr_nil, Std.Sat.CNF.relabel_empty]; rfl
  | cons Φ L ih => simp [clauses_append, ih]

/-- The clauses of a list of clauses that is put together from several ones. -/
theorem clauses_formula_flatMap {γ : Type*} (L : List γ) (g : γ → JonesDichotomy.CNF) :
    clauses (formula (L.flatMap g)) = (L.map fun x => clauses (formula (g x))).sum := by
  induction L with
  | nil => simp [clauses, formula]
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp [clauses, formula]

/-- **The clauses of a controlled negation** are those of the official formula of the gate, in
another order. -/
theorem toffoliFormula_perm (ctrl : List ℕ) (t n : ℕ) :
    (toffoliFormula ctrl t n).clauses.toList.Perm (opClauses ctrl t n) := by
  have h : (toffoliFormula ctrl t n).clauses.toList = (ctrl.flatMap fun a =>
      [[(a, true), (t, false), (n, true)], [(a, true), (t, true), (n, false)]]) ++
      [ctrl.map (·, false) ++ [(t, true), (n, true)],
        ctrl.map (·, false) ++ [(t, false), (n, false)]] := by
    simp [toffoliFormula]
  exact h ▸ List.perm_append_comm

/-- The clauses of a gate do not depend on the order of its controls. -/
theorem clauses_toffoliFormula {α : Type*} (C : List α) (t n : α) :
    clauses (toffoliFormula C t n) =
      ((C : Multiset α).bind fun c =>
        ({{(c, true), (t, false), (n, true)}, {(c, true), (t, true), (n, false)}} :
          Multiset (Multiset (α × Bool)))) +
      {(C : Multiset α).map (·, false) + {(t, true), (n, true)},
        (C : Multiset α).map (·, false) + {(t, false), (n, false)}} := by
  have h : (toffoliFormula C t n).clauses.toList = (C.flatMap fun a =>
      [[(a, true), (t, false), (n, true)], [(a, true), (t, true), (n, false)]]) ++
      [C.map (·, false) ++ [(t, true), (n, true)],
        C.map (·, false) ++ [(t, false), (n, false)]] := by
    simp [toffoliFormula]
  rw [clauses, h, List.map_append, List.map_flatMap, ← Multiset.coe_add]
  congr 1
  rw [← Multiset.coe_bind]
  rfl

/-- The formula of a gate after a change of the names of the variables. -/
theorem relabel_toffoliFormula {α β : Type*} (f : α → β) (C : List α) (t n : α) :
    (toffoliFormula C t n).relabel f = toffoliFormula (C.map f) (f t) (f n) := by
  simp [toffoliFormula, Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, List.flatMap_map,
    List.map_flatMap]

/-- The gate of a controlled negation on the wires `0, …, b`: the last wire of the list is its
target, and the others are its controls. -/
def gate (b : ℕ) (op : List ℕ) : Finset (Fin (b + 1)) × Fin (b + 1) :=
  ((op.dropLast.map (Fin.ofNat (b + 1))).toFinset, Fin.ofNat (b + 1) (op.getLast?.getD 0))

/-- The number of a variable of the formula of a circuit with `l` gates on the wires `0, …, b`: the
inputs come first, then the outputs of the gates. -/
def number (b l : ℕ) (v : Fin (b + 1) ⊕ Fin l) : ℕ := finSumFinEquiv v

variable {b : ℕ}

/-- The target of a gate. -/
theorem snd_gate_eq_iff {op : List ℕ} (h : op ≠ []) (hop : ∀ a ∈ op, a ≤ b) (i : Fin (b + 1)) :
    (gate b op).2 = i ↔ op.getLast? = some (i : ℕ) := by
  have ha := hop _ (List.getLast_mem h)
  rw [gate, List.getLast?_eq_some_getLast h, Option.getD_some, Option.some_inj, Fin.ext_iff,
    Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]

/-- The controls of a gate without repeated wires. -/
theorem sort_fst_gate_perm {op : List ℕ} (h : op ≠ []) (hn : op.Nodup) (hop : ∀ a ∈ op, a ≤ b) :
    (((gate b op).1.erase (gate b op).2).sort.map Fin.val).Perm op.dropLast := by
  have hlast : op.getLast h ∉ op.dropLast := fun hmem => by
    rw [← List.dropLast_append_getLast h, List.nodup_append'] at hn
    exact hn.2.2 hmem (List.mem_singleton_self _)
  have hval : ∀ a ∈ op.dropLast, (Fin.ofNat (b + 1) a : ℕ) = a := fun a ha =>
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hop a (List.dropLast_subset op ha)))
  refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map Fin.val_injective)
    (hn.sublist (List.dropLast_sublist op))).2 fun a => ?_
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_erase]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    rwa [hval a ha]
  · intro ha
    refine ⟨Fin.ofNat _ a, ⟨fun he => ?_, List.mem_toFinset.2 (List.mem_map_of_mem ha)⟩, hval a ha⟩
    rw [eq_comm, snd_gate_eq_iff h hop, hval a ha, List.getLast?_eq_some_getLast h,
      Option.some_inj] at he
    exact hlast (he ▸ ha)

/-- The variables that hold the values of the wires are the same. -/
theorem number_wireVariable {ops : List (List ℕ)} (hops : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ b)
    {k : ℕ} (hk : k ≤ ops.length) (i : Fin (b + 1)) :
    number b _ (wireVariable (ops.map (gate b)) k i) = curVar (b + 1) ops k i := by
  induction k with
  | zero => exact (curVar_zero ops i.2).symm
  | succ k ih =>
    obtain ⟨hne, hle⟩ := hops _ (List.getElem_mem hk)
    have h : (∃ hk : k < (ops.map (gate b)).length, (ops.map (gate b))[k].2 = i) ↔
        ops[k].getLast? = some (i : ℕ) := by
      rw [← snd_gate_eq_iff hne hle]
      simp [Nat.lt_of_succ_le hk]
    rw [curVar_succ hk i.2, wireVariable]
    by_cases hi : ops[k].getLast? = some (i : ℕ)
    · rw [dif_pos (h.2 hi), if_pos hi]
      rfl
    · rw [dif_neg (hi ∘ h.1), if_neg hi, ih (Nat.le_of_succ_le hk)]

/-- The clauses of a controlled negation, without regard to their order. -/
theorem clauses_opClauses {C C' : List ℕ} (h : C.Perm C') (t n : ℕ) :
    clauses (formula (opClauses C t n)) = clauses (toffoliFormula C' t n) := by
  refine (Multiset.coe_eq_coe.2 ((toffoliFormula_perm C t n).symm.map _)).trans ?_
  change clauses (toffoliFormula C t n) = _
  rw [clauses_toffoliFormula, clauses_toffoliFormula, Multiset.coe_eq_coe.2 h]

/-- **The formula of a circuit** of controlled negations on the wires `0, …, max e out` has the
clauses of the official formula, up to their order and to the order in a clause, when its variables
are numbered. -/
theorem clauses_wireCNF {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.Nodup ∧ ∀ a ∈ op, a ≤ max e out) :
    clauses (formula (wireCNF e out ops)) =
      clauses ((circuitFormula (ops.map (gate (max e out))) {i | (i : ℕ) ≠ 0 ∧ (i : ℕ) ≤ e}
        (Fin.ofNat _ out)).relabel (number (max e out) _)) := by
  have hops' : ∀ op ∈ ops, op ≠ [] ∧ ∀ a ∈ op, a ≤ max e out := fun op h =>
    ⟨(hops op h).1, (hops op h).2.2⟩
  have happ (Φ Ψ : JonesDichotomy.CNF) : formula (Φ ++ Ψ) = formula Φ ++ formula Ψ :=
    congrArg Std.Sat.CNF.mk (List.append_toArray Φ Ψ).symm
  rw [wireCNF, happ, happ, clauses_append, clauses_append, circuitFormula,
    Std.Sat.CNF.relabel_append, Std.Sat.CNF.relabel_append, clauses_append, clauses_append,
    clauses_relabel_foldr]
  congr 1
  · congr 1
    · -- the inputs that start with `false`
      have h : ((List.range (max e out + 1)).filter fun w => decide (w = 0 ∨ e < w)).Perm
          (({i : Fin (max e out + 1) | (i : ℕ) ≠ 0 ∧ (i : ℕ) ≤ e} : Finset _)ᶜ.sort.map
            Fin.val) := by
        refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          ((Finset.sort_nodup _ _).map Fin.val_injective)).2 fun a => ?_
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map,
          Finset.mem_sort, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and_or, not_not, not_le]
        exact ⟨fun h => ⟨⟨a, h.1⟩, h.2, rfl⟩, fun ⟨i, hi, h⟩ => h ▸ ⟨i.2, hi⟩⟩
      refine (Multiset.coe_eq_coe.2 (((h.map fun w => [(w, false)])).map _)).trans ?_
      simp [clauses, Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, number, Function.comp_def]
    · -- the gates
      rw [progClauses, clauses_formula_flatMap]
      refine congrArg List.sum (List.ext_getElem (by simp) fun k h1 h2 => ?_)
      have hk : k < ops.length := by simpa using h1
      obtain ⟨hne, hn, hle⟩ := hops _ (List.getElem_mem hk)
      have ht : ((gate (max e out) ops[k]).2 : ℕ) = ops[k].getLast?.getD 0 := by
        rw [(snd_gate_eq_iff hne hle _).1 rfl, Option.getD_some]
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Fin.getElem_fin,
        Fin.val_cast, relabel_toffoliFormula, zero_add,
        number_wireVariable hops' hk.le, ht]
      refine clauses_opClauses ?_ _ _
      have h := ((sort_fst_gate_perm hne hn hle).map (curVar (max e out + 1) ops k)).symm
      rw [List.map_map] at h ⊢
      refine h.trans (List.Perm.of_eq (List.map_congr_left fun i _ => ?_))
      exact (number_wireVariable hops' hk.le i).symm
  · -- the output
    have h := number_wireVariable hops' le_rfl (Fin.ofNat _ out)
    have hout : ((Fin.ofNat (max e out + 1) out : Fin _) : ℕ) = out :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (le_max_right _ _))
    rw [hout] at h
    simp [clauses, formula, Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel, ← h]

/-- **The formula of a verifier** with the certificate on the wires `1, …, e` and the answer on the
wire `out` has the variables and the clauses of the official formula of the circuit of its
controlled negations; empty ones do nothing and are left out. -/
theorem verifierCNF_eq {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a ≤ max e out) :
    let gates := (ops.filter fun op => !op.isEmpty).map (gate (max e out))
    (verifierCNF e out ops).1 = Fintype.card (Fin (max e out + 1) ⊕ Fin gates.length) ∧
      clauses (formula (verifierCNF e out ops).2) =
        clauses ((circuitFormula gates {i | (i : ℕ) ≠ 0 ∧ (i : ℕ) ≤ e}
          (Fin.ofNat _ out)).relabel (number (max e out) gates.length)) := by
  rw [JonesDichotomy.verifierCNF_eq]
  refine ⟨by simp, clauses_wireCNF fun op hop => ?_⟩
  obtain ⟨hop, hne⟩ := List.mem_filter.1 hop
  exact ⟨by simpa using hne, hops op hop⟩

end Published3.Links.CircuitFormula
