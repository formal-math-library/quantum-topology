import Canon.Lemmas.JonesDichotomy.CodeOps
import Canon.Published3.Complexity.SatCount

/-!
# The number of satisfying assignments

The proof of the dichotomy for the Jones polynomial counts the satisfying assignments of a formula
in conjunctive normal form whose variables are natural numbers, and it ignores the literals whose
variable is not below a given number `V`.  This is the official count for the formula in the
variables `0, …, V - 1` that is left.
-/

namespace Published3.Links

open JonesDichotomy

/-- **Satisfying assignments.** For every formula `Φ` and every number `V` the count `numSat V Φ` is
the official number of satisfying assignments of the formula in the variables `0, …, V - 1` that
consists of the literals of `Φ` in these variables. -/
theorem numSat_eq_satCount (V : ℕ) (Φ : JonesDichotomy.CNF) :
    numSat V Φ = Published3.satCount ⟨(Φ.map fun c => c.filterMap fun l =>
      if h : l.1 < V then some ((⟨l.1, h⟩ : Fin V), l.2) else none).toArray⟩ := by
  rw [numSat, Published3.satCount]
  congr 1
  ext σ
  simp only [Std.Sat.CNF.eval, Std.Sat.CNF.Clause.eval, Finset.mem_filter_univ, List.all_toArray,
    List.all_map, List.all_eq_true, Function.comp_apply, List.any_eq_true, List.mem_filterMap,
    beq_iff_eq]
  refine forall₂_congr fun c _ => ⟨?_, ?_⟩
  · rintro ⟨l, hl, h, e⟩
    exact ⟨(⟨l.1, h⟩, l.2), ⟨l, hl, dif_pos h⟩, e⟩
  · rintro ⟨x, ⟨l, hl, hx⟩, e⟩
    split at hx
    next h =>
      cases hx
      exact ⟨l, hl, h, e⟩
    next h => cases hx

/-- The two numbers of satisfying assignments agree on the formulas in the variables
`0, …, V - 1`. -/
theorem numSat_map_val {V : ℕ} (f : List (Std.Sat.CNF.Clause (Fin V))) :
    numSat V (f.map fun c => c.map fun l => ((l.1 : ℕ), l.2)) =
      Published3.satCount ⟨f.toArray⟩ := by
  rw [numSat_eq_satCount]
  congr 1
  simp [Function.comp_def]

end Published3.Links
