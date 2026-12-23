import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Sums of new variables for the maps of strands in low degrees

The tuple `KV.strandSum K s` of sums of new variables attached to a partial map `s` of strands,
computed for the maps that occur in the differential from two to three strands and for the
exchange of two strands, and the action on these sums of the tangential automorphism of a tuple
`ins s u`.

## Main results

* `KV.strandSum_none_zero_one`, `KV.strandSum_zero_zero_one`, `KV.strandSum_zero_one_one`,
  `KV.strandSum_zero_one_none`: the substitutions `(y, z)`, `(x + y, z)`, `(x, y + z)` and
  `(x, y)` into three variables.
* `KV.strandSum_one_zero`: the exchange of the two variables.
* `KV.tanExp_ins_apply_strandSum_add`, `KV.tanExp_ins_gen_of_eq_none`: the tangential
  automorphism of `ins s u` on the sum of the two sums of new variables and on the variables
  of the strands where `s` is not defined.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The substitution `(x, y) ↦ (y, z)`. -/
theorem strandSum_none_zero_one :
    strandSum K (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) = ![gen 1, gen 2] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The substitution `(x, y) ↦ (x + y, z)`. -/
theorem strandSum_zero_zero_one :
    strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0 + gen 1, gen 2] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The substitution `(x, y) ↦ (x, y + z)`. -/
theorem strandSum_zero_one_one :
    strandSum K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0, gen 1 + gen 2] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The substitution `(x, y) ↦ (x, y)` into three variables. -/
theorem strandSum_zero_one_none :
    strandSum K (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) = ![gen 0, gen 1] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The exchange of two strands: the substitution `(x, y) ↦ (y, x)`. -/
theorem strandSum_one_zero :
    strandSum K (![some 1, some 0] : Fin 2 → Option (Fin 2)) = ![gen 1, gen 0] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_two]

/-- The tangential automorphism of the tuple `ins s u` sends the sum of the two sums of new
variables to `F (x + y)` with the sums of new variables substituted, `F = exp u`. -/
theorem tanExp_ins_apply_strandSum_add (s : Fin 3 → Option (Fin 2))
    (u : Fin 2 → Ass K (Fin 2)) :
    tanExp (ins s u) (strandSum K s 0 + strandSum K s 1) =
      subst (strandSum K s) (tanExp u (gen 0 + gen 1)) := by
  rw [← tanExp_ins_subst]
  congr 1
  rw [map_add, subst_gen_of_coeff_nil (coeff_nil_strandSum s 0),
    subst_gen_of_coeff_nil (coeff_nil_strandSum s 1)]

/-- The tangential automorphism of the tuple `ins s u` fixes the variables of the strands
where `s` is not defined. -/
theorem tanExp_ins_gen_of_eq_none {m n : ℕ} {s : Fin n → Option (Fin m)}
    (u : Fin m → Ass K (Fin m)) {i : Fin n} (h : s i = none) :
    tanExp (ins s u) (gen i) = gen i := by
  apply tanExp_apply_of_tupleDer_eq_zero
  rw [tupleDer_gen, ins_apply_of_eq_none u h, mul_zero, zero_mul, sub_zero]

end KV
