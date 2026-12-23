/-
The matrix units of the Hecke algebra along the tower.
-/
import Canon.Lemmas.Hecke.Seminormal.Matrix

/-!
# Matrix units along the tower of Hecke algebras

The matrix units `HeckeAlgebraB.ContentRep.matUnit` of the Hecke algebra on `m` strands, seen in
the Hecke algebra on `m + 1` strands, are sums of matrix units: by the branching rule
`seminormalRep_incl`, the unit of the tableaux `U`, `V` is the sum of the units of the pairs of
tableaux with `m + 1` cells that restrict to `U` and `V` and have the same last cell.

* `HeckeAlgebraB.ContentRep.incl_matUnit_self`: a diagonal matrix unit is the sum of the
  diagonal matrix units of the tableaux obtained by adding one cell.
* `HeckeAlgebraB.ContentRep.matUnit_mul_mul_matUnit`: the compression of an element between two
  matrix units is the matrix unit of the outer tableaux times a matrix entry of the element.
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {m : ℕ} {t : Rˣ}

/-- **Compression by matrix units.** The product of an element of the Hecke algebra with a matrix
unit on each side is the matrix unit of the outer tableaux, times the entry of the seminormal
matrix of the element at the inner tableaux. -/
theorem matUnit_mul_mul_matUnit (ht : Admissible t) {U V W Z : Std m} (h₁ : U.shape = V.shape)
    (h₂ : W.shape = Z.shape) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    matUnit ht U V * x * matUnit ht W Z = seminormalRep ht m x V W • matUnit ht U Z := by
  apply seminormalRep_injective ht m
  rw [map_mul, map_mul, map_smul, seminormalRep_matUnit ht h₁, seminormalRep_matUnit ht h₂,
    Matrix.single_mul_mul_single, one_mul, mul_one]
  by_cases h : U.shape = Z.shape
  · rw [seminormalRep_matUnit ht h, Matrix.smul_single, smul_eq_mul, mul_one]
  · rw [matUnit_of_shape_ne ht h, map_zero, smul_zero,
      seminormalRep_apply_of_shape_ne ht x V W fun e => h (h₁.trans (e.trans h₂)),
      Matrix.single_zero]

/-- The seminormal matrix of a matrix unit seen on one more strand: the entry at two tableaux is
`1` if they restrict to the two tableaux of the unit and have the same last cell, and `0`
otherwise. -/
theorem seminormalRep_incl_matUnit (ht : Admissible t) {U V : Std m} (h : U.shape = V.shape)
    (U' V' : Std (m + 1)) :
    seminormalRep ht (m + 1) (incl ((t : R) - 1) (t : R) (Nat.le_succ m) (matUnit ht U V)) U' V' =
      if U'.trunc = U ∧ V'.trunc = V ∧ U'.box (Fin.last m) = V'.box (Fin.last m) then 1
      else 0 := by
  rw [seminormalRep_incl, seminormalRep_matUnit ht h, Matrix.single_apply]
  by_cases hl : U'.box (Fin.last m) = V'.box (Fin.last m)
  · simp [hl, eq_comm]
  · simp [hl]

/-- **The branching rule for the diagonal matrix units.** A diagonal matrix unit of the Hecke
algebra on `m` strands is, in the Hecke algebra on `m + 1` strands, the sum of the diagonal
matrix units of the tableaux that restrict to its tableau. -/
theorem incl_matUnit_self (ht : Admissible t) (T : Std m) :
    incl ((t : R) - 1) (t : R) (Nat.le_succ m) (matUnit ht T T) =
      ∑ T' ∈ (Finset.univ : Finset (Std (m + 1))).filter (fun T' => T'.trunc = T),
        matUnit ht T' T' := by
  apply seminormalRep_injective ht (m + 1)
  ext U' V'
  rw [seminormalRep_incl_matUnit ht rfl, map_sum, Matrix.sum_apply,
    Finset.sum_congr rfl fun p _ => by rw [seminormalRep_matUnit ht rfl]]
  simp only [Matrix.single_apply]
  by_cases hc : U'.trunc = T ∧ V'.trunc = T ∧ U'.box (Fin.last m) = V'.box (Fin.last m)
  · obtain rfl : U' = V' := Std.ext_trunc_last (hc.1.trans hc.2.1.symm) hc.2.2
    rw [if_pos hc, Finset.sum_eq_single U']
    · simp
    · intro A _ hne
      rw [if_neg]
      rintro ⟨rfl, -⟩
      exact hne rfl
    · intro hn
      exact (hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.1⟩)).elim
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero ?_).symm
    intro A hA
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hc ⟨(Finset.mem_filter.1 hA).2, (Finset.mem_filter.1 hA).2, rfl⟩

end ContentRep

end HeckeAlgebraB
