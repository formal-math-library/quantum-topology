/-
The standard R-matrices of the classical series are triangular and invertible.
-/
import Canon.Hopf.FRT.Classical.RMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Triangularity of the standard R-matrices

The matrix `R` of a classical series is triangular for the first index: apart from the diagonal
it lowers the first index of the column. Its diagonal has no zero, so it is invertible, and so is
its composite with the transposition.
-/

namespace FurtherTheory.ClassicalRMatrix

open Matrix

universe u

variable {k : Type u} [Field k] (S : ClassicalSeries) (n : ℕ) (t : kˣ)

/-- Off the diagonal the R-matrix has entries only where the first index of the row is above
that of the column. -/
theorem rMatrix_eq_zero_of_ne {x y : Fin (S.dim n) × Fin (S.dim n)} (h : x ≠ y)
    (h1 : ¬ y.1 < x.1) : S.rMatrix n t x y = 0 := by
  have h' : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun e => h (Prod.ext e.1.symm e.2.symm)
  simp [ClassicalSeries.rMatrix, h', h1]

/-- The diagonal of the R-matrix has no zero. -/
theorem rMatrix_diag_ne_zero (x : Fin (S.dim n) × Fin (S.dim n)) :
    S.rMatrix n t x x ≠ 0 := by
  simp only [ClassicalSeries.rMatrix, Matrix.of_apply, lt_irrefl, false_and, and_false, and_self,
    if_true, if_false, add_zero, sub_zero]
  split_ifs <;> simp [t.ne_zero]

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix : IsUnit (S.rMatrix n t) := by
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
  suffices h : ∀ (m : ℕ) (x : Fin (S.dim n) × Fin (S.dim n)), (x.1 : ℕ) = m → v x = w x from
    funext fun x => h _ x rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    have h := congrFun hvw x
    simp only [Matrix.mulVec, dotProduct] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h
    have hrest : ∀ y ∈ Finset.univ.erase x,
        S.rMatrix n t x y * v y = S.rMatrix n t x y * w y := fun y hy => by
      by_cases hlt : y.1 < x.1
      · rw [ih (y.1 : ℕ) (hx ▸ Fin.lt_def.1 hlt) y rfl]
      · rw [rMatrix_eq_zero_of_ne S n t (Finset.ne_of_mem_erase hy).symm hlt]
        simp
    rw [Finset.sum_congr rfl hrest, add_left_inj] at h
    exact mul_left_cancel₀ (rMatrix_diag_ne_zero S n t x) h

/-- The composite of the R-matrix with the transposition is invertible. -/
theorem isUnit_rMatrix_swap : IsUnit ((S.rMatrix n t).submatrix Prod.swap id) :=
  (Matrix.isUnit_submatrix_equiv (Equiv.prodComm _ _) (Equiv.refl _)).2 (isUnit_rMatrix S n t)

end FurtherTheory.ClassicalRMatrix
