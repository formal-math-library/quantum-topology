import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Upper triangular matrices carry no Frobenius form

The algebra of upper triangular `2 × 2` matrices over a non-trivial commutative ring has no
linear form whose kernel is free of non-zero left ideals: for every linear form `ε` there is
`x ≠ 0` with `ε (y * x) = 0` for all `y`.  The file depends on Mathlib alone.
-/

namespace Frobenius

section UpperTriangular

variable (R : Type*) [CommRing R]

/-- The algebra of upper triangular `2 × 2` matrices over `R`. -/
def upperTriangular : Subalgebra R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Matrix.algebraMap_matrix_apply]

/-- Membership in `upperTriangular`: the lower left entry vanishes. -/
theorem mem_upperTriangular (M : Matrix (Fin 2) (Fin 2) R) :
    M ∈ upperTriangular R ↔ M 1 0 = 0 := Iff.rfl

/-- Every linear form on the upper triangular `2 × 2` matrices over a non-trivial commutative
ring kills a non-zero left ideal: there is `x ≠ 0` with `ε (y * x) = 0` for all `y`. -/
theorem upperTriangular_exists_ne_zero [Nontrivial R] (ε : upperTriangular R →ₗ[R] R) :
    ∃ x : upperTriangular R, x ≠ 0 ∧ ∀ y : upperTriangular R, ε (y * x) = 0 := by
  classical
  let e11 : upperTriangular R := ⟨Matrix.single 0 0 1, by simp [mem_upperTriangular, Matrix.single]⟩
  let e12 : upperTriangular R := ⟨Matrix.single 0 1 1, by simp [mem_upperTriangular, Matrix.single]⟩
  have hy : ∀ y : upperTriangular R, ∀ p q : R,
      y * (p • e11 + q • e12) = (y : Matrix (Fin 2) (Fin 2) R) 0 0 • (p • e11 + q • e12) := by
    intro y p q
    have h10 : (y : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := y.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e11, e12, Matrix.mul_apply, Matrix.single, h10]
  by_cases hβ : ε e12 = 0
  · refine ⟨e12, ?_, fun y => ?_⟩
    · intro h
      have := congrArg (fun z : upperTriangular R => (z : Matrix (Fin 2) (Fin 2) R) 0 1) h
      simp [e12, Matrix.single] at this
    · have := hy y 0 1
      simp only [zero_smul, zero_add, one_smul] at this
      rw [this, map_smul, hβ, smul_zero]
  · refine ⟨ε e12 • e11 - ε e11 • e12, ?_, fun y => ?_⟩
    · intro h
      have := congrArg (fun z : upperTriangular R => (z : Matrix (Fin 2) (Fin 2) R) 0 0) h
      simp [e11, e12, Matrix.single] at this
      exact hβ this
    · have := hy y (ε e12) (-ε e11)
      rw [neg_smul, ← sub_eq_add_neg] at this
      rw [this, map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_comm (ε e12), sub_self, mul_zero]

end UpperTriangular

end Frobenius
