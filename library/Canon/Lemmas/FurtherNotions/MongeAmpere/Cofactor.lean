/-
Mixed cofactors of three by three matrices.
-/
import Mathlib.Analysis.Matrix.Order

/-!
# Mixed cofactors

The cofactors of a matrix with three rows are quadratic in its entries.  The bilinear form that
belongs to them is symmetric, and positive on positive semidefinite matrices.

## Main definitions

* `FurtherNotions.MongeAmpere.mixedCofactor`
* `FurtherNotions.MongeAmpere.pairing`: the sum of the products of the entries of two matrices.

## Main results

* `FurtherNotions.MongeAmpere.pairing_mixedCofactor_comm`
* `FurtherNotions.MongeAmpere.pairing_mixedCofactor_self`: six times the determinant.
* `FurtherNotions.MongeAmpere.pairing_mixedCofactor_nonneg`
-/

open scoped ComplexOrder MatrixOrder

noncomputable section

namespace FurtherNotions.MongeAmpere

/-- The sum of the products of the entries of two matrices. -/
def pairing (A B : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := ∑ j, ∑ k, A j k * B j k

/-- The symmetric bilinear form of the cofactors: at two equal matrices it is twice the matrix of
the cofactors. -/
def mixedCofactor (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k => A (j + 1) (k + 1) * B (j + 2) (k + 2) - A (j + 1) (k + 2) *
    B (j + 2) (k + 1) + (B (j + 1) (k + 1) * A (j + 2) (k + 2) - B (j + 1) (k + 2) *
      A (j + 2) (k + 1))

variable {A B C : Matrix (Fin 3) (Fin 3) ℂ}

/-- The mixed cofactors are symmetric in all three matrices. -/
theorem pairing_mixedCofactor_comm :
    pairing A (mixedCofactor B C) = pairing B (mixedCofactor A C) := by
  simp only [pairing, mixedCofactor, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceAdd]
  ring

/-- The mixed cofactors of two matrices do not depend on their order. -/
theorem mixedCofactor_comm : mixedCofactor A B = mixedCofactor B A :=
  Matrix.ext fun _ _ => by simp only [mixedCofactor, Matrix.of_apply]; ring

/-- The mixed cofactors of one matrix give six times the determinant. -/
theorem pairing_mixedCofactor_self : pairing A (mixedCofactor A A) = 6 * A.det := by
  simp only [pairing, mixedCofactor, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceAdd,
    Matrix.det_fin_three]
  ring

/-- The mixed cofactors at three matrices of rank one. -/
theorem pairing_mixedCofactor_vecMulVec (x y z : Fin 3 → ℂ) :
    pairing (Matrix.vecMulVec x (star x)) (mixedCofactor (Matrix.vecMulVec y (star y))
      (Matrix.vecMulVec z (star z))) = (Complex.normSq (Matrix.of ![x, y, z]).det : ℂ) := by
  rw [← Complex.mul_conj]
  simp only [pairing, mixedCofactor, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceAdd,
    Matrix.det_fin_three, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, map_sub, map_add,
    map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A positive semidefinite matrix is a sum of matrices of rank one. -/
theorem exists_sum_vecMulVec (hA : A.PosSemidef) : ∃ x : Fin 3 → Fin 3 → ℂ,
    A = ∑ i, Matrix.vecMulVec (x i) (star (x i)) := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  refine ⟨fun i => star (X i), Matrix.ext fun j k => ?_⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The pairing of a finite sum of matrices with a matrix is the sum of the pairings. -/
theorem pairing_sum_left {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    pairing (∑ i ∈ s, F i) B = ∑ i ∈ s, pairing (F i) B := by
  simp only [pairing, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm' (s := s) (t := fun _ => Finset.univ) (t' := Finset.univ)
    (s' := fun _ => s) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- **The mixed cofactors are positive** on positive semidefinite matrices. -/
theorem pairing_mixedCofactor_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) : 0 ≤ pairing A (mixedCofactor B C) := by
  obtain ⟨x, rfl⟩ := exists_sum_vecMulVec hA
  obtain ⟨y, rfl⟩ := exists_sum_vecMulVec hB
  obtain ⟨z, rfl⟩ := exists_sum_vecMulVec hC
  rw [pairing_sum_left]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [pairing_mixedCofactor_comm, pairing_sum_left]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [mixedCofactor_comm, pairing_mixedCofactor_comm, pairing_sum_left]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [pairing_mixedCofactor_vecMulVec]
  exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)

end FurtherNotions.MongeAmpere

end
