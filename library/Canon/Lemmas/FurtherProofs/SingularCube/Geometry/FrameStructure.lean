/-
Complex structures on space and time that are given by a frame of space and a unit vector.
-/
import Canon.InstantonFloer.Cobordism
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The complex structure of a frame and a unit vector

A matrix `A` with positive determinant carries the components of the vectors of space in the
left-invariant frame to their coordinates in an orthonormal frame of the metric `Aᵀ A`.  A unit
vector `n` of `ℝ³` gives the complex structure `(a, c) ↦ (-n · c, a n + n × c)` of `ℝ⁴`, in these
coordinates.

## Main definitions and results

* `frameStructure A n`: the matrix of this structure in the left-invariant frame.
* `frameStructure_mul_self`, `isPositive_frameStructure`, `transpose_mul_frameStructure`: its square
  is `-1`, it induces the orientation and is an isometry of `dt² + Aᵀ A`.
-/

open SingularInstanton Matrix
open scoped Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

/-- The matrix of `(a, c) ↦ (-n · c, a n + n × c)`. -/
def turnMatrix (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -n 0, -n 1, -n 2; n 0, 0, -n 2, n 1; n 1, n 2, 0, -n 0; n 2, -n 1, n 0, 0]

/-- The structure of the unit vector `n` in the frame with the matrix `A`. -/
def frameStructure (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  productGram A⁻¹ * turnMatrix n * productGram A

/-- Products of time and space. -/
theorem productGram_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    productGram (A * B) = productGram A * productGram B := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram, mul_apply, Fin.sum_univ_succ (n := 3)]

/-- The unit matrix of time and space. -/
theorem productGram_one : productGram 1 = 1 := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram, one_apply, (Fin.succ_ne_zero _).symm]

/-- Transposes of products of time and space. -/
theorem transpose_productGram (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (productGram A)ᵀ = productGram Aᵀ := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram]

/-- The determinant of a product of time and space. -/
theorem det_productGram (A : Matrix (Fin 3) (Fin 3) ℝ) : (productGram A).det = A.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have e : (productGram A).submatrix Fin.succ Fin.succ = A := by
    ext k l
    simp [productGram]
  simp [productGram]
  exact congrArg det e

/-- The values of a product of time and space. -/
theorem productGram_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 4 → ℝ) :
    (productGram A).mulVec c = vecCons (c 0) (A.mulVec fun k => c k.succ) := by
  ext μ
  refine Fin.cases ?_ (fun k => ?_) μ <;>
    simp [productGram, mulVec, dotProduct, Fin.sum_univ_succ (n := 3)]

/-- The values of the structure of a unit vector. -/
theorem turnMatrix_mulVec (n c : Fin 3 → ℝ) (a : ℝ) :
    (turnMatrix n).mulVec (vecCons a c) = vecCons (-(n ⬝ᵥ c)) (a • n + n ⨯₃ c) := by
  ext μ
  fin_cases μ <;>
    simp [turnMatrix, mulVec, dotProduct, Fin.sum_univ_succ, cross_apply, vecHead, vecTail] <;>
    ring

variable {A : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ}

/-- The values of the structure, read in the frame. -/
theorem frameStructure_mulVec (c : Fin 4 → ℝ) :
    (frameStructure A n).mulVec c = vecCons (-(n ⬝ᵥ A.mulVec fun k => c k.succ))
      (A⁻¹.mulVec (c 0 • n + n ⨯₃ A.mulVec fun k => c k.succ)) := by
  rw [frameStructure, ← mulVec_mulVec, ← mulVec_mulVec, productGram_mulVec A c,
    turnMatrix_mulVec, productGram_mulVec]
  rfl

/-- The square of the structure of a unit vector. -/
theorem turnMatrix_mul_self (hn : n ⬝ᵥ n = 1) : turnMatrix n * turnMatrix n = -1 := by
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [turnMatrix, mul_apply, Fin.sum_univ_succ] <;> linarith

/-- The structure of a unit vector is an isometry. -/
theorem transpose_mul_turnMatrix (hn : n ⬝ᵥ n = 1) : (turnMatrix n)ᵀ * turnMatrix n = 1 := by
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [turnMatrix, mul_apply, Fin.sum_univ_succ] <;> linarith

/-- **The square of the structure** is `-1`. -/
theorem frameStructure_mul_self (hA : A.det ≠ 0) (hn : n ⬝ᵥ n = 1) :
    frameStructure A n * frameStructure A n = -1 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have h1 : productGram A * productGram A⁻¹ = 1 := by
    rw [← productGram_mul, mul_nonsing_inv A hu, productGram_one]
  have h2 : productGram A⁻¹ * productGram A = 1 := by
    rw [← productGram_mul, nonsing_inv_mul A hu, productGram_one]
  calc frameStructure A n * frameStructure A n
      = productGram A⁻¹ * turnMatrix n * (productGram A * productGram A⁻¹) * turnMatrix n *
          productGram A := by simp only [frameStructure, Matrix.mul_assoc]
    _ = productGram A⁻¹ * (turnMatrix n * turnMatrix n) * productGram A := by
        rw [h1, Matrix.mul_one, ← Matrix.mul_assoc (productGram A⁻¹)]
    _ = -1 := by rw [turnMatrix_mul_self hn, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h2]

/-- **The structure is an isometry** of the metric of the frame. -/
theorem transpose_mul_frameStructure (hA : A.det ≠ 0) (hn : n ⬝ᵥ n = 1) :
    (frameStructure A n)ᵀ * productGram (Aᵀ * A) * frameStructure A n = productGram (Aᵀ * A) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have h1 : productGram A * productGram A⁻¹ = 1 := by
    rw [← productGram_mul, mul_nonsing_inv A hu, productGram_one]
  have h2 : productGram A * frameStructure A n = turnMatrix n * productGram A := by
    rw [frameStructure, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h3 : (frameStructure A n)ᵀ * productGram Aᵀ = productGram Aᵀ * (turnMatrix n)ᵀ := by
    rw [← transpose_productGram, ← transpose_mul, h2, transpose_mul]
  rw [productGram_mul, ← Matrix.mul_assoc, h3, Matrix.mul_assoc, h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc (turnMatrix n)ᵀ, transpose_mul_turnMatrix hn, Matrix.one_mul]

/-- The determinant of the rows `(1, 0)`, `(0, n)`, `(a, c)` and the image of the last one. -/
private theorem det_turnMatrix (hn : n ⬝ᵥ n = 1) (w : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![Pi.single 0 1, (turnMatrix n).mulVec (Pi.single 0 1), w,
      (turnMatrix n).mulVec w]).det := by
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  have e : (Matrix.of ![Pi.single 0 1, (turnMatrix n).mulVec (Pi.single 0 1), w,
      (turnMatrix n).mulVec w]).det =
        (n 1 * w 3 - n 2 * w 2) ^ 2 + (n 2 * w 1 - n 0 * w 3) ^ 2 +
          (n 0 * w 2 - n 1 * w 1) ^ 2 := by
    rw [det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, turnMatrix, dotProduct, Fin.succAbove]
    ring
  rw [e]
  positivity

/-- **The structure induces the orientation** if the frame is positive. -/
theorem isPositive_frameStructure (hA : 0 < A.det) (hn : n ⬝ᵥ n = 1) :
    IsPositive (frameStructure A n) := by
  intro w
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.ne'
  have h1 : productGram A * productGram A⁻¹ = 1 := by
    rw [← productGram_mul, mul_nonsing_inv A hu, productGram_one]
  have h2 (v : Fin 4 → ℝ) : (productGram A).mulVec ((frameStructure A n).mulVec v) =
      (turnMatrix n).mulVec ((productGram A).mulVec v) := by
    rw [mulVec_mulVec, mulVec_mulVec, frameStructure, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  have h3 : (productGram A).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
    rw [productGram_mulVec]
    ext μ
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp [mulVec, dotProduct]
  have e : (Matrix.of ![Pi.single 0 1, (frameStructure A n).mulVec (Pi.single 0 1), w,
      (frameStructure A n).mulVec w]) * (productGram A)ᵀ =
        Matrix.of ![Pi.single 0 1, (turnMatrix n).mulVec (Pi.single 0 1),
          (productGram A).mulVec w, (turnMatrix n).mulVec ((productGram A).mulVec w)] := by
    have key (v : Fin 4 → ℝ) : v ᵥ* (productGram A)ᵀ = (productGram A).mulVec v :=
      vecMul_transpose _ _
    ext μ ν
    fin_cases μ
    · exact congrFun ((key _).trans h3) ν
    · exact congrFun ((key _).trans ((h2 _).trans (congrArg _ h3))) ν
    · exact congrFun (key _) ν
    · exact congrFun ((key _).trans (h2 _)) ν
  have h4 := det_turnMatrix hn ((productGram A).mulVec w)
  rw [← e, det_mul, det_transpose, det_productGram] at h4
  exact nonneg_of_mul_nonneg_left h4 hA

/-- **Linear forms on the structure.**  A linear form with the coefficient `τ` of the time and the
coefficients `b` in the frame is carried to another one. -/
theorem linearForm_frameStructure (hA : A.det ≠ 0) (τ : ℝ) (b : Fin 3 → ℝ) (c : Fin 4 → ℝ) :
    τ * (frameStructure A n).mulVec c 0 +
        b ⬝ᵥ A.mulVec (fun k => (frameStructure A n).mulVec c k.succ) =
      (b ⬝ᵥ n) * c 0 + (b ⨯₃ n - τ • n) ⬝ᵥ A.mulVec fun k => c k.succ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  rw [frameStructure_mulVec]
  simp only [cons_val_zero, cons_val_succ]
  rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec, dotProduct_add, dotProduct_smul,
    sub_dotProduct, smul_dotProduct, triple_product_permutation, triple_product_permutation,
    dotProduct_comm (A.mulVec _), smul_eq_mul, smul_eq_mul]
  ring

end FurtherProofs.SingularCube
