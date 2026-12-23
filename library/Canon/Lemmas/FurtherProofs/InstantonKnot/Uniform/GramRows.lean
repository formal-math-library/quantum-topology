/-
Orthonormal frames for scalar products on the space of dimension three.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.PointBound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orthonormal frames for scalar products

The Gram-Schmidt process turns the standard basis of `ℝ³` to an orthonormal one for the scalar
product with a positive definite matrix.  It is given by roots of polynomials in the entries, so its
derivatives are bounded by powers of the matrix and the inverse of its determinant.

## Main definition

* `FurtherProofs.InstantonKnot.gramRows P`: the rows of an orthonormal basis.

## Main results

* `FurtherProofs.InstantonKnot.gramRows_mul`: they are orthonormal.
* `FurtherProofs.InstantonKnot.HasPointBounds.gramRows`: bounds.
-/

open scoped ContDiff NNReal Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {P : Matrix (Fin 3) (Fin 3) ℝ}

/-- Orthogonal vectors for the scalar product with the matrix `P`. -/
private def orthogonalRows (P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -P 0 1, P 0 0, 0; P 0 1 * P 1 2 - P 0 2 * P 1 1, P 0 1 * P 0 2 - P 0 0 * P 1 2,
    P 0 0 * P 1 1 - P 0 1 * P 0 1]

/-- The squares of their lengths. -/
private def rowSquares (P : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![P 0 0, P 0 0 * (P 0 0 * P 1 1 - P 0 1 * P 0 1), (P 0 0 * P 1 1 - P 0 1 * P 0 1) *
    (P 2 2 * (P 0 0 * P 1 1 - P 0 1 * P 0 1) - (P 0 0 * (P 1 2 * P 1 2) -
      2 * (P 0 1 * (P 0 2 * P 1 2)) + P 1 1 * (P 0 2 * P 0 2)))]

private theorem orthogonalRows_mul (h : Pᵀ = P) :
    orthogonalRows P * P * (orthogonalRows P)ᵀ = Matrix.diagonal (rowSquares P) := by
  have h1 (i j) : P j i = P i j := congrFun (congrFun h i) j
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [orthogonalRows, rowSquares, h1 0 1, h1 0 2, h1 1 2] <;> ring

private theorem rowSquares_eq (h : Pᵀ = P) (i : Fin 3) :
    rowSquares P i = orthogonalRows P i ⬝ᵥ P *ᵥ orthogonalRows P i := by
  have h1 := congrFun (congrFun (orthogonalRows_mul h) i) i
  rw [Matrix.diagonal_apply_eq] at h1
  rw [← h1, Matrix.mul_assoc]
  rfl

/-- The squares are positive. -/
private theorem rowSquares_pos (h : P.PosDef) (i : Fin 3) : 0 < rowSquares P i := by
  have hs : Pᵀ = P := h.1
  have h1 (i) (hi : orthogonalRows P i ≠ 0) : 0 < rowSquares P i := by
    rw [rowSquares_eq hs]
    exact h.dotProduct_mulVec_pos hi
  have h2 : 0 < P 0 0 := h1 0 fun h => one_ne_zero (congrFun h 0)
  have h3 : 0 < P 0 0 * P 1 1 - P 0 1 * P 0 1 :=
    pos_of_mul_pos_right (h1 1 fun h => h2.ne' (congrFun h 1)) h2.le
  fin_cases i
  · exact h2
  · exact mul_pos h2 h3
  · exact h1 2 fun h => h3.ne' (congrFun h 2)

/-- The rows of an orthonormal basis for the scalar product with the matrix `P`. -/
def gramRows (P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i => (√(rowSquares P i))⁻¹) * orthogonalRows P

theorem gramRows_mul (h : P.PosDef) : gramRows P * P * (gramRows P)ᵀ = 1 := by
  have hs : Pᵀ = P := h.1
  rw [gramRows, Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc (Matrix.diagonal _),
    mul_assoc (Matrix.diagonal _), ← mul_assoc _ _ (Matrix.diagonal _), orthogonalRows_mul hs,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg _ (funext fun i => ?_)
  have h1 := rowSquares_pos h i
  have h2 := Real.sq_sqrt h1.le
  have h3 := (Real.sqrt_pos.2 h1).ne'
  field_simp
  exact h2.symm

theorem det_gramRows_pos (h : P.PosDef) : 0 < (gramRows P).det := by
  have h2 := rowSquares_pos h 1
  rw [gramRows, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_pos (Finset.prod_pos fun i _ => inv_pos.2 (Real.sqrt_pos.2 (rowSquares_pos h i))) ?_
  simpa [Matrix.det_fin_three, orthogonalRows, rowSquares] using h2

/-- Bounds from below for the squares. -/
private theorem one_le_mul_rowSquares (h : P.PosDef) {C K : ℝ≥0} (hC : ∀ i, P i i ≤ C)
    (hK : 1 ≤ K * P.det) (i : Fin 3) :
    1 ≤ (K * C ^ 2 + K * C ^ 2 * (K * C) + K * C * K) * rowSquares P i := by
  have hs : Pᵀ = P := h.1
  have h1 (i j) : P j i = P i j := congrFun (congrFun hs i) j
  have h2 : 0 < P 0 0 := rowSquares_pos h 0
  set D := P 0 0 * P 1 1 - P 0 1 * P 0 1 with hD
  have h3 : 0 < D := pos_of_mul_pos_right (rowSquares_pos h 1) h2.le
  have h4 : P.det ≤ P 2 2 * D := by
    have h5 : P 0 0 * (P 2 2 * D - P.det) = (P 0 0 * P 1 2 - P 0 1 * P 0 2) ^ 2 +
        P 0 2 ^ 2 * D := by
      rw [Matrix.det_fin_three, h1 0 1, h1 0 2, h1 1 2]
      ring
    have h6 : 0 ≤ P 0 0 * (P 2 2 * D - P.det) := by
      rw [h5]
      positivity
    linarith [nonneg_of_mul_nonneg_right h6 h2]
  have h5 : 1 ≤ K * C * D := hK.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hC 2) h3.le)) K.2)
  have h6 : 1 ≤ K * C ^ 2 * P 0 0 := h5.trans (by
    have h7 : D ≤ C * P 0 0 := by nlinarith [hC 1, sq_nonneg (P 0 1)]
    calc (K * C * D : ℝ) ≤ K * C * (C * P 0 0) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring)
  have h7 (x y z r : ℝ) (hx : 0 ≤ x * r) (hy : 0 ≤ y * r) (hz : 0 ≤ z * r)
      (h : 1 ≤ x * r ∨ 1 ≤ y * r ∨ 1 ≤ z * r) : 1 ≤ (x + y + z) * r := by
    rw [add_mul, add_mul]
    rcases h with h | h | h <;> linarith
  have h8 := (rowSquares_pos h i).le
  refine h7 _ _ _ _ (by positivity) (by positivity) (by positivity) ?_
  fin_cases i
  · exact .inl h6
  · refine .inr (.inl ((one_le_mul_of_one_le_of_one_le h6 h5).trans_eq ?_))
    change _ = _ * (P 0 0 * D)
    ring
  · refine .inr (.inr ((one_le_mul_of_one_le_of_one_le h5 hK).trans_eq ?_))
    change _ = _ * (D * (P 2 2 * D - _))
    rw [Matrix.det_fin_three, h1 0 1, h1 0 2, h1 1 2, hD]
    ring

variable {Λ Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)}
  {m : ℕ} {P : Λ → Z → Matrix (Fin 3) (Fin 3) ℝ} {z : Λ → Z}

/-- **Bounds** of the derivatives of orthonormal bases. -/
theorem HasPointBounds.gramRows (hP : ∀ a b, HasPointBounds D m (fun i y => P i y a b) z)
    (h : ∀ i, (P i (z i)).PosDef) {K : Λ → ℝ≥0} (hK : K ∈ D) (hdet : ∀ i, 1 ≤ K i * (P i (z i)).det)
    (a b : Fin 3) : HasPointBounds D m (fun i y => gramRows (P i y) a b) z := by
  have h1 (c) := (hP c c).exists_nnnorm_le
  choose C hC hC1 using h1
  have hC2 (i c) : P i (z i) c c ≤ (∑ c, C c) i :=
    (Real.le_norm_self _).trans ((hC1 c i).trans (by
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun c => C c i) (fun _ _ => zero_le) (Finset.mem_univ c)))
  have hC3 := D.sum_mem fun c (_ : c ∈ Finset.univ) => hC c
  have h2 := ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 0 1))
  have h3 : HasPointBounds D m (fun i y => rowSquares (P i y) a) z := by
    fin_cases a
    · exact hP 0 0
    · exact (hP 0 0).mul h2
    · exact h2.mul (((hP 2 2).mul h2).sub ((((hP 0 0).mul ((hP 1 2).mul (hP 1 2))).sub
        ((const' 2).mul ((hP 0 1).mul ((hP 0 2).mul (hP 1 2))))).add
          ((hP 1 1).mul ((hP 0 2).mul (hP 0 2)))))
  have h4 : HasPointBounds D m (fun i y => orthogonalRows (P i y) a b) z := by
    fin_cases a <;> fin_cases b
    exacts [const' 1, const' 0, const' 0, (hP 0 1).neg, hP 0 0, const' 0,
      ((hP 0 1).mul (hP 1 2)).sub ((hP 0 2).mul (hP 1 1)),
      ((hP 0 1).mul (hP 0 2)).sub ((hP 0 0).mul (hP 1 2)), h2]
  have h5 := D.mul_mem hK (D.pow_mem hC3 2)
  have h6 := D.mul_mem hK hC3
  refine ((h3.inv_sqrt (D.add_mem (D.add_mem h5 (D.mul_mem h5 h6)) (D.mul_mem h6 hK))
    fun i => ?_).mul h4).congr fun i => .of_forall fun y => Matrix.diagonal_mul _ _ _ _
  exact_mod_cast one_le_mul_rowSquares (h i) (hC2 i) (hdet i) a

/-- Orthonormal bases are smooth. -/
theorem contDiffAt_gramRows {P : Z → Matrix (Fin 3) (Fin 3) ℝ} {z : Z}
    (hP : ∀ a b, ContDiffAt ℝ ∞ (fun y => P y a b) z) (h : (P z).PosDef) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => gramRows (P y) a b) z :=
  (HasPointBounds.gramRows (Λ := Unit) (m := 0) (P := fun _ => P) (z := fun _ => z)
    (fun a b => hasPointBounds_top fun _ => hP a b) (fun _ => h)
      (K := fun _ => ⟨(P z).det⁻¹, inv_nonneg.2 h.det_pos.le⟩) trivial
        (fun _ => (inv_mul_cancel₀ h.det_pos.ne').ge) a b).contDiffAt ()

end FurtherProofs.InstantonKnot
