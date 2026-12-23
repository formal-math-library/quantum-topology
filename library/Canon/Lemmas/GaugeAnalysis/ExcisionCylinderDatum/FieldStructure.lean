/-
The orthogonal complex structure on time and space given by a unit vector of space.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel

/-!
# The structure of a unit vector

For an inner product `G` on space and a vector `ξ` let `J` send time to `ξ` and the vector `v` of
space to `-G(ξ, v)` in time and the cross product `ξ × v` in space, taken for `G` and the standard
orientation.  A matrix `C` of positive determinant with `G = Cᵀ C` conjugates it into the standard
structure of `C ξ`.  For a unit `ξ` it squares to `-1`, is orthogonal for `dt² + G` and induces the
orientation, and linear maps that keep orientation carry it along.

## Main definitions

* `GaugeAnalysis.ExcisionCylinderDatum.structureOf`: the structure.

## Main results

* `GaugeAnalysis.ExcisionCylinderDatum.structureOf_sq`, `structureOf_orthogonal`,
  `structureOf_positive`, `blockOne_mul_structureOf`.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionCylinderDatum

open scoped Matrix MatrixOrder
open InstantonWeb.CylinderModel (blockOne blockOne_mul blockOne_transpose det_blockOne)

/-- The matrix of `v ↦ η × v`. -/
def crossMatrix (η : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -η 2, η 1; η 2, 0, -η 0; -η 1, η 0, 0]

/-- The structure of the vector `η` of Euclidean space on time and space. -/
def standardStructure (η : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -η 0, -η 1, -η 2; η 0, 0, -η 2, η 1; η 1, η 2, 0, -η 0; η 2, -η 1, η 0, 0]

/-- Its blocks. -/
theorem standardStructure_eq (η : Fin 3 → ℝ) : standardStructure η =
    Matrix.of (Fin.cons (Fin.cons 0 fun l => -η l) fun k => Fin.cons (η k) (crossMatrix η k)) := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- The structure of the vector `ξ` for the inner product `G`. -/
def structureOf (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 0 fun l => -(G *ᵥ ξ) l)
    fun k => Fin.cons (ξ k) (((Real.sqrt G.det)⁻¹ • (crossMatrix (G *ᵥ ξ) * G)) k))

/-- Its column of time is the vector. -/
theorem structureOf_time (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) :
    structureOf G ξ 0 0 = 0 ∧ ∀ k : Fin 3, structureOf G ξ k.succ 0 = ξ k := by
  simp [structureOf]

/-- Cross products under a linear map: the cofactors. -/
theorem mul_crossMatrix_mul (C : Matrix (Fin 3) (Fin 3) ℝ) (η : Fin 3 → ℝ) :
    C * crossMatrix (Cᵀ *ᵥ η) * Cᵀ = C.det • crossMatrix η := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.det_fin_three] <;> ring

variable {C : Matrix (Fin 3) (Fin 3) ℝ}

/-- Conjugated by the root of the inner product the structure is standard. -/
theorem root_mul_structureOf (hC : 0 < C.det) (ξ : Fin 3 → ℝ) :
    blockOne C * structureOf (Cᵀ * C) ξ = standardStructure (C *ᵥ ξ) * blockOne C := by
  have hd : Real.sqrt (Cᵀ * C).det = C.det := by
    rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self hC.le]
  have hv : (Cᵀ * C) *ᵥ ξ = Cᵀ *ᵥ (C *ᵥ ξ) := (Matrix.mulVec_mulVec ξ Cᵀ C).symm
  have hb : C * ((Real.sqrt (Cᵀ * C).det)⁻¹ • (crossMatrix ((Cᵀ * C) *ᵥ ξ) * (Cᵀ * C))) =
      crossMatrix (C *ᵥ ξ) * C := by
    rw [hd, hv, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_crossMatrix_mul,
      Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have hr : ∀ l, (Matrix.vecMul (C *ᵥ ξ) C) l = ((Cᵀ * C) *ᵥ ξ) l := fun l => by
    rw [hv, Matrix.mulVec_transpose]
  rw [standardStructure_eq]
  ext a b
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => simp [blockOne, structureOf, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ l =>
      simp only [blockOne, structureOf, Matrix.mul_apply,
        Fin.sum_univ_succ (n := 3), Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
        zero_mul, one_mul, add_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib,
        zero_add]
      rw [← hr]
      rfl
  | succ k =>
    cases b using Fin.cases with
    | zero =>
      simp [blockOne, structureOf, Matrix.mul_apply, Fin.sum_univ_succ (n := 3),
        Matrix.mulVec, dotProduct]
    | succ l =>
      have h := congrFun (congrFun hb k) l
      simp only [Matrix.mul_apply] at h
      simp [blockOne, structureOf, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h

/-- A positive definite inner product has a root of positive determinant. -/
theorem exists_root {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ, 0 < C.det ∧ G = Cᵀ * C := by
  refine ⟨CFC.sqrt G, ?_, ?_⟩
  · rw [hG.posSemidef.det_sqrt]
    simpa using hG.det_pos
  · have hs : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
      have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)).1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hs, CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]

/-- The length in the new coordinates is that of the inner product. -/
theorem root_length (ξ : Fin 3 → ℝ) : (C *ᵥ ξ) ⬝ᵥ (C *ᵥ ξ) = ξ ⬝ᵥ (Cᵀ * C) *ᵥ ξ := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec ξ, Matrix.vecMul_transpose]

/-- The standard structure of a unit vector squares to `-1`. -/
theorem standardStructure_sq {η : Fin 3 → ℝ} (h : η ⬝ᵥ η = 1) :
    standardStructure η * standardStructure η = -1 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [standardStructure, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

/-- It is antisymmetric. -/
theorem standardStructure_transpose (η : Fin 3 → ℝ) :
    (standardStructure η)ᵀ = -standardStructure η := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [standardStructure]

/-- It induces the orientation. -/
theorem standardStructure_positive (η : Fin 3 → ℝ) (v u : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, standardStructure η *ᵥ v, u, standardStructure η *ᵥ u]).det := by
  set w : Fin 3 → ℝ := ![u 1 * v 0 - u 0 * v 1 + u 3 * v 2 - u 2 * v 3,
    u 2 * v 0 - u 0 * v 2 + u 1 * v 3 - u 3 * v 1,
    u 3 * v 0 - u 0 * v 3 + u 2 * v 1 - u 1 * v 2]
  have key : (Matrix.of ![v, standardStructure η *ᵥ v, u, standardStructure η *ᵥ u]).det =
      (η 1 * w 2 - η 2 * w 1) ^ 2 + (η 2 * w 0 - η 0 * w 2) ^ 2 +
        (η 0 * w 1 - η 1 * w 0) ^ 2 := by
    simp [w, Matrix.det_succ_row_zero, Fin.sum_univ_succ, standardStructure,
      dotProduct, Fin.succAbove]
    ring
  rw [key]
  positivity

/-- A root next to a unit of time is invertible. -/
theorem isUnit_det_root (hC : 0 < C.det) : IsUnit (blockOne C).det :=
  (det_blockOne C).symm ▸ isUnit_iff_ne_zero.2 hC.ne'

/-- For a unit vector the structure squares to `-1`. -/
theorem structureOf_sq {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) {ξ : Fin 3 → ℝ}
    (hξ : ξ ⬝ᵥ G *ᵥ ξ = 1) : structureOf G ξ * structureOf G ξ = -1 := by
  obtain ⟨C, hC, rfl⟩ := exists_root hG
  refine ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_root hC)).mul_left_cancel ?_
  rw [← Matrix.mul_assoc, root_mul_structureOf hC, Matrix.mul_assoc, root_mul_structureOf hC,
    ← Matrix.mul_assoc, standardStructure_sq ((root_length ξ).trans hξ), Matrix.neg_mul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]

/-- It is orthogonal for the product with the square of time. -/
theorem structureOf_orthogonal {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) {ξ : Fin 3 → ℝ}
    (hξ : ξ ⬝ᵥ G *ᵥ ξ = 1) :
    (structureOf G ξ)ᵀ * blockOne G * structureOf G ξ = blockOne G := by
  obtain ⟨C, hC, rfl⟩ := exists_root hG
  set J := structureOf (Cᵀ * C) ξ
  set P := blockOne C
  set Q := standardStructure (C *ᵥ ξ)
  have hP : blockOne (Cᵀ * C) = Pᵀ * P := by rw [blockOne_transpose, blockOne_mul]
  have hQ : Qᵀ * Q = 1 := by
    rw [standardStructure_transpose, Matrix.neg_mul,
      standardStructure_sq ((root_length ξ).trans hξ), neg_neg]
  calc Jᵀ * blockOne (Cᵀ * C) * J = (P * J)ᵀ * (P * J) := by
        rw [hP, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Pᵀ * (Qᵀ * Q) * P := by
        rw [root_mul_structureOf hC, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; rfl
    _ = blockOne (Cᵀ * C) := by rw [hQ, Matrix.mul_one, hP]

/-- A matrix applied to the rows multiplies by its transpose. -/
theorem of_mulVec_rows (P : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → Fin 4 → ℝ) :
    Matrix.of (fun a => P *ᵥ x a) = Matrix.of x * Pᵀ := by
  ext a b
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- It induces the orientation of time followed by space. -/
theorem structureOf_positive {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (ξ : Fin 3 → ℝ)
    (v u : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, structureOf G ξ *ᵥ v, u, structureOf G ξ *ᵥ u]).det := by
  obtain ⟨C, hC, rfl⟩ := exists_root hG
  have hp : 0 < (blockOne C).det := (det_blockOne C).symm ▸ hC
  have h := standardStructure_positive (C *ᵥ ξ) (blockOne C *ᵥ v) (blockOne C *ᵥ u)
  simp only [Matrix.mulVec_mulVec, ← root_mul_structureOf hC] at h
  have e : Matrix.of ![blockOne C *ᵥ v, (blockOne C * structureOf (Cᵀ * C) ξ) *ᵥ v,
      blockOne C *ᵥ u, (blockOne C * structureOf (Cᵀ * C) ξ) *ᵥ u] =
      Matrix.of ![v, structureOf (Cᵀ * C) ξ *ᵥ v, u, structureOf (Cᵀ * C) ξ *ᵥ u] *
        (blockOne C)ᵀ := by
    rw [← of_mulVec_rows]
    congr 1
    funext a
    fin_cases a <;> simp [Matrix.mulVec_mulVec]
  rw [e, Matrix.det_mul, Matrix.det_transpose] at h
  exact nonneg_of_mul_nonneg_left h hp

/-- A change of coordinates that keeps orientation carries the structure along. -/
theorem blockOne_mul_structureOf {G G' D : Matrix (Fin 3) (Fin 3) ℝ} (hG : G'.PosDef)
    (hD : 0 < D.det) (h : Dᵀ * G' * D = G) (ξ : Fin 3 → ℝ) :
    blockOne D * structureOf G ξ = structureOf G' (D *ᵥ ξ) * blockOne D := by
  obtain ⟨C, hC, rfl⟩ := exists_root hG
  have hCD : 0 < (C * D).det := by
    rw [Matrix.det_mul]
    exact mul_pos hC hD
  have e : G = (C * D)ᵀ * (C * D) := by
    rw [← h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_root hC)).mul_left_cancel ?_
  rw [e, ← Matrix.mul_assoc, blockOne_mul, root_mul_structureOf hCD, ← Matrix.mul_assoc,
    root_mul_structureOf hC, Matrix.mul_assoc, blockOne_mul, Matrix.mulVec_mulVec]

end GaugeAnalysis.ExcisionCylinderDatum

end
