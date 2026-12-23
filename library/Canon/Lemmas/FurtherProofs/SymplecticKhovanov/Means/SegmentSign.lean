/-
Determinants of matrices that are joined by a segment.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Sign

/-!
# Determinants along a segment

Two linear maps to `ℝⁿ` that are joined by a segment of coordinates are matrices after any other
coordinates, and the determinants of these have one sign.

## Main results

* `SeidelSmith.exists_matrix_of_bijective`: linear maps after coordinates.
* `SeidelSmith.sign_det_eq_of_segment`, `SeidelSmith.exists_matrix_sign_det_eq`: the signs of the
  determinants.
* `SeidelSmith.exists_matrix_append`: a matrix for two systems of coordinates each.
-/

open Set

namespace SeidelSmith

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k l m n : ℕ}

/-- A linear map to `ℝᵐ` is a matrix after coordinates. -/
theorem exists_matrix_of_bijective {f : V →ₗ[ℝ] Fin n → ℝ} (hf : Function.Bijective f)
    (g : V →ₗ[ℝ] Fin m → ℝ) : ∃ A : Matrix (Fin m) (Fin n) ℝ, ∀ v, g v = A.mulVec (f v) := by
  refine ⟨LinearMap.toMatrix' (g.comp (LinearEquiv.ofBijective f hf).symm.toLinearMap),
    fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg g ((LinearEquiv.ofBijective f hf).symm_apply_apply v).symm

/-- **Matrices joined by a segment** of invertible ones have determinants of one sign. -/
theorem sign_det_eq_of_segment {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, A.mulVec x + s • (B.mulVec x - A.mulVec x) = 0 → x = 0) :
    SignType.sign A.det = SignType.sign B.det := by
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, (A + s • (B - A)).det ≠ 0 := fun s hs h1 => by
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    exact hx (h s hs x (by rw [← hx0, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec]))
  have hc : ContinuousOn (fun s : ℝ => SignType.sign (A + s • (B - A)).det) (Icc 0 1) :=
    fun s hs => (continuousAt_sign_of_ne_zero (hdet s hs)).comp_continuousWithinAt
      (f := fun s : ℝ => (A + s • (B - A)).det)
      ((Continuous.matrix_det (by fun_prop)).continuousWithinAt)
  simpa using isPreconnected_Icc.constant hc (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)

/-- Linear maps joined by a segment of coordinates are matrices after any coordinates, and the
determinants have one sign. -/
theorem exists_matrix_sign_det_eq {f L : V →ₗ[ℝ] Fin n → ℝ} (hf : Function.Bijective f)
    {C : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, L v + s • (C.mulVec (f v) - L v) = 0 → v = 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ v, L v = B.mulVec (f v)) ∧
      SignType.sign B.det = SignType.sign C.det := by
  obtain ⟨B, hB⟩ := exists_matrix_of_bijective hf L
  refine ⟨B, hB, sign_det_eq_of_segment fun s hs x hx => ?_⟩
  obtain ⟨v, rfl⟩ := hf.2 x
  rw [h s hs v (by rwa [hB]), map_zero]

/-- Two matrices act on the parts of a vector as one matrix, whose determinant is the product. -/
theorem exists_matrix_append (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin l) (Fin l) ℝ) :
    ∃ C : Matrix (Fin (k + l)) (Fin (k + l)) ℝ, C.det = A.det * B.det ∧ ∀ x y,
      C.mulVec (Fin.append x y) = Fin.append (A.mulVec x) (B.mulVec y) := by
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B), ?_,
    fun x y => ?_⟩
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  · have hxy : Fin.append x y ∘ finSumFinEquiv = Sum.elim x y := by
      funext i
      cases i <;> simp
    funext i
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hxy,
      Matrix.fromBlocks_mulVec]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end SeidelSmith
