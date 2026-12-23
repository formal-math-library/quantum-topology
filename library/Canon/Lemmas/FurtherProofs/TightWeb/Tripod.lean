/-
The standard tripod in space and its symmetries.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Canon.Lemmas.FurtherProofs.TightWeb.Web

/-!
# Symmetries of the tripod

The three rays of the standard tripod are permuted by isometries of space which reverse its
orientation.

## Main definitions

* `FurtherProofs.TightWeb.tip`: the points of the tripod on the unit sphere.

## Main results

* `FurtherProofs.TightWeb.exists_isometry_tip`
-/

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace FurtherProofs.TightWeb

/-- The point of the standard tripod on the unit sphere on one of the rays. -/
def tip (k : Fin 3) : Space :=
  !₂[Real.cos (2 * Real.pi * k / 3), Real.sin (2 * Real.pi * k / 3), 0]

theorem mem_tripod_iff_exists {x : Space} :
    x ∈ tripod ↔ ∃ (k : Fin 3) (t : ℝ), 0 ≤ t ∧ x = t • tip k := by
  constructor
  · rintro ⟨h2, k, t, ht, h0, h1⟩
    refine ⟨k, t, ht, ?_⟩
    ext i
    fin_cases i <;> simp [tip, h0, h1, h2]
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨by simp [tip], k, t, ht, by simp [tip], by simp [tip]⟩

theorem inner_tip (j k : Fin 3) : ⟪tip j, tip k⟫ = if j = k then 1 else -1 / 2 := by
  have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have h2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    norm_num
  have key : ⟪tip j, tip k⟫ = Real.cos (2 * Real.pi * j / 3 - 2 * Real.pi * k / 3) := by
    rw [Real.cos_sub]
    simp [tip, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [key]
  fin_cases j <;> fin_cases k
  · simp
  · simpa using h1
  · simpa using h2
  · simpa using h1
  · simp
  · rw [if_neg (by decide), ← h1, ← Real.cos_neg]
    congr 1
    simp
    ring
  · simpa using h2
  · rw [if_neg (by decide), ← h1]
    congr 1
    simp
    ring
  · simp

theorem norm_tip (k : Fin 3) : ‖tip k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_tip, if_pos rfl,
    one_pow]

theorem tip_injective : Function.Injective tip := fun j k h ↦ by
  by_contra hjk
  have := inner_tip j k
  rw [if_neg hjk, h, inner_tip, if_pos rfl] at this
  norm_num at this

/-- **Symmetries of the tripod.**  Every permutation of its rays is induced by an isometry of space
of determinant minus one. -/
theorem exists_isometry_tip (σ : Equiv.Perm (Fin 3)) :
    ∃ A : Space ≃ₗᵢ[ℝ] Space, (∀ k, A (tip k) = tip (σ k)) ∧
      LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
  have hdet : ∀ {v : Space}, v ≠ 0 →
      LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := fun hv ↦ by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  have h : ∃ A : Space ≃ₗᵢ[ℝ] Space, ∀ k, A (tip k) = tip (σ k) := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨.refl ℝ _, fun k ↦ rfl⟩
    | swap_mul σ i j hij ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨A.trans (ℝ ∙ (tip i - tip j))ᗮ.reflection, fun k ↦ ?_⟩
      have hsub : (ℝ ∙ (tip i - tip j))ᗮ.reflection (tip i) = tip j :=
        Submodule.reflection_sub (by rw [norm_tip, norm_tip])
      rw [LinearIsometryEquiv.trans_apply, hA, Equiv.Perm.mul_apply]
      rcases eq_or_ne (σ k) i with hi | hi
      · rw [hi, Equiv.swap_apply_left, hsub]
      rcases eq_or_ne (σ k) j with hj | hj
      · have := congrArg (ℝ ∙ (tip i - tip j))ᗮ.reflection hsub
        rw [Submodule.reflection_reflection] at this
        rw [hj, Equiv.swap_apply_right]
        exact this.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
        refine Submodule.reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_)
        rw [inner_sub_right, inner_tip, inner_tip, if_neg hi, if_neg hj, sub_self]
  obtain ⟨A, hA⟩ := h
  have hA1 : ‖LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space)‖ = 1 := by
    rw [← LinearMap.normDet_eq_norm_det]
    exact A.toLinearIsometry.normDet_eq_one
  rcases eq_or_eq_neg_of_abs_eq hA1 with h1 | h1
  · have he : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by simp
    refine ⟨(ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection.trans A, fun k ↦ ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_mem_subspace_eq_self, hA]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.2
        (by simp [tip, EuclideanSpace.inner_single_right])
    · rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans, LinearMap.det_comp, h1,
        hdet he, one_mul]
  · exact ⟨A, hA, h1⟩

/-- An isometry that permutes the rays of the tripod keeps it. -/
theorem image_tripod_eq {A : Space ≃ₗᵢ[ℝ] Space} {σ : Equiv.Perm (Fin 3)}
    (hA : ∀ k, A (tip k) = tip (σ k)) : A '' tripod = tripod := by
  ext x
  simp only [mem_image, mem_tripod_iff_exists]
  constructor
  · rintro ⟨_, ⟨k, t, ht, rfl⟩, rfl⟩
    exact ⟨σ k, t, ht, by rw [map_smul, hA]⟩
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨_, ⟨σ.symm k, t, ht, rfl⟩, by rw [map_smul, hA, Equiv.apply_symm_apply]⟩

end FurtherProofs.TightWeb
