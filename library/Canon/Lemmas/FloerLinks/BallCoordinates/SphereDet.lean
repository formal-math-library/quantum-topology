/-
Orientations of maps of the sphere that come from maps of four-space.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Maps of the sphere from maps of the space

A map of `ℝ⁴` that keeps the unit sphere and crosses it positively preserves the orientation of
the sphere exactly where its Jacobian is positive.

## Main results

* `FloerLinks.Ball.preservesAt_sphere_iff_det_pos`: that criterion.
-/

open Set Function Metric Module Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A map `k` of the sphere that is the restriction of a map `g` of the space with invertible
derivative and positive radial derivative preserves orientation where that derivative has
positive determinant, and only there. -/
theorem preservesAt_sphere_iff_det_pos {g : E₄ → E₄} {k : S₃ → S₃} (hk : ∀ p : S₃, g p = (k p : E₄))
    {p : S₃} (hkd : MDifferentiableAt (𝓡 3) (𝓡 3) k p) (hg : DifferentiableAt ℝ g p)
    (hbij : Bijective (fderiv ℝ g p)) (hrad : 0 < ⟪g p, fderiv ℝ g p p⟫) :
    (sphereOrientation 3).PreservesAt (sphereOrientation 3) k p ↔
      0 < LinearMap.det (fderiv ℝ g p : E₄ →ₗ[ℝ] E₄) := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set x : E₄ := (p : E₄)
  have hx : ‖x‖ = 1 := norm_eq_of_mem_sphere p
  have hgs : ∀ y ∈ sphere (0 : E₄) 1, ‖g y‖ = 1 := fun y hy => by
    rw [show g y = _ from hk ⟨y, hy⟩]
    exact norm_eq_of_mem_sphere _
  set G := fderiv ℝ g x
  set R : E₄ →L[ℝ] E₄ := (innerSL ℝ x).smulRight (g x - G x)
  -- the family of corrections
  have hker : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, (G + s • R) w = 0 → w = 0 := fun s hs w hw => by
    have hw' : G w + s • ⟪x, w⟫ • (g x - G x) = 0 := hw
    have ht : ⟪x, w - ⟪x, w⟫ • x⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
      ring
    have h1 := LinkedBall.inner_fderiv_tangent hx hg hgs ht
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, sub_eq_zero] at h1
    have h2 : ⟪g x, G w + s • ⟪x, w⟫ • (g x - G x)⟫ = 0 := by rw [hw', inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, hgs x p.2, h1] at h2
    have h3 : ⟪x, w⟫ * ((1 - s) * ⟪g x, G x⟫ + s) = 0 := by linear_combination h2
    have hpos : 0 < (1 - s) * ⟪g x, G x⟫ + s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]
        simpa using hrad
      · have := mul_nonneg (sub_nonneg.2 hs.2) hrad.le
        linarith
    rw [(mul_eq_zero.1 h3).resolve_right hpos.ne', zero_smul, smul_zero, add_zero] at hw'
    exact hbij.1 (hw'.trans (map_zero _).symm)
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.det (G + s • R : E₄ →L[ℝ] E₄).toLinearMap ≠ 0 :=
    fun s hs => (LinearEquiv.ofInjectiveEndo (G + s • R : E₄ →L[ℝ] E₄).toLinearMap
      ((injective_iff_map_eq_zero _).2 (hker s hs))).isUnit_det'.ne_zero
  have hc : ContinuousOn (fun s : ℝ => LinearMap.det (G + s • R : E₄ →L[ℝ] E₄).toLinearMap)
      (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id'.smul continuous_const))).continuousOn
  have hsign : 0 < LinearMap.det (G : E₄ →ₗ[ℝ] E₄) ↔
      0 < LinearMap.det (G + (1 : ℝ) • R : E₄ →L[ℝ] E₄).toLinearMap := by
    have h0 : (G : E₄ →ₗ[ℝ] E₄) = (G + (0 : ℝ) • R : E₄ →L[ℝ] E₄).toLinearMap := by
      simp
    rw [h0]
    constructor <;> intro h <;> by_contra hle <;> obtain hle := not_lt.1 hle
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hc ⟨hle, h.le⟩
      exact hdet s hs hs0
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hc ⟨hle, h.le⟩
      exact hdet s hs hs0
  rw [hsign, one_smul]
  -- the differential of the map of the sphere
  have hL : ∀ v, mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) (k p) (mfderiv (𝓡 3) (𝓡 3) k p v) =
      (G + R) (mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) p v) := fun v => by
    have h1 := mfderiv_comp p (mdifferentiableAt_coe_sphere (k p)) hkd
    have h2 := mfderiv_comp_coe_sphere (n := 3) g p hg
    rw [show (Subtype.val ∘ k : S₃ → E₄) = fun y : S₃ => g y from funext fun y => (hk y).symm,
      h2] at h1
    have horth : ⟪x, mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) p v⟫ = 0 := by
      have h : mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) p v ∈ (ℝ ∙ x)ᗮ :=
        range_mvfderiv_subtypeVal (n := 3) p ▸ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
    have h3 : (G + R) (mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) p v) =
        G (mvfderiv (𝓡 3) (Subtype.val : S₃ → E₄) p v) := by
      simp [R, horth]
    rw [h3]
    exact (DFunLike.congr_fun h1 v).symm
  have hxy : (G + R) x = k p := by
    rw [← hk p]
    simp only [R, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hx, one_pow, one_smul]
    abel
  constructor
  · rintro ⟨A, hA, hAo⟩
    exact (map_sphereOrientation_eq_iff 3 p (k p) A (G + R).toLinearMap hxy
      (fun v => by rw [hA]; exact hL v)).1 ((Orientation.reindex_finCongr_self _ _).symm.trans hAo)
  · intro h
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) k p) := fun v w e => by
      have h1 := hL v
      rw [e, hL w] at h1
      have h2 : Injective (G + R) := by
        have h := hker 1 (right_mem_Icc.2 zero_le_one)
        rw [one_smul] at h
        exact (injective_iff_map_eq_zero _).2 h
      exact injective_mvfderiv_subtypeVal_sphere p (h2 h1.symm)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) k p
    let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearEquiv.ofInjectiveEndo (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
    let A : TangentSpace (𝓡 3) p ≃ₗ[ℝ] TangentSpace (𝓡 3) (k p) := A₀
    exact ⟨A, fun v => rfl, (Orientation.reindex_finCongr_self _ _).trans
      ((map_sphereOrientation_eq_iff 3 p (k p) A (G + R).toLinearMap hxy fun v => hL v).2 h)⟩

end FloerLinks.Ball

end
