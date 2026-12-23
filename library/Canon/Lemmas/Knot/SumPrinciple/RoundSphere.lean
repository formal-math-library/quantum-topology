/-
Round spheres of Euclidean three-space are smooth spheres.
-/
import Canon.Lemmas.Knot.SphereSurgery.Inside
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SumPrinciple.HalfSphere

/-!
# Round spheres are smooth spheres

The round spheres of `ℝ³` are smooth spheres in the sense of `Knot.IsSmoothSphere`.

* `Knot.isSmoothSphere_unitSphere`: the unit sphere is a smooth sphere.  It is a regular level of
  the square of the norm, the radial field is a field of unit normals, and every map of it to the
  circle is null: the two closed half spheres are mapped bijectively onto the closed unit disc
  by the projection to the plane `x = 0`, and they meet in a circle, which is connected
  (`Bruschlinsky.injective_pullback_inclusion_union`).
* `Knot.isSmoothSphere_sphere`: every round sphere of positive radius is a smooth sphere, being
  the image of the unit sphere under a diffeomorphism (`Knot.IsSmoothSphere.image_diffeomorph`).
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

/-- **The unit sphere of `ℝ³` is a smooth sphere.** -/
theorem isSmoothSphere_unitSphere :
    IsSmoothSphere (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h1 : (1 : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    exact_mod_cast Module.lt_rank_of_lt_finrank h1
  have hsub := subsingleton_H1_unitSphere
  refine ⟨⟨isCompact_sphere 0 1, isConnected_sphere hrank 0 zero_le_one, ?_, ?_, ?_⟩,
    inferInstance, Module.finrank_zero_of_subsingleton⟩
  · -- a regular level of the square of the norm
    rintro p ⟨hp, -⟩
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    have hf : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1 :=
      (contDiff_norm_sq ℝ).sub contDiff_const
    refine isSurfaceAt_of_levelSet (U := univ) isOpen_univ (mem_univ p)
      (f := fun x => ‖x‖ ^ 2 - 1) hf.contMDiff.contMDiffOn ?_ ?_
    · rw [mfderiv_eq_fderiv]
      intro h0
      have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1)
          (2 • innerSL ℝ p) p := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1
      have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1) p p = 0 :=
        DFunLike.congr_fun h0 p
      rw [h1.fderiv] at h2
      have h3 : (2 : ℝ) * ‖p‖ ^ 2 = 0 := by
        simpa [real_inner_self_eq_norm_sq] using h2
      rw [hp1] at h3
      norm_num at h3
    · ext x
      simp only [mem_inter_iff, mem_sphere_iff_norm, sub_zero, mem_univ, and_true, mem_ofPred_eq]
      constructor
      · intro hx
        rw [hx]
        norm_num
      · intro hx
        have h1 : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
  · intro p hp
    exact absurd hp (notMem_empty p)
  · -- the radial field
    refine ⟨id, continuousOn_id, fun p hp => mem_sphere_zero_iff_norm.1 hp, fun γ w hγ hw => ?_⟩
    have h1 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ 0) w) (Ici 0) 0 :=
      hw.norm_sq
    have h2 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).congr (fun s hs => ?_) ?_
      · rw [mem_sphere_zero_iff_norm.1 (hγ s hs), one_pow]
      · rw [mem_sphere_zero_iff_norm.1 (hγ 0 le_rfl), one_pow]
    have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
    simpa using h3

/-- **Round spheres are smooth spheres.**  Every sphere of positive radius of `ℝ³` is a smooth
sphere. -/
theorem isSmoothSphere_sphere (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsSmoothSphere (sphere c r) := by
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => c + r • x
      invFun := fun y => r⁻¹ • (y - c)
      left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      right_inv := fun y => by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      contMDiff_toFun :=
        (show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => c + r • x by fun_prop).contMDiff
      contMDiff_invFun :=
        (show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => r⁻¹ • (y - c) by
          fun_prop).contMDiff }
  have hΦ : ∀ x, Φ x = c + r • x := fun x => rfl
  have himg : Φ '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = sphere c r := by
    ext y
    simp only [mem_image, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hΦ, add_sub_cancel_left, norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]
    · intro hy
      refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
      · rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      · rw [hΦ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  rw [← himg]
  exact isSmoothSphere_unitSphere.image_diffeomorph Φ

end Knot
