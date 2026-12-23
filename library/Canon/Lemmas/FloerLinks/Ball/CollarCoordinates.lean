/-
Collars of spheres read in the coordinates of four-space.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Collars in coordinates

A collar `c` of a sphere in a 4-manifold with coordinates `j` in `ℝ⁴` is read as the map
`(1 + σ τ) • p ↦ j (c (p, τ))` of a shell on one side of the unit sphere, which extends to a
diffeomorphism of a neighbourhood of the sphere: a bicollar of its image.

## Main results

* `FloerLinks.LinkedBall.radialDir`: the direction of a point.
* `FloerLinks.LinkedBall.exists_collarCoordinates`: the extension, with its radial
  differential.
-/

open Set Metric Function Filter Module
open scoped ContDiff Topology Manifold RealInnerProductSpace

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere has dimension three. -/
local instance fact_finrank_four : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The direction of a point of `ℝ⁴`, a pole at the origin. -/
def radialDir (x : E4) : sphere (0 : E4) 1 :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

/-- The direction away from the origin is the normalised point. -/
theorem coe_radialDir {x : E4} (hx : x ≠ 0) : (radialDir x : E4) = ‖x‖⁻¹ • x := by
  rw [radialDir, dif_neg hx]

/-- The direction of a positive multiple of a unit vector is that vector. -/
theorem radialDir_smul (p : sphere (0 : E4) 1) {a : ℝ} (ha : 0 < a) :
    radialDir (a • (p : E4)) = p := by
  have hp := mem_sphere_zero_iff_norm.1 p.2
  refine Subtype.ext ?_
  rw [coe_radialDir (smul_ne_zero ha.ne' (ne_zero_of_mem_unit_sphere p)), norm_smul, hp, mul_one,
    Real.norm_of_nonneg ha.le, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- The direction is smooth away from the origin. -/
theorem contMDiffOn_radialDir : ContMDiffOn (𝓡 4) (𝓡 3) ∞ radialDir {0}ᶜ := by
  let U : TopologicalSpace.Opens E4 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff (𝓡 4) (𝓡 3) ∞ fun x : U => radialDir (x : E4) := by
    have h : ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : U => ‖(x : E4)‖⁻¹ • (x : E4) := fun x =>
      ((((contDiffAt_norm ℝ (x.2 : (x : E4) ≠ 0)).inv (norm_ne_zero_iff.2 x.2)).smul
        contDiffAt_id).contMDiffAt).comp (f := fun x : U => (x : E4)) x (contMDiff_subtype_val x)
    have := h.codRestrict_sphere (n := 3)
      fun x => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (x.2 : (x : E4) ≠ 0))
    exact this.congr fun x => Subtype.ext (coe_radialDir x.2)
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 (hU ⟨x, hx⟩)).contMDiffWithinAt

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **A collar in coordinates.**  A collar `c` of a sphere, read by a smooth injective immersion
`j` into `ℝ⁴` on the side `σ` of the unit sphere, extends to a diffeomorphism `K` of a
neighbourhood of the sphere; its differential takes the radial vector to the collar direction. -/
theorem exists_collarCoordinates {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {j : W → E4}
    (hj : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ j) (hji : Injective j)
    (hjd : ∀ w, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) j w)) {ε : ℝ} (hε : 0 < ε)
    {c : sphere (0 : E4) 1 × ℝ → W}
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε))
    (hci : InjOn c (univ ×ˢ Ico 0 ε))
    (hcd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε, Bijective
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) q)) :
    ∃ (K : OpenPartialHomeomorph E4 E4) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧
      sphere (0 : E4) 1 ⊆ K.source ∧ ContDiffOn ℝ ∞ K K.source ∧
      ContDiffOn ℝ ∞ K.symm K.target ∧ (∀ x ∈ K.source, Bijective (fderiv ℝ K x)) ∧
      (∀ p : sphere (0 : E4) 1, ∀ τ ∈ Ico 0 δ, (1 + σ * τ) • (p : E4) ∈ K.source ∧
        K ((1 + σ * τ) • (p : E4)) = j (c (p, τ))) ∧
      ∀ p : sphere (0 : E4) 1, fderiv ℝ K p (σ • (p : E4)) =
        mfderiv (𝓡∂ 4) (𝓡 4) j (c (p, 0)) (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c
          (univ ×ˢ Ico 0 ε) (p, 0) (0, (1 : ℝ))) := by
  set D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε with hD
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set f : E4 → E4 := fun x => j (c (radialDir x, σ * (‖x‖ - 1))) with hf
  have hfc : ∀ p : sphere (0 : E4) 1, ∀ τ, 0 < 1 + σ * τ →
      f ((1 + σ * τ) • (p : E4)) = j (c (p, τ)) := fun p τ h => by
    rw [hf]
    simp only [radialDir_smul p h, norm_smul, mem_sphere_zero_iff_norm.1 p.2,
      Real.norm_of_nonneg h.le, mul_one, add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
  have hfs : ∀ S : Set E4, (∀ x ∈ S, x ≠ 0 ∧ σ * (‖x‖ - 1) ∈ Ico 0 ε) → ContDiffOn ℝ ∞ f S := by
    intro S hS
    have hq : ContMDiffOn (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : E4 => (radialDir x, σ * (‖x‖ - 1))) S := fun x hx =>
      (contMDiffOn_radialDir.mono (fun y hy => (hS y hy).1) x hx).prodMk
        ((contDiffAt_const.mul ((contDiffAt_norm ℝ (hS x hx).1).sub
          contDiffAt_const)).contMDiffAt.contMDiffWithinAt)
    exact contMDiffOn_iff_contDiffOn.1
      (hj.comp_contMDiffOn (hc.comp hq fun x hx => ⟨mem_univ _, (hS x hx).2⟩))
  obtain ⟨g, hg, hgf⟩ : ∃ g : E4 → E4, ContDiffOn ℝ ∞ g {0}ᶜ ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), 0 ≤ σ * (‖x‖ - 1) → g x = f x := by
    rcases hσ with rfl | rfl
    · obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventually_eq_outer (b := 1 + ε) (by linarith)
        (hfs {x | 1 ≤ ‖x‖ ∧ ‖x‖ < 1 + ε} fun x hx => ⟨norm_ne_zero_iff.1 (by linarith [hx.1]),
          by constructor <;> linarith [hx.1, hx.2]⟩)
      exact ⟨g, hg, hgf.mono fun x h hx => h (by linarith)⟩
    · obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventually_eq_inner (a := max (1 - ε) 0)
        (max_lt (by linarith) zero_lt_one) (hfs {x | max (1 - ε) 0 < ‖x‖ ∧ ‖x‖ ≤ 1}
          fun x hx => ⟨norm_ne_zero_iff.1 (((le_max_right _ _).trans_lt hx.1).ne'), by
            constructor <;> linarith [hx.2, (le_max_left (1 - ε) 0).trans_lt hx.1]⟩)
      exact ⟨g, hg.contDiffOn, hgf.mono fun x h hx => h (by linarith)⟩
  obtain ⟨δ₀, hδ₀, hδ₀g⟩ := (eventually_nhdsSet_iff_exists.1 hgf).elim fun U hU =>
    ((isCompact_sphere (0 : E4) 1).exists_thickening_subset_open hU.1 hU.2.1).imp
      fun δ h => (⟨h.1, fun x hx => hU.2.2 x (h.2 hx)⟩ : 0 < δ ∧
        ∀ x ∈ thickening δ (sphere (0 : E4) 1), 0 ≤ σ * (‖x‖ - 1) → g x = f x)
  have habs : ∀ τ : ℝ, |σ * τ| = |τ| := fun τ => by
    rcases hσ with rfl | rfl <;> simp
  have hthick : ∀ (p : sphere (0 : E4) 1) {δ τ : ℝ}, |τ| < δ →
      (1 + σ * τ) • (p : E4) ∈ thickening δ (sphere (0 : E4) 1) := fun p δ τ h =>
    mem_thickening_iff.2 ⟨p, p.2, by
      rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_eq_abs, habs]
      exact h⟩
  have hgval : ∀ p : sphere (0 : E4) 1, ∀ τ ∈ Ico 0 (min δ₀ (min ε 1)),
      g ((1 + σ * τ) • (p : E4)) = j (c (p, τ)) := fun p τ hτ => by
    have h1 : τ < 1 := hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 1 + σ * τ := by
      have := (abs_lt.1 ((habs τ).trans_lt (abs_lt.2 ⟨by linarith [hτ.1], h1⟩))).1
      linarith
    rw [hδ₀g _ (hthick p (abs_lt.2 ⟨by linarith [hτ.1], hτ.2.trans_le (min_le_left _ _)⟩)) (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_of_nonneg hpos.le,
        add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
      exact hτ.1), hfc p τ hpos]
  have hgp : ∀ p : sphere (0 : E4) 1, g p = j (c (p, 0)) := fun p => by
    simpa using hgval p 0 ⟨le_rfl, lt_min hδ₀ (lt_min hε one_pos)⟩
  -- the differential at a point of the sphere
  let ρ : sphere (0 : E4) 1 × ℝ → E4 := fun q => (1 + σ * q.2) • (q.1 : E4)
  have hρ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ ρ :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  have hdiff : ∀ p : sphere (0 : E4) 1,
      Bijective (fderiv ℝ g p) ∧ fderiv ℝ g p (σ • (p : E4)) =
        mfderiv (𝓡∂ 4) (𝓡 4) j (c (p, 0))
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0) (0, (1 : ℝ))) := by
    intro p
    have hpD : (p, (0 : ℝ)) ∈ D := ⟨mem_univ _, le_rfl, hε⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D (p, 0) :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico 0 ε 0 hpD.2))
    have hgd : HasFDerivAt g (fderiv ℝ g p) (ρ (p, 0)) := by
      rw [show ρ (p, 0) = (p : E4) by simp [ρ]]
      exact ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds
        (ne_zero_of_mem_unit_sphere p))).differentiableAt (by simp)).hasFDerivAt
    have hρd := ((hρ (p, 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 := (hgd.hasMFDerivAt.comp (p, (0 : ℝ)) hρd).hasMFDerivWithinAt (s := D)
    have h2 := ((hj _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      (p, (0 : ℝ)) ((hc _ hpD).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have heq : g ∘ ρ =ᶠ[𝓝[D] (p, 0)] j ∘ c := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_univ.prod isOpen_Iio).mem_nhds (⟨mem_univ _, lt_min hδ₀ (lt_min hε one_pos)⟩ :
          (p, (0 : ℝ)) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Iio (min δ₀ (min ε 1))))] with q hq hq'
      exact hgval q.1 q.2 ⟨hq.2.1, hq'.2⟩
    have huniq := hu.eq (h1.congr_of_eventuallyEq heq.symm (heq.eq_of_nhdsWithin hpD).symm) h2
    have happ : ∀ v, fderiv ℝ g p (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ρ (p, 0) v) =
        mfderiv (𝓡∂ 4) (𝓡 4) j (c (p, 0))
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0) v) :=
      fun v => DFunLike.congr_fun huniq v
    have hsurj : Surjective (fderiv ℝ g p) := fun w => by
      obtain ⟨v, hv⟩ := ((hjd _).comp (hcd _ hpD)).2 w
      exact ⟨_, (happ v).trans hv⟩
    refine ⟨⟨LinearMap.injective_iff_surjective.2 (show Surjective (fderiv ℝ g p).toLinearMap
      from hsurj), hsurj⟩, ?_⟩
    refine (congrArg (fderiv ℝ g p) (?_ : σ • (p : E4) = _)).trans (happ ((0 : _), (1 : ℝ)))
    have h3 : HasDerivAt (fun τ : ℝ => ρ (p, τ)) (σ • (p : E4)) 0 := by
      simpa [ρ] using (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add 1).smul_const (p : E4)
    have h4 := hρd.comp (0 : ℝ)
      ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) p (0 : ℝ)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)))
    have h5 := h4.mfderiv.symm.trans (h3.hasFDerivAt.hasMFDerivAt).mfderiv
    have h6 := (DFunLike.congr_fun h5 (1 : ℝ)).trans
      (by simp : (ContinuousLinearMap.toSpanSingleton ℝ (σ • (p : E4))) (1 : ℝ) = σ • (p : E4))
    exact h6.symm
  obtain ⟨K, hK, -, hKg, hKs, hKs', hKd⟩ := exists_openPartialHomeomorph_of_compact
    (isCompact_sphere (0 : E4) 1) isOpen_compl_singleton
    (fun x hx => ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩) hg
    (fun x hx y hy e => by
      have h := hji ((hgp ⟨x, hx⟩).symm.trans (e.trans (hgp ⟨y, hy⟩)))
      exact congrArg (fun q : sphere (0 : E4) 1 × ℝ => (q.1 : E4))
        (hci ⟨mem_univ _, le_rfl, hε⟩ ⟨mem_univ _, le_rfl, hε⟩ h))
    fun x hx => (hdiff ⟨x, hx⟩).1
  obtain ⟨δ₁, hδ₁, hδ₁K⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open
    K.open_source hK
  refine ⟨K, min δ₁ (min δ₀ (min ε (1 / 2))), by positivity, ?_, ?_, hK, hKs, hKs',
    fun x hx => hKg ▸ hKd x hx, fun p τ hτ => ⟨?_, ?_⟩, fun p => hKg ▸ (hdiff p).2⟩
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (by norm_num)
  · exact hδ₁K (hthick p (abs_lt.2 ⟨by linarith [hτ.1], hτ.2.trans_le (min_le_left _ _)⟩))
  · rw [hKg]
    exact hgval p τ ⟨hτ.1, hτ.2.trans_le ((min_le_right _ _).trans
      (min_le_min le_rfl (min_le_min le_rfl (by norm_num))))⟩

end FloerLinks.LinkedBall

end
