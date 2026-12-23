/-
Smooth discs in surfaces inside given neighbourhoods.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Virtual.StableEquivalence

/-!
# Smooth discs and their neighbourhoods

A smooth disc of a surface is the image of the closed unit disc under an immersion of the whole
plane.  The immersion can be chosen inside any neighbourhood of the disc, and a disc is moved into
a small neighbourhood of any of its points by a diffeomorphism that fixes a given closed set off
the disc.

## Main results

* `exists_param_subset`: the parametrisation inside a neighbourhood.
* `isSmoothDisc_image`: partial diffeomorphisms carry discs to discs.
* `exists_diffeomorph_image_subset`: discs moved into small neighbourhoods of their points.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Virtual

noncomputable section

namespace FurtherNotions.StableSurfaceLink

/-- The plane is embedded in the disc of radius `r > 1` so that the closed unit disc goes onto
itself. -/
theorem exists_plane_to_ball {r : ℝ} (hr : 1 < r) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ h ∧ Injective h ∧
      (∀ z, Injective (fderiv ℝ h z)) ∧ (∀ z, h z ∈ ball 0 r) ∧
      h '' closedBall 0 1 = closedBall 0 1 := by
  have hb : 0 < r ^ 2 - 1 := by nlinarith
  have hr0 : 0 < r := by linarith
  set h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    (r / √(r ^ 2 - 1 + ‖v‖ ^ 2)) • v with hh
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    (√(r ^ 2 - 1) / √(r ^ 2 - ‖w‖ ^ 2)) • w with hk
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < r ^ 2 - 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hnorm : ∀ v, ‖h v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 / (r ^ 2 - 1 + ‖v‖ ^ 2) := fun v => by
    rw [hh, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hpos v).le]
    ring
  have hsub : ∀ v, r ^ 2 - ‖h v‖ ^ 2 = r ^ 2 * (r ^ 2 - 1) / (r ^ 2 - 1 + ‖v‖ ^ 2) := fun v => by
    rw [hnorm, eq_div_iff (hpos v).ne', sub_mul, div_mul_cancel₀ _ (hpos v).ne']
    ring
  have hlt : ∀ v, ‖h v‖ < r := fun v => by
    refine lt_of_pow_lt_pow_left₀ 2 hr0.le (sub_pos.1 ?_)
    rw [hsub]
    have := hpos v
    positivity
  have hkh : ∀ v, k (h v) = v := fun v => by
    have h1 := hpos v
    rw [hk]
    show (√(r ^ 2 - 1) / √(r ^ 2 - ‖h v‖ ^ 2)) • h v = v
    rw [hsub, hh, smul_smul]
    have h2 : √(r ^ 2 - 1) / √(r ^ 2 * (r ^ 2 - 1) / (r ^ 2 - 1 + ‖v‖ ^ 2)) *
        (r / √(r ^ 2 - 1 + ‖v‖ ^ 2)) = 1 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
      have h3 := Real.sqrt_pos.2 h1
      have h4 := Real.sqrt_pos.2 hb
      field_simp
    rw [h2, one_smul]
  have hhs : ContDiff ℝ ∞ h :=
    (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => (hpos v).ne')
      fun v => (Real.sqrt_pos.2 (hpos v)).ne').smul contDiff_id
  have hks : ∀ v, ContDiffAt ℝ ∞ k (h v) := fun v => by
    have h1 : 0 < r ^ 2 - ‖h v‖ ^ 2 := by
      rw [hsub]
      have := hpos v
      positivity
    exact (contDiffAt_const.div ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h1.ne')
      (Real.sqrt_pos.2 h1).ne').smul contDiffAt_id
  refine ⟨h, hhs, fun v w e => by rw [← hkh v, e, hkh], fun z v w e => ?_,
    fun z => mem_ball_zero_iff.2 (hlt z), ?_⟩
  · have h1 : (fderiv ℝ k (h z)).comp (fderiv ℝ h z) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp z ((hks z).differentiableAt (by simp))
        (hhs.differentiable (by simp) z), show k ∘ h = id from funext hkh, fderiv_id]
    simpa using (DFunLike.congr_fun h1 v).symm.trans
      ((congrArg (fderiv ℝ k (h z)) e).trans (DFunLike.congr_fun h1 w))
  · have hle : ∀ v, ‖h v‖ ≤ 1 ↔ ‖v‖ ≤ 1 := fun v => by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg v), hnorm,
        div_le_one (hpos v)]
      constructor <;> intro h' <;> nlinarith
    ext w
    simp only [mem_image, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hle v).2 hv
    · intro hw
      have h1 : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have h2 : r ^ 2 - 1 + ‖k w‖ ^ 2 = r ^ 2 * (r ^ 2 - 1) / (r ^ 2 - ‖w‖ ^ 2) := by
        rw [hk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hb.le,
          Real.sq_sqrt h1.le, eq_div_iff h1.ne', add_mul, div_mul_eq_mul_div,
          div_mul_cancel₀ _ h1.ne']
        ring
      have h3 : h (k w) = w := by
        show (r / √(r ^ 2 - 1 + ‖k w‖ ^ 2)) • k w = w
        rw [h2, hk, smul_smul]
        have h4 : r / √(r ^ 2 * (r ^ 2 - 1) / (r ^ 2 - ‖w‖ ^ 2)) *
            (√(r ^ 2 - 1) / √(r ^ 2 - ‖w‖ ^ 2)) = 1 := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
          have h5 := Real.sqrt_pos.2 h1
          have h6 := Real.sqrt_pos.2 hb
          field_simp
        rw [h4, one_smul]
      exact ⟨k w, (hle _).1 (h3.symm ▸ hw), h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth disc in an open set has a parametrisation by the plane inside that set. -/
theorem exists_param_subset {D U : Set M} (hD : IsSmoothDisc I D) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ d ∧ Injective d ∧
        (∀ z, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I d z)) ∧
        d '' closedBall 0 1 = D ∧ ∀ z, d z ∈ U := by
  obtain ⟨d, hd, hi, hm, rfl⟩ := hD
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_thickening_subset_open (hU.preimage hd.continuous) (image_subset_iff.1 hDU)
  rw [thickening_closedBall hδ zero_le_one] at hδU
  obtain ⟨h, hh, hhi, hhm, hhr, hhD⟩ := exists_plane_to_ball (r := δ + 1) (by linarith)
  refine ⟨d ∘ h, hd.comp hh.contMDiff, hi.comp hhi, fun z => ?_, ?_, fun z => hδU (hhr z)⟩
  · rw [mfderiv_comp z (hd.mdifferentiableAt (by simp)) (hh.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (hm _).comp (hhm z)
  · rw [image_comp, hhD]

/-- A partial diffeomorphism carries the smooth discs in its source to smooth discs. -/
theorem isSmoothDisc_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] (g : PartialDiffeomorph I J M N ∞) {D : Set M} (hD : IsSmoothDisc I D)
    (hg : D ⊆ g.source) : IsSmoothDisc J (g '' D) := by
  obtain ⟨d, hd, hi, hm, rfl, hr⟩ := exists_param_subset hD g.open_source hg
  have hloc : ∀ z, IsLocalDiffeomorphAt I J ∞ g (d z) := fun z => ⟨g, hr z, fun _ _ => rfl⟩
  refine ⟨g ∘ d, fun z => (hloc z).contMDiffAt.comp z (hd z), fun z w e => hi
    (g.toPartialEquiv.injOn (hr z) (hr w) e), fun z => ?_, image_comp _ _ _⟩
  rw [mfderiv_comp z ((hloc z).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
  exact ((hloc z).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hm z)

/-- A smooth disc is moved into a given neighbourhood of one of its points by a diffeomorphism
which preserves orientations and fixes the points of a closed set off the disc. -/
theorem exists_diffeomorph_image_subset [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    [IsManifold I ∞ M] [T2Space M] {D K W : Set M} (hD : IsSmoothDisc I D) (hK : IsClosed K)
    (hDK : Disjoint D K) (hW : IsOpen W) {x : M} (hx : x ∈ D) (hxW : x ∈ W) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o g) ∧
      (∀ y ∈ K, g y = y) ∧ g '' D ⊆ W := by
  obtain ⟨d, hd, hi, hm, rfl, hr⟩ :=
    exists_param_subset hD hK.isOpen_compl (disjoint_left.1 hDK)
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hW.preimage hd.continuous) v hxW
  have hδ : ε / 2 ≠ 0 := by positivity
  have hf : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt (fun z => v + (ε / 2) • z)
      ((ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) z := fun z =>
    ((hasFDerivAt_id z).const_smul (ε / 2)).const_add v
  obtain ⟨h, C, hC, hhC, hh⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := fun z => v + (ε / 2) • z) isOpen_univ (subset_univ _)
    (contDiff_const.add (contDiff_id.const_smul _)).contDiffOn
    (fun a _ b _ e => smul_right_injective _ hδ (add_left_cancel e))
    (fun z _ => by
      rw [(hf z).fderiv]
      exact ⟨smul_right_injective _ hδ, fun y => ⟨(ε / 2)⁻¹ • y, smul_inv_smul₀ hδ y⟩⟩)
    (by
      rw [(hf 0).fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I d z) := fun z =>
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I d z
    ⟨hm z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (finrank_euclideanSpace_fin.trans hE.symm)).1 (hm z)⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hgo, hgd, hgf⟩ := Manifold.exists_diffeomorph_extend_ball (I := I) (fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hd y) (hbij z))
    hi h hC hhC
  refine ⟨g, hgo, fun y hy => hgf y ?_, ?_⟩
  · rintro ⟨z, -, rfl⟩
    exact hr z hy
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hgd, hh z hz]
    refine hεW ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [norm_nonneg z]

end FurtherNotions.StableSurfaceLink
