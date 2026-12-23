import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
/-
Points at which a holomorphic disc is tangent to the plane over a line of the Reeb flow.
-/

/-!
# Tangencies of a disc

A disc with boundary on the Legendrian link is tangent to the planes over lines of the Reeb flow at
isolated points only, or everywhere. Where it is not, the unit covectors of its points are
different.

## Main results

* `KnotContact.LinkDisc.eventually_notMem_reebPlane`: tangencies are isolated.
* `KnotContact.LinkDisc.exists_injOn`: elsewhere the unit covectors are different.
* `KnotContact.LinkDisc.exists_unitCovector_ne`: no open set lies over one line.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

theorem contDiffAt_unitCovector {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ unitCovector x :=
  contDiffAt_fst.prodMk
    (((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_snd)

/-- Unit covectors change unless the covector moves on its ray. -/
theorem mem_reebPlane_of_fderiv_unitCovector {x v : Phase} (hx : x.2 ≠ 0)
    (hv : fderiv ℝ unitCovector x v = 0) : v ∈ reebPlane x := by
  have h1 := ((contDiffAt_unitCovector hx).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Phase => ‖y.2‖) (fderiv ℝ (fun y : Phase => ‖y.2‖) x) x :=
    (differentiableAt_snd.norm ℝ hx).hasFDerivAt
  have h3 := h1.fst.prodMk (h2.smul h1.snd)
  have h4 : (fun y : Phase => ((unitCovector y).1, ‖y.2‖ • (unitCovector y).2)) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y (hy : y.2 ≠ 0)
    simp [unitCovector, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy)]
  have h5 : _ = v :=
    congrArg (fun f => f v) ((h3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_id x))
  refine mem_reebPlane.2 ⟨0, fderiv ℝ (fun y : Phase => ‖y.2‖) x v * ‖x.2‖⁻¹, h5.symm.trans ?_⟩
  simp [unitCovector, smul_smul, hv]

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)

namespace LinkDisc

theorem mem_puncturedHalf {z : ℂ} (hz : 0 < z.im) : z ∈ puncturedHalf D.puncture :=
  ⟨hz.le, fun i h => by simp [h] at hz⟩

theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem upperHalf_mem_nhds {z : ℂ} (hz : 0 < z.im) : upperHalf ∈ 𝓝 z :=
  mem_of_superset (isOpen_upper.mem_nhds hz) fun _ hy => le_of_lt (Set.mem_ofPred.1 hy)

theorem isHolomorphicOn : HolomorphicCurve.IsHolomorphicOn J D.toFun {z | 0 < z.im} := by
  refine ⟨D.contDiffOn.mono fun z hz => D.mem_puncturedHalf hz, fun z hz => ?_⟩
  have h := D.holomorphic z (D.mem_puncturedHalf hz)
  rwa [fderivWithin_of_mem_nhds (upperHalf_mem_nhds hz)] at h

theorem continuousOn_fderivWithin :
    ContinuousOn (fderivWithin ℝ D.toFun upperHalf) (puncturedHalf D.puncture) := by
  have h1 : puncturedHalf D.puncture = upperHalf ∩ {z | ∀ i, z ≠ D.puncture i} := rfl
  have h2 : IsOpen {z : ℂ | ∀ i, z ≠ D.puncture i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne
  have h3 : UniqueDiffOn ℝ (puncturedHalf D.puncture) :=
    UniqueDiffOn.inter (fun _ hz => uniqueDiffWithinAt_upper hz) h2
  refine (D.contDiffOn.continuousOn_fderivWithin h3 (by simp)).congr fun z hz => ?_
  rw [h1, fderivWithin_inter (h2.mem_nhds hz.2)]

/-- A disc that is not everywhere tangent to the planes over lines of the Reeb flow is so at
isolated points only. -/
theorem eventually_notMem_reebPlane
    (hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z)) {z : ℂ}
    (hz : 0 < z.im) : ∀ᶠ y in 𝓝[≠] z, fderiv ℝ D.toFun y Complex.I ∉ reebPlane (D.toFun y) := by
  set T : Set ℂ := {z | ∀ᶠ y in 𝓝 z, fderiv ℝ D.toFun y Complex.I ∈ reebPlane (D.toFun y)} with hT
  have hdich : ∀ z : ℂ, 0 < z.im → z ∈ T ∨
      ∀ᶠ y in 𝓝[≠] z, fderiv ℝ D.toFun y Complex.I ∉ reebPlane (D.toFun y) := fun z hz =>
    eventually_mem_reebPlane_or D.cylindrical isOpen_upper D.isHolomorphicOn
      (fun y hy => D.fibre_ne_zero y (D.mem_puncturedHalf hy)) hz
  have hTo : IsOpen T := isOpen_setOfPred_eventually_nhds
  have hTo' : IsOpen {z | 0 < z.im ∧ z ∉ T} := isOpen_iff_mem_nhds.2 fun y hy => by
    have h1 := (hdich y hy.1).resolve_left hy.2
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1, isOpen_upper.mem_nhds hy.1] with w h2 h3
    refine ⟨h3, fun hw => ?_⟩
    by_cases hwy : w = y
    · exact hy.2 (hwy ▸ hw)
    · exact h2 hwy hw.self_of_nhds
  by_contra h
  have hall : {z : ℂ | 0 < z.im} ⊆ T :=
    IsPreconnected.subset_left_of_subset_union hTo hTo'
      (disjoint_left.2 fun y h1 h2 => h2.2 h1) (fun y hy => (em (y ∈ T)).imp id fun h => ⟨hy, h⟩)
      ⟨z, hz, (hdich z hz).resolve_right h⟩ (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨z₀, hz₀, h0⟩ := hne
  refine h0 ((contactPart_eq_zero_iff (D.fibre_ne_zero z₀ hz₀)).1 ?_)
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf D.puncture := fun y hy => D.mem_puncturedHalf hy
  have hbot : (𝓝[{z : ℂ | 0 < z.im}] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    exact hz₀.1
  have hu : ContinuousWithinAt (fun z => contactPart (D.toFun z)) (puncturedHalf D.puncture) z₀ :=
    (contDiffOn_contactPart.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds
      (D.fibre_ne_zero z₀ hz₀))).continuousAt.comp_continuousWithinAt
        (D.contDiffOn.continuousOn z₀ hz₀)
  have hd := (hu.clm_apply ((D.continuousOn_fderivWithin z₀ hz₀).clm_apply
    (continuousWithinAt_const (b := Complex.I)))).mono hsub
  refine tendsto_nhds_unique_of_eventuallyEq hd tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun y hy => ?_)
  beta_reduce
  rw [fderivWithin_of_mem_nhds (upperHalf_mem_nhds hy)]
  exact (contactPart_eq_zero_iff (D.fibre_ne_zero y (hsub hy))).2 (hall hy).self_of_nhds

/-- Where a disc is not tangent to the plane over the line of the Reeb flow, the unit covectors of
its points are different. -/
theorem exists_injOn {z : ℂ} (hz : 0 < z.im)
    (h : fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z)) :
    ∃ O ∈ 𝓝 z, InjOn (fun y => unitCovector (D.toFun y)) O := by
  have h0 := D.fibre_ne_zero z (D.mem_puncturedHalf hz)
  have hu := D.isHolomorphicOn.1.contDiffAt (isOpen_upper.mem_nhds hz)
  have hv := contDiffAt_unitCovector h0
  refine ((hv.comp z hu).hasStrictFDerivAt (by simp)).exists_nhds_injOn
    ((injective_iff_map_eq_zero _).2 fun ζ hζ => ?_)
  rw [fderiv_comp z (hv.differentiableAt (by simp)) (hu.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply] at hζ
  by_contra hζ0
  have h1 := mem_reebPlane_of_fderiv_unitCovector h0 hζ
  have h2 : fderiv ℝ D.toFun z (Complex.I * ζ) ∈ reebPlane (D.toFun z) := by
    rw [D.isHolomorphicOn.fderiv_mul_I hz (D.cylindrical.apply_apply _ h0)]
    exact D.cylindrical.apply_mem_reebPlane h0 h1
  have h3 : Complex.I = (Complex.I / ζ).re • ζ + (Complex.I / ζ).im • (Complex.I * ζ) := by
    conv_lhs => rw [← div_mul_cancel₀ Complex.I hζ0, ← Complex.re_add_im (Complex.I / ζ)]
    simp only [Complex.real_smul]
    ring
  refine h ?_
  rw [h3, map_add, map_smul, map_smul]
  exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- No open set is mapped to the plane over one line of the Reeb flow. -/
theorem exists_unitCovector_ne
    (hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z)) {O : Set ℂ}
    (hO : IsOpen O) (hO0 : O.Nonempty) (hOu : O ⊆ {z | 0 < z.im}) {y : Phase} (hy : ‖y.2‖ = 1) :
    ∃ z ∈ O, ∀ t, unitCovector (D.toFun z) ≠ reebFlow t y := by
  by_contra! h
  obtain ⟨z₁, hz₁⟩ := hO0
  obtain ⟨z, hz, hzO⟩ := ((D.eventually_notMem_reebPlane hne (hOu hz₁)).and
    (nhdsWithin_le_nhds (hO.mem_nhds hz₁))).exists
  have h0 := D.fibre_ne_zero z (D.mem_puncturedHalf (hOu hzO))
  have hu := (D.isHolomorphicOn.1.contDiffAt (isOpen_upper.mem_nhds (hOu hzO))).differentiableAt
    (by simp)
  have hy0 : ∀ r : ℝ, orthogonalPart y.2 (r • y.2) = 0 := fun r => by
    rw [map_smul, orthogonalPart_apply, real_inner_self_eq_norm_sq, hy]
    simp
  have h1 : ∀ w ∈ O, (D.toFun w).2 = ‖(D.toFun w).2‖ • y.2 ∧
      contactPart y (D.toFun w) = contactPart y (y.1, 0) := by
    intro w hw
    obtain ⟨t, ht⟩ := h w hw
    obtain ⟨h2, h3⟩ : (D.toFun w).1 = y.1 + t • y.2 ∧ ‖(D.toFun w).2‖⁻¹ • (D.toFun w).2 = y.2 :=
      Prod.ext_iff.1 ht
    have h4 : (D.toFun w).2 = ‖(D.toFun w).2‖ • y.2 := by
      rw [← h3, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2
        (D.fibre_ne_zero w (D.mem_puncturedHalf (hOu hw)))), one_smul]
    exact ⟨h4, by rw [contactPart_apply, contactPart_apply, h2, h4, map_add, hy0, hy0, add_zero,
      map_zero]⟩
  have h2 := (contactPart y).hasFDerivAt.comp z hu.hasFDerivAt
  have h3 : (contactPart y ∘ D.toFun) =ᶠ[𝓝 z] fun _ => contactPart y (y.1, 0) :=
    eventually_of_mem (hO.mem_nhds hzO) fun w hw => (h1 w hw).2
  have h4 : contactPart y (fderiv ℝ D.toFun z Complex.I) = 0 := congrArg (fun f => f Complex.I)
    ((h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_const _ z))
  refine hz ((contactPart_eq_zero_iff h0).1 ?_)
  rw [contactPart, (h1 z hzO).1, orthogonalPart_smul (norm_ne_zero_iff.2 h0)]
  exact h4

end LinkDisc

end KnotContact
