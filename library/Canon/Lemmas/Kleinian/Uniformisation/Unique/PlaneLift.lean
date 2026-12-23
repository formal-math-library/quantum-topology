/-
Lifts between coverings of a surface by regions of the plane.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Kleinian.Uniformisation.DilatationPullback
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Lifts between coverings by regions of the plane

A covering `p` of a surface by a simply connected region `W` of the plane, holomorphic for a
complex structure, receives from a smooth covering `q` by a simply connected region `U` a lift
`R : U → W` with `p ∘ R = q`.  It is a bijection and has the dilatation of the structure pulled
back by `q`.  Such a lift commutes with Möbius transformations that preserve the fibres as soon as
it does so at one point.

## Main results

* `Kleinian.Uniformisation.exists_lift_dilatation`: the lift.
* `Kleinian.Uniformisation.bijective_planeDeriv_of_covering`: the differential of `p` is bijective.
* `Kleinian.Uniformisation.lift_moebius_commute`: the equivariance.
-/

open Complex Filter Set Topology Hyperbolic
open scoped Manifold ContDiff MatrixGroups

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

variable {S : Type*} [TopologicalSpace S]

section Smooth

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p q : ℂ → S} {R : ℂ → ℂ} {U W : Set ℂ}

/-- A continuous lift of a smooth map through a smooth map with bijective differential is
smooth. -/
theorem contDiffOn_planeLift (hU : IsOpen U) (hW : IsOpen W)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q U) (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p W)
    (hpb : ∀ w ∈ W, Function.Bijective (planeDeriv p w)) (hR : ContinuousOn R U)
    (hm : MapsTo R U W) (he : ∀ z ∈ U, p (R z) = q z) : ContDiffOn ℝ ∞ R U := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  set c := chartAt ℂ (q z)
  have hc := contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := q z)
  have hpz : p (R z) ∈ c.source := (he z hz) ▸ mem_chart_source ℂ (q z)
  have hcp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c (p (R z)) :=
    hc.contMDiffAt (c.open_source.mem_nhds hpz)
  have hpAt := hp.contMDiffAt (hW.mem_nhds (hm hz))
  have hqAt := hq.contMDiffAt (hU.mem_nhds hz)
  have hf : ContDiffAt ℝ ∞ (c ∘ p) (R z) := contMDiffAt_iff_contDiffAt.1 (hcp.comp _ hpAt)
  have hg : ContDiffAt ℝ ∞ (c ∘ q) z := contMDiffAt_iff_contDiffAt.1
    ((hc.contMDiffAt (c.open_source.mem_nhds (mem_chart_source ℂ (q z)))).comp z hqAt)
  have hcb : Function.Bijective (surfaceDeriv c (p (R z))) := by
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ))
      (show p (R z) ∈ (extChartAt 𝓘(ℝ, ℂ) (q z)).source by simpa [extChartAt] using hpz)
    have h0 : (extChartAt 𝓘(ℝ, ℂ) (q z) : S → ℂ) = c := by simp [c]
    rw [h0] at hL
    show Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (p (R z)))
    rw [← hL]
    exact L.bijective
  have hbij : Function.Bijective (fderiv ℝ (c ∘ p) (R z)) := by
    rw [show (fderiv ℝ (c ∘ p) (R z) : ℂ → ℂ) = surfaceDeriv c (p (R z)) ∘ planeDeriv p (R z) from
      funext fun v => fderiv_comp_eq (hcp.mdifferentiableAt (by simp))
        (hpAt.mdifferentiableAt (by simp)) v]
    exact hcb.comp (hpb _ (hm hz))
  obtain ⟨L, hL⟩ := isInvertible_of_bijective hbij
  have hd : HasFDerivAt (c ∘ p) (L : ℂ →L[ℝ] ℂ) (R z) := by
    rw [hL]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hd hne
  have hinv := hf.to_localInverse hd hne
  rw [show (c ∘ p) (R z) = (c ∘ q) z by simp [he z hz]] at hinv
  refine (hinv.comp z hg).congr_of_eventuallyEq ?_
  filter_upwards [(hR.continuousAt (hU.mem_nhds hz)).eventually hs.eventually_left_inverse,
    hU.mem_nhds hz] with w hw hwU
  rw [Function.comp_apply, Function.comp_apply, ← he w hwU]
  exact hw.symm

/-- **The lift.**  Between coverings of a surface by simply connected regions of the plane, the
second holomorphic for `X`, there is a bijective lift with the dilatation of `X` pulled back by
the first. -/
theorem exists_lift_dilatation {X : Surface.ComplexStructure ℂ S} (hU : IsOpen U) (hW : IsOpen W)
    (hUs : IsSimplyConnected U) (hWs : IsSimplyConnected W)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q U)
    (hqb : ∀ z ∈ U, Function.Bijective (planeDeriv q z))
    (hpos : ∀ z ∈ U, 0 < (pullTensor X q z 1).im) (hqc : IsCoveringMap (U.domRestrict q))
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p W)
    (hpb : ∀ w ∈ W, Function.Bijective (planeDeriv p w))
    (hhol : ∀ w ∈ W, ∀ u, planeDeriv p w (I * u) = structureAt X (p w) (planeDeriv p w u))
    (hpc : IsCoveringMap (W.domRestrict p)) {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ U) (hw₀ : w₀ ∈ W)
    (h : q z₀ = p w₀) :
    ∃ R : ℂ → ℂ, R z₀ = w₀ ∧ BijOn R U W ∧ ContinuousOn R U ∧ (∀ z ∈ U, p (R z) = q z) ∧
      IsDilatationOn (fun z => tensorDilatation (pullTensor X q z)) R U := by
  classical
  have := hUs.simplyConnectedSpace
  have := hWs.simplyConnectedSpace
  have := hU.locallyPathConnectedSpace
  have := hW.locallyPathConnectedSpace
  obtain ⟨φ, hφ, hφ0⟩ :=
    hqc.exists_homeomorph_of_simplyConnected hpc ⟨z₀, hz₀⟩ ⟨w₀, hw₀⟩ h
  set R : ℂ → ℂ := fun z => if hz : z ∈ U then (φ ⟨z, hz⟩ : ℂ) else 0 with hRdef
  have hRφ : U.domRestrict R = fun a => (φ a : ℂ) := funext fun a => by
    simp [hRdef, Set.domRestrict_apply]
  have hRc : ContinuousOn R U := continuousOn_iff_continuous_domRestrict.2
    (hRφ ▸ continuous_subtype_val.comp φ.continuous)
  have hm : MapsTo R U W := fun z hz => by simp [hRdef, hz]
  have he : ∀ z ∈ U, p (R z) = q z := fun z hz => by
    simpa [hRdef, hz, Set.domRestrict_apply] using congrFun hφ ⟨z, hz⟩
  refine ⟨R, by simp [hRdef, hz₀, hφ0], ⟨hm, fun a ha b hb hab => ?_, fun w hw => ?_⟩, hRc, he, ?_⟩
  · simp only [hRdef, dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (φ.injective (Subtype.ext hab))
  · exact ⟨(φ.symm ⟨w, hw⟩ : ℂ), (φ.symm ⟨w, hw⟩).2, by simp [hRdef]⟩
  have hRs := contDiffOn_planeLift hU hW hq hp hpb hRc hm he
  refine isDilatationOn_of_tensor (hRs.of_le (by simp)) (fun z hz => pullTensor_sq (hqb z hz))
    hpos (fun z hz h0 => ?_) fun z hz => ?_
  · have hchain : planeDeriv q z = (planeDeriv p (R z)).comp (fderiv ℝ R z) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := mfderiv_comp_apply z ((hp.contMDiffAt (hW.mem_nhds (hm hz))).mdifferentiableAt
        (by simp)) ((hRs.differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds hz)).mdifferentiableAt v
      rw [mfderiv_eq_fderiv] at h1
      unfold planeDeriv
      rw [← Filter.EventuallyEq.mfderiv_eq (f₁ := p ∘ R) (f := q)
        (eventually_of_mem (hU.mem_nhds hz) he)]
      exact h1
    exact one_ne_zero ((hqb z hz).1 (show planeDeriv q z 1 = planeDeriv q z 0 by
      rw [hchain, h0]; simp))
  · have hzW := hm hz
    exact (intertwines_iff_comp ((hp.contMDiffAt (hW.mem_nhds hzW)).mdifferentiableAt (by simp))
      ((hRs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
      (eventually_of_mem (hU.mem_nhds hz) he) (hqb z hz)).1
      fun u => by rw [hhol _ hzW u, he z hz]

/-- **A holomorphic covering is a local diffeomorphism.**  The differential of a covering of a
surface by a simply connected region of the plane, holomorphic for `X`, is bijective when `X`
pulled back by another covering has an injective solution `e` of its dilatation. -/
theorem bijective_planeDeriv_of_covering {X : Surface.ComplexStructure ℂ S} (hU : IsOpen U)
    (hW : IsOpen W) (hUs : IsSimplyConnected U) (hWs : IsSimplyConnected W)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q U)
    (hqb : ∀ z ∈ U, Function.Bijective (planeDeriv q z))
    (hpos : ∀ z ∈ U, 0 < (pullTensor X q z 1).im) (hqc : IsCoveringMap (U.domRestrict q))
    (hqs : ∀ x : S, ∃ z ∈ U, q z = x) {e : ℂ → ℂ} (hei : InjOn e U)
    (hed : IsDilatationOn (fun z => tensorDilatation (pullTensor X q z)) e U)
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p W)
    (hhol : ∀ w ∈ W, ∀ u, planeDeriv p w (I * u) = structureAt X (p w) (planeDeriv p w u))
    (hpc : IsCoveringMap (W.domRestrict p)) {w : ℂ} (hw : w ∈ W) :
    Function.Bijective (planeDeriv p w) := by
  classical
  have := hUs.simplyConnectedSpace
  have := hWs.simplyConnectedSpace
  have := hU.locallyPathConnectedSpace
  have := hW.locallyPathConnectedSpace
  obtain ⟨z, hz, hzw⟩ := hqs (p w)
  obtain ⟨φ, hφ, -⟩ := hpc.exists_homeomorph_of_simplyConnected hqc ⟨w, hw⟩ ⟨z, hz⟩ hzw.symm
  set T : ℂ → ℂ := fun v => if hv : v ∈ W then (φ ⟨v, hv⟩ : ℂ) else 0 with hT
  have hTc : ContinuousOn T W := continuousOn_iff_continuous_domRestrict.2 <|
    (continuous_subtype_val.comp φ.continuous).congr fun a => by
      simp [hT, Set.domRestrict_apply]
  have hTm : MapsTo T W U := fun v hv => by simp [hT, hv]
  have hTe : ∀ v ∈ W, q (T v) = p v := fun v hv => by
    simpa [hT, hv, Set.domRestrict_apply] using congrFun hφ ⟨v, hv⟩
  have hTi : InjOn T W := fun a ha b hb hab => by
    simp only [hT, dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (φ.injective (Subtype.ext hab))
  have hTs := contDiffOn_planeLift hW hU hp hq hqb hTc hTm hTe
  have hTd : ∀ v ∈ W, DifferentiableAt ℝ T v := fun v hv =>
    (hTs.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hv)
  have hchain : ∀ v ∈ W, ∀ u, planeDeriv p v u = planeDeriv q (T v) (fderiv ℝ T v u) := by
    intro v hv u
    have h1 := mfderiv_comp_apply v ((hq.contMDiffAt (hU.mem_nhds (hTm hv))).mdifferentiableAt
      (by simp)) (hTd v hv).mdifferentiableAt u
    rw [mfderiv_eq_fderiv] at h1
    unfold planeDeriv
    rw [← Filter.EventuallyEq.mfderiv_eq (f₁ := q ∘ T) (f := p)
      (eventually_of_mem (hW.mem_nhds hv) hTe)]
    exact h1
  have hcom : ∀ v ∈ W, ∀ u,
      fderiv ℝ T v (I * u) = pullTensor X q (T v) (fderiv ℝ T v u) := fun v hv u =>
    (hqb _ (hTm hv)).1 (by
      rw [planeDeriv_pullTensor (hqb _ (hTm hv)), ← hchain v hv, ← hchain v hv, hTe v hv,
        hhol v hv])
  have hed' : ∀ v ∈ W, DifferentiableAt ℝ e (T v) := fun v hv =>
    hed.differentiableAt hU (hTm hv)
  have hg : DifferentiableOn ℂ (e ∘ T) W := fun v hv => by
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [differentiableAt_complex_iff_differentiableAt_real]
    refine ⟨(hed' v hv).comp v (hTd v hv), ?_⟩
    rw [fderiv_comp v (hed' v hv) (hTd v hv)]
    simp only [ContinuousLinearMap.comp_apply]
    have h := hcom v hv 1
    rw [mul_one] at h
    rw [h, hed.fderiv_tensor (hTm hv) (pullTensor_sq (hqb _ (hTm hv))) (hpos _ (hTm hv)),
      smul_eq_mul]
  have hne := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hW hg
    (fun a ha b hb hab => hTi ha hb (hei (hTm ha) (hTm hb) hab)) hw
  have hTinj : Function.Injective (fderiv ℝ T w) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h := fderiv_comp w (hed' w hw) (hTd w hw)
    rw [((hg.differentiableAt (hW.mem_nhds hw)).fderiv_restrictScalars ℝ)] at h
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h
    simp only [ContinuousLinearMap.comp_apply, hu, map_zero,
      ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul,
      mul_eq_zero] at h2
    exact h2.resolve_right hne
  rw [show (planeDeriv p w : ℂ → ℂ) = planeDeriv q (T w) ∘ fderiv ℝ T w from funext (hchain w hw)]
  exact (hqb _ (hTm hw)).comp
    ⟨hTinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ T w : ℂ →ₗ[ℝ] ℂ)).1 hTinj⟩

end Smooth

/-- A lift between coverings by regions of the plane commutes with two Möbius transformations
preserving the fibres as soon as it does so at one point. -/
theorem lift_moebius_commute {p q : ℂ → S} {R : ℂ → ℂ} {U W : Set ℂ} (hU : IsPreconnected U)
    (hpc : IsCoveringMap (W.domRestrict p)) (hR : ContinuousOn R U) (hm : MapsTo R U W)
    (he : ∀ z ∈ U, p (R z) = q z) {A M : SL(2, ℂ)}
    (hA : ∀ z ∈ U, ∃ w ∈ U, moebiusAtInfinity A z = (w : OnePoint ℂ) ∧ q w = q z)
    (hM : ∀ z ∈ W, ∃ w ∈ W, moebiusAtInfinity M z = (w : OnePoint ℂ) ∧ p w = p z)
    {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ U) (hA₀ : moebiusAtInfinity A z₀ = (w₀ : OnePoint ℂ))
    (h₀ : moebiusAtInfinity M (R z₀) = (R w₀ : OnePoint ℂ)) {z w : ℂ} (hz : z ∈ U)
    (hw : moebiusAtInfinity A z = (w : OnePoint ℂ)) :
    moebiusAtInfinity M (R z) = (R w : OnePoint ℂ) := by
  have := Subtype.preconnectedSpace hU
  choose s hs hsA hsq using hA
  choose t ht htM htp using hM
  have hemb := OnePoint.isOpenEmbedding_coe (X := ℂ) |>.isInducing
  have hsc : Continuous fun a : U => (⟨s a a.2, hs a a.2⟩ : U) := by
    refine Continuous.subtype_mk (hemb.continuous_iff.2 ?_) _
    exact ((continuous_moebiusAtInfinity A).comp (OnePoint.continuous_coe.comp
      continuous_subtype_val)).congr fun a => hsA a a.2
  have htc : Continuous fun a : W => (⟨t a a.2, ht a a.2⟩ : W) := by
    refine Continuous.subtype_mk (hemb.continuous_iff.2 ?_) _
    exact ((continuous_moebiusAtInfinity M).comp (OnePoint.continuous_coe.comp
      continuous_subtype_val)).congr fun a => htM a a.2
  have hFc : Continuous fun a : U => (⟨R a, hm a.2⟩ : W) :=
    (continuousOn_iff_continuous_domRestrict.1 hR).subtype_mk _
  have hs₀ : s z₀ hz₀ = w₀ := OnePoint.coe_injective ((hsA z₀ hz₀).symm.trans hA₀)
  have ht₀ : t (R z₀) (hm hz₀) = R w₀ := OnePoint.coe_injective ((htM _ _).symm.trans h₀)
  have hsw : s z hz = w := OnePoint.coe_injective ((hsA z hz).symm.trans hw)
  have key := congrFun (hpc.eq_of_comp_eq (hFc.comp hsc) (htc.comp hFc) (funext fun a => by
    simp [Set.domRestrict_apply, he _ (hs _ a.2), hsq _ a.2, htp, he _ a.2]) ⟨z₀, hz₀⟩
    (Subtype.ext (by simp [hs₀, ht₀]))) ⟨z, hz⟩
  have key' : R (s z hz) = t (R z) (hm hz) := congrArg Subtype.val key
  rw [htM _ (hm hz), ← key', hsw]

end Kleinian.Uniformisation
