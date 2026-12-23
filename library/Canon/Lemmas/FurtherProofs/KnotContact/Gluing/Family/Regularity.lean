/-
Families of curves near a map depend differentiably on the parameters and on the point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CurveFamilies
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.ContinuousInverse
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmoothZero
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Regularity of families of curves

The sections along a map that are holomorphic after a motion depend continuously on a parameter with
their differentials, since holomorphic curves do.  If moreover their values at each point are
continuously differentiable in the parameter, they are so in both variables.

## Main results

* `KnotContact.Gluing.contDiffOn_family`
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve)

/-- A map with continuous partial derivatives is continuously differentiable. -/
theorem contDiffOn_one_of_partial {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ → E₂ → F} {f₁ : E₁ → E₂ → E₁ →L[ℝ] F} {f₂ : E₁ → E₂ → E₂ →L[ℝ] F} {B : Set E₁}
    {D : Set E₂} (hB : IsOpen B) (hD : IsOpen D)
    (h₁ : ∀ x ∈ B, ∀ z ∈ D, HasFDerivAt (fun x => f x z) (f₁ x z) x)
    (h₂ : ∀ x ∈ B, ∀ z ∈ D, HasFDerivAt (f x) (f₂ x z) z)
    (hc₁ : ContinuousOn (fun a : E₁ × E₂ => f₁ a.1 a.2) (B ×ˢ D))
    (hc₂ : ContinuousOn (fun a : E₁ × E₂ => f₂ a.1 a.2) (B ×ˢ D)) :
    ContDiffOn ℝ 1 (fun a : E₁ × E₂ => f a.1 a.2) (B ×ˢ D) := by
  refine contDiffOn_one_of_hasStrictFDerivAt (hB.prod hD) fun a ha => ?_
  have hn := (hB.prod hD).mem_nhds ha
  exact ⟨_, hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := f₁) (f₂ := f₂)
    (Filter.eventually_of_mem hn fun b hb => h₁ _ hb.1 _ hb.2)
    (Filter.eventually_of_mem hn fun b hb => h₂ _ hb.1 _ hb.2) (hc₁.continuousAt hn)
    (hc₂.continuousAt hn)⟩

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {T : Target}

/-- The differentials of a family of sections along a map are continuous if those of their maps are
so. -/
theorem continuousOn_fderiv_of_nearby {Y : Type*} [TopologicalSpace Y]
    {J : Phase → Phase →L[ℝ] Phase} (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {D : Set ℂ} (hD : IsOpen D) {u : ℂ → Phase}
    (hu : ContDiffOn ℝ ∞ u D) (hu0 : ∀ z ∈ D, (u z).2 ≠ 0)
    {B : Set Y} {v : Y → ℂ → Vec} (hvs : ∀ y ∈ B, DifferentiableOn ℝ (v y) D)
    (hvc : ContinuousOn (fun a : Y × ℂ => v a.1 a.2) (B ×ˢ D))
    (hvn : ∀ y ∈ B, ∀ z ∈ D, (u z + complexFrame J (u z) (v y z)).2 ≠ 0 ∧
      (fderiv ℝ (nearby N J (u z)) (v y z)).IsInvertible)
    {w' : Y × ℂ → ℂ →L[ℝ] Phase} (hw' : ContinuousOn w' (B ×ˢ D))
    (h : ∀ y ∈ B, ∀ z ∈ D, HasFDerivAt (fun z => nearby N J (u z) (v y z)) (w' (y, z)) z) :
    ContinuousOn (fun a : Y × ℂ => fderiv ℝ (v a.1) a.2) (B ×ˢ D) := by
  set G : Phase × Vec → Phase := fun a => nearby N J a.1 a.2 with hG
  have hGs : ∀ a ∈ B ×ˢ D, ContDiffAt ℝ ∞ G (u a.2, v a.1 a.2) := fun a ha =>
    contDiffAt_nearby hN hJ (hu0 _ ha.2) (hvn _ ha.1 _ ha.2).1
  have hpc : ContinuousOn (fun a : Y × ℂ => (u a.2, v a.1 a.2)) (B ×ˢ D) :=
    (hu.continuousOn.comp continuousOn_snd fun a ha => ha.2).prodMk hvc
  have hG' : ContinuousOn (fun a : Y × ℂ => fderiv ℝ G (u a.2, v a.1 a.2)) (B ×ˢ D) := fun a ha =>
    ContinuousAt.comp_continuousWithinAt (f := fun a : Y × ℂ => (u a.2, v a.1 a.2))
      ((hGs a ha).fderiv_right (m := 0) (by simp)).continuousAt (hpc a ha)
  have hu' : ContinuousOn (fun a : Y × ℂ => fderiv ℝ u a.2) (B ×ˢ D) :=
    (hu.continuousOn_fderiv_of_isOpen hD (by simp)).comp continuousOn_snd fun a ha => ha.2
  have hA : ∀ a ∈ B ×ˢ D, (fderiv ℝ G (u a.2, v a.1 a.2)).comp (.inr ℝ Phase Vec) =
      fderiv ℝ (nearby N J (u a.2)) (v a.1 a.2) := fun a ha => by
    ext1 b
    simp [hG, fderiv_nearby_apply hN hJ (hu0 _ ha.2) (hvn _ ha.1 _ ha.2).1]
  have hAi : ContinuousOn (fun a : Y × ℂ => (fderiv ℝ (nearby N J (u a.2)) (v a.1 a.2)).inverse)
      (B ×ˢ D) := fun a ha =>
    ContinuousAt.comp_continuousWithinAt
      (f := fun a : Y × ℂ => fderiv ℝ (nearby N J (u a.2)) (v a.1 a.2))
      ((hvn _ ha.1 _ ha.2).2.contDiffAt_map_inverse (n := 1)).continuousAt
      (((hG'.clm_comp continuousOn_const).congr fun a ha => (hA a ha).symm) a ha)
  refine (hAi.clm_comp (hw'.sub (hG'.clm_comp
    ((ContinuousOn.clm_comp (continuousOn_const (c := .inl ℝ Phase Vec)) hu'))))).congr
      fun a ha => ?_
  have h1 := (hGs a ha).differentiableAt (by simp) |>.hasFDerivAt
  have h2 := ((hvs _ ha.1).differentiableAt (hD.mem_nhds ha.2)).hasFDerivAt
  have h3 := ((hu.differentiableOn (by simp)).differentiableAt (hD.mem_nhds ha.2)).hasFDerivAt
  have h4 := (h _ ha.1 _ ha.2).unique (HasFDerivAt.comp (g := G) (f := fun z => (u z, v a.1 z)) a.2
    h1 (h3.prodMk h2))
  ext1 ζ
  have h5 : (w' a - (fderiv ℝ G (u a.2, v a.1 a.2)).comp
      ((ContinuousLinearMap.inl ℝ Phase Vec).comp (fderiv ℝ u a.2))) ζ =
      fderiv ℝ (nearby N J (u a.2)) (v a.1 a.2) (fderiv ℝ (v a.1) a.2 ζ) := by
    rw [show w' a = _ from h4, ← hA a ha]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_sub, Prod.mk_sub_mk,
      sub_self, sub_zero]
  exact ((congrArg _ h5).trans ((hvn _ ha.1 _ ha.2).2.inverse_apply_self _)).symm

/-- **Families of sections** that give holomorphic curves after a motion, and whose values are
continuously differentiable in the parameter, are continuously differentiable. -/
theorem contDiffOn_family {U Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hT : T ∈ 𝒯) {u : ℂ → Phase}
    (hu : ContDiffOn ℝ ∞ u {z | 0 < z.im}) (hu0 : ∀ z, 0 < z.im → (u z).2 ≠ 0)
    {m : Motion U} {Z : Finset ℝ} (hm : m.IsMotion Z) {ψ : (U → ℝ) → ℂ → ℂ}
    (hψ : ∀ q, m.IsSmall q → ContDiffOn ℝ ∞ (ψ q) upperHalf ∧
      MapsTo (ψ q) upperHalf upperHalf ∧ (∀ z ∈ upperHalf, ψ q (m.map q z) = z) ∧
        (∀ z ∈ upperHalf, m.map q (ψ q z) = z) ∧ ∀ s : ℝ, (ψ q s).im = 0)
    {B : Set Y} (hB : IsOpen B) {η : Y → W} (hη : ContDiffOn ℝ 1 η B) {q : Y → U → ℝ}
    (hq : ContinuousOn q B) (hqs : ∀ y ∈ B, m.IsSmall (q y)) {E : ℂ → W →L[ℝ] Vec}
    (hE : ContinuousOn E {z | 0 < z.im}) {v : Y → ℂ → Vec}
    (hv : ∀ y ∈ B, ∀ z, 0 < z.im → v y z = E z (η y))
    (hvs : ∀ y ∈ B, ContDiffOn ℝ ∞ (v y) {z | 0 < z.im})
    (hvn : ∀ y ∈ B, ∀ z, 0 < z.im → (u z + complexFrame T.acs (u z) (v y z)).2 ≠ 0 ∧
      (fderiv ℝ (nearby N T.acs (u z)) (v y z)).IsInvertible)
    (hc : ∀ y ∈ B, IsCurve T.acs L upperHalf {z | 0 < z.im}
      fun z => nearby N T.acs (u (ψ (q y) z)) (v y (ψ (q y) z))) :
    ContDiffOn ℝ 1 (fun a : Y × ℂ => v a.1 a.2) (B ×ˢ {z | 0 < z.im}) := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHu : {z : ℂ | 0 < z.im} ⊆ upperHalf := fun z (hz : 0 < z.im) => hz.le
  have hHn : ∀ z : ℂ, 0 < z.im → upperHalf ∈ 𝓝 z := fun z hz =>
    mem_of_superset (hH.mem_nhds hz) hHu
  have hJ := h𝒯.contDiffOn_acs T hT
  -- the motions preserve the inner points
  have hre {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
  have hφH (q) (hq : m.IsSmall q) {z : ℂ} (hz : 0 < z.im) : 0 < (m.map q z).im := by
    refine lt_of_le_of_ne ((hm.bijOn q hq).mapsTo (hHu hz)) fun h => hz.ne' ?_
    have h2 := (hψ q hq).2.2.2.2 (m.map q z).re
    rwa [← hre h.symm, (hψ q hq).2.2.1 z (hHu hz)] at h2
  have hψH (q) (hq : m.IsSmall q) {z : ℂ} (hz : 0 < z.im) : 0 < (ψ q z).im := by
    refine lt_of_le_of_ne ((hψ q hq).2.1 (hHu hz)) fun h => hz.ne' ?_
    have h2 := hm.im_eq_zero q hq (ψ q z).re
    rwa [← hre h.symm, (hψ q hq).2.2.2.1 z (hHu hz)] at h2
  -- continuity
  have hvc : ContinuousOn (fun a : Y × ℂ => v a.1 a.2) (B ×ˢ {z | 0 < z.im}) :=
    ((hE.comp continuousOn_snd fun a ha => ha.2).clm_apply
      (hη.continuousOn.comp continuousOn_fst fun a ha => ha.1)).congr fun a ha => hv _ ha.1 _ ha.2
  have hqc : ContinuousOn (fun a : Y × ℂ => (q a.1, a.2)) (B ×ˢ {z | 0 < z.im}) :=
    (hq.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd
  have hqm : MapsTo (fun a : Y × ℂ => (q a.1, a.2)) (B ×ˢ {z | 0 < z.im})
      ({q | m.IsSmall q} ×ˢ upperHalf) := fun a ha => ⟨hqs _ ha.1, hHu ha.2⟩
  have hψc : ContinuousOn (fun a : Y × ℂ => ψ (q a.1) a.2) (B ×ˢ {z | 0 < z.im}) :=
    (hm.continuousOn_inverse fun q hq => ⟨(hψ q hq).2.1, (hψ q hq).2.2.1, (hψ q hq).2.2.2.1⟩).comp
      hqc hqm
  -- the curves and their differentials
  have hwc : ContinuousOn (fun a : Y × ℂ => nearby N T.acs (u a.2) (v a.1 a.2))
      (B ×ˢ {z | 0 < z.im}) := fun a ha =>
    ContinuousAt.comp_continuousWithinAt (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2)
      (f := fun a : Y × ℂ => (u a.2, v a.1 a.2))
      (contDiffAt_nearby hN hJ (hu0 _ ha.2) (hvn _ ha.1 _ ha.2).1).continuousAt
      (((hu.continuousOn.comp continuousOn_snd fun a ha => ha.2).prodMk hvc) a ha)
  have hWc : ContinuousOn (fun a : Y × ℂ => nearby N T.acs (u (ψ (q a.1) a.2))
      (v a.1 (ψ (q a.1) a.2))) (B ×ˢ ({z | 0 < z.im} ∩ upperHalf)) := by
    rw [inter_eq_left.2 hHu]
    exact ContinuousOn.comp (g := fun a : Y × ℂ => nearby N T.acs (u a.2) (v a.1 a.2))
      (f := fun a : Y × ℂ => (a.1, ψ (q a.1) a.2)) hwc (continuousOn_fst.prodMk hψc)
      fun a ha => ⟨ha.1, hψH _ (hqs _ ha.1) ha.2⟩
  have hWd := h𝒯.continuousOn_fderivWithin_family hL (Or.inr rfl) hT hc hWc
  rw [inter_eq_left.2 hHu] at hWd
  have hφc : ContinuousOn (fun a : Y × ℂ => m.map (q a.1) a.2) (B ×ˢ {z | 0 < z.im}) :=
    hm.continuousOn_map.comp hqc hqm
  have hφd : ContinuousOn (fun a : Y × ℂ => fderivWithin ℝ (m.map (q a.1)) upperHalf a.2)
      (B ×ˢ {z | 0 < z.im}) := hm.continuousOn_fderivWithin.comp hqc hqm
  have hvd := continuousOn_fderiv_of_nearby hN hJ hH hu hu0
    (fun y hy => (hvs y hy).differentiableOn (by simp)) hvc hvn ((ContinuousOn.comp
      (g := fun a : Y × ℂ => fderivWithin ℝ (fun z => nearby N T.acs (u (ψ (q a.1) z))
        (v a.1 (ψ (q a.1) z))) upperHalf a.2) (f := fun a : Y × ℂ => (a.1, m.map (q a.1) a.2)) hWd
          (continuousOn_fst.prodMk hφc) fun a ha => ⟨ha.1, hφH _ (hqs _ ha.1) ha.2⟩).clm_comp hφd)
    fun y hy z hz => by
      have hφz := hφH _ (hqs y hy) hz
      have h1 := (((hc y hy).contDiffOn.differentiableOn (by simp)) (m.map (q y) z)
        ⟨hφz, hHu hφz⟩).differentiableAt (inter_mem (hH.mem_nhds hφz) (hHn _ hφz))
      have h2 := ((hm.contDiffOn _ (hqs y hy)).differentiableOn (by simp)) z (hHu hz)
      refine ((h1.differentiableWithinAt.hasFDerivWithinAt.comp z h2.hasFDerivWithinAt
        (hm.bijOn _ (hqs y hy)).mapsTo).hasFDerivAt (hHn z hz)).congr_of_eventuallyEq ?_
      filter_upwards [hHn z hz] with z' hz'
      simp only [Function.comp_apply, (hψ _ (hqs y hy)).2.2.1 z' hz']
  refine contDiffOn_one_of_partial hB hH (f₁ := fun y z => (E z).comp (fderiv ℝ η y))
    (f₂ := fun y z => fderiv ℝ (v y) z) (fun y hy z hz => ?_) (fun y hy z hz => ?_) ?_ hvd
  · exact ((E z).hasFDerivAt.comp y ((hη.differentiableOn one_ne_zero).differentiableAt
      (hB.mem_nhds hy)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hB.mem_nhds hy) fun y hy => hv y hy z hz)
  · exact (((hvs y hy).differentiableOn (by simp)).differentiableAt (hH.mem_nhds hz)).hasFDerivAt
  · exact (hE.comp continuousOn_snd fun a ha => ha.2).clm_comp
      ((hη.continuousOn_fderiv_of_isOpen hB le_rfl).comp continuousOn_fst fun a ha => ha.1)

end KnotContact.Gluing
