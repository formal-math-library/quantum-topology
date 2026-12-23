/-
Expressions in a map from the strip to a surface and its derivative, read in a chart.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.StripSections
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Chart terms

A function of the point of the strip, the value of a map in a chart and its derivative there, which
vanishes unless the value lies in a compact part of the chart, gives a function on the strip for
every map to the surface.  It is continuous up to the edges where the map is smooth.  For a one-form
`A dx` of the chart this gives the two components of its pullback and their curl.

## Main definitions

* `BorderedFloer.Isotopy.chartTerm`: the function on the strip.

## Main results

* `BorderedFloer.Isotopy.continuousWithinAt_chartTerm`: continuity.
* `BorderedFloer.Isotopy.curl_chartTerm`: the curl of a pullback.
-/

open scoped Topology Manifold ContDiff
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

theorem uniqueDiffOn_planeStrip : UniqueDiffOn ℝ planeStrip := by
  refine uniqueDiffOn_convex convex_planeStrip ⟨1 / 2, mem_interior_iff_mem_nhds.2 ?_⟩
  exact mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
    (show (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 by norm_num)) (preimage_mono Ioo_subset_Icc_self)

/-- The open strip consists of inner points. -/
theorem planeStrip_mem_nhds {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) : planeStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz)
    (preimage_mono Ioo_subset_Icc_self)

variable {S : Type*} [TopologicalSpace S] (φ : OpenPartialHomeomorph S ℂ)
  (Θ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ)

open scoped Classical in
/-- The value of `Θ` at a point, the value of a map there in a chart and its derivative within the
strip, and zero off the chart. -/
def chartTerm (f : ℂ → S) (z : ℂ) : ℝ :=
  if f z ∈ φ.source then Θ (z, φ (f z), fderivWithin ℝ (φ ∘ f) planeStrip z) else 0

variable {φ Θ} {f g : ℂ → S} {z : ℂ}

/-- Only the germ of the map matters. -/
theorem chartTerm_congr (hz : z ∈ planeStrip) (h : f =ᶠ[𝓝[planeStrip] z] g) :
    chartTerm φ Θ f z = chartTerm φ Θ g z := by
  have h0 := h.self_of_nhdsWithin hz
  have h1 : φ ∘ f =ᶠ[𝓝[planeStrip] z] φ ∘ g := h.fun_comp φ
  rw [chartTerm, chartTerm, h0, h1.fderivWithin_eq (congrArg φ h0)]

/-- Off the chart the term vanishes near the point. -/
theorem chartTerm_eventually_eq_zero [T2Space S] {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ φ.target) (h0 : ∀ z, ∀ y ∉ K, ∀ L, Θ (z, y, L) = 0) {s : Set ℂ}
    (hf : ContinuousWithinAt f s z) (hfz : f z ∉ φ.source) :
    ∀ᶠ w in 𝓝[s] z, chartTerm φ Θ f w = 0 := by
  have hc : IsClosed (φ.symm '' K) :=
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
  have h1 : f z ∉ φ.symm '' K := by
    rintro ⟨y, hy, h⟩
    exact hfz (h ▸ φ.map_target (hKt hy))
  filter_upwards [hf.eventually (hc.isOpen_compl.mem_nhds h1)] with w hw
  rw [chartTerm]
  split_ifs with hs
  · exact h0 _ _ (fun hy => hw ⟨_, hy, φ.left_inv hs⟩) _
  · rfl

variable [ChartedSpace ℂ S]

/-- In a chart a smooth map is smooth. -/
theorem contDiffWithinAt_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {s : Set ℂ}
    (hf : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s z) (hz : f z ∈ φ.source) :
    ContDiffWithinAt ℝ ∞ (φ ∘ f) s z :=
  contMDiffWithinAt_iff_contDiffWithinAt.1
    ((contMDiffAt_of_mem_maximalAtlas hφ hz).comp_contMDiffWithinAt z hf)

/-- **Chart terms are continuous** where the map is continuous, and smooth if its value lies in the
chart. -/
theorem continuousWithinAt_chartTerm [T2Space S]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hΘ : Continuous Θ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ φ.target) (h0 : ∀ z, ∀ y ∉ K, ∀ L, Θ (z, y, L) = 0)
    (hz : z ∈ planeStrip) (hf : ContinuousWithinAt f planeStrip z)
    (hfs : f z ∈ φ.source → ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f planeStrip z) :
    ContinuousWithinAt (chartTerm φ Θ f) planeStrip z := by
  by_cases hfz : f z ∈ φ.source
  · have hχ := contDiffWithinAt_chart hφ (hfs hfz) hfz
    have hd := hχ.fderivWithin_right uniqueDiffOn_planeStrip (m := 0) (by simp) hz
    have h1 : ContinuousWithinAt
        (fun w => Θ (w, φ (f w), fderivWithin ℝ (φ ∘ f) planeStrip w)) planeStrip z :=
      hΘ.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_id.prodMk (hχ.continuousWithinAt.prodMk hd.continuousWithinAt))
    refine h1.congr_of_eventuallyEq ?_ (if_pos hfz)
    filter_upwards [hf.eventually (φ.open_source.mem_nhds hfz)] with w hw
    exact if_pos hw
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (chartTerm_eventually_eq_zero hK hKt h0 hf hfz) (if_neg hfz)

/-- **The curl of the pullback** of the form `A dx` of a chart, where `A` may depend on the point of
the strip. -/
theorem curl_chartTerm [T2Space S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {A : ℂ × ℂ → ℝ}
    (hA : ContDiff ℝ 1 A) {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ φ.target)
    (h0 : ∀ z, ∀ y ∉ K, A (z, y) = 0) (hz : z.re ∈ Ioo (0 : ℝ) 1) (hf : ContinuousAt f z)
    (hfs : f z ∈ φ.source → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) :
    let P := chartTerm φ (fun q => A (q.1, q.2.1) * (q.2.2 1).re) f
    let Q := chartTerm φ (fun q => A (q.1, q.2.1) * (q.2.2 Complex.I).re) f
    DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z ∧
      fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I =
        chartTerm φ (fun q => fderiv ℝ A (q.1, q.2.1) (1, q.2.2 1) * (q.2.2 Complex.I).re -
          fderiv ℝ A (q.1, q.2.1) (Complex.I, q.2.2 Complex.I) * (q.2.2 1).re) f z := by
  intro P Q
  by_cases hfz : f z ∈ φ.source
  swap
  · have h0' : ∀ {B : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ}, (∀ z, ∀ y ∉ K, ∀ L, B (z, y, L) = 0) →
        chartTerm φ B f =ᶠ[𝓝 z] fun _ => 0 := fun {B} hB => by
      have := chartTerm_eventually_eq_zero (s := univ) hK hKt hB
        (continuousWithinAt_univ f z |>.2 hf) hfz
      rwa [nhdsWithin_univ] at this
    have hP : P =ᶠ[𝓝 z] fun _ => 0 := h0' fun z y hy L => by simp [h0 z y hy]
    have hQ : Q =ᶠ[𝓝 z] fun _ => 0 := h0' fun z y hy L => by simp [h0 z y hy]
    refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hP,
      (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hQ, ?_⟩
    rw [hP.fderiv_eq, hQ.fderiv_eq, chartTerm, if_neg hfz]
    simp
  set χ : ℂ → ℂ := φ ∘ f with hχd
  have hχ : ContDiffAt ℝ ∞ χ z := contDiffWithinAt_univ.1
    (contDiffWithinAt_chart hφ (contMDiffWithinAt_univ.2 (hfs hfz)) hfz)
  have hχ2 : ContDiffAt ℝ 2 χ z := hχ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  set L := fderiv ℝ χ z
  have hL : HasFDerivAt χ L z := (hχ.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) z) z :=
    ((hχ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ χ) z 1 Complex.I = fderiv ℝ (fderiv ℝ χ) z Complex.I 1 :=
    hχ2.isSymmSndFDerivAt (by simp) 1 Complex.I
  have ha : HasFDerivAt (fun w => A (w, χ w))
      ((fderiv ℝ A (z, χ z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod L)) z :=
    (hA.differentiable one_ne_zero (z, χ z)).hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hL)
  have hev : ∀ᶠ w in 𝓝 z, f w ∈ φ.source ∧ fderivWithin ℝ (φ ∘ f) planeStrip w = fderiv ℝ χ w := by
    filter_upwards [hf.eventually (φ.open_source.mem_nhds hfz),
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw hwi
    exact ⟨hw, fderivWithin_of_mem_nhds (planeStrip_mem_nhds hwi)⟩
  have hterm : ∀ v : ℂ, ∃ D : ℂ →L[ℝ] ℝ,
      HasFDerivAt (chartTerm φ (fun q => A (q.1, q.2.1) * (q.2.2 v).re) f) D z ∧ ∀ a : ℂ,
        D a = A (z, χ z) * (fderiv ℝ (fderiv ℝ χ) z a v).re +
          fderiv ℝ A (z, χ z) (a, L a) * (L v).re := by
    intro v
    have h1 : HasFDerivAt (fun w => (fderiv ℝ χ w v).re)
        (Complex.reCLM.comp ((fderiv ℝ (fderiv ℝ χ) z).flip v)) z := by
      exact (Complex.reCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const v z))).congr_fderiv
        (ContinuousLinearMap.ext fun a => by simp)
    refine ⟨_, (ha.mul h1).congr_of_eventuallyEq ?_, fun a => ?_⟩
    · filter_upwards [hev] with w hw
      rw [chartTerm, if_pos hw.1, hw.2]
      rfl
    · simp
      ring
  obtain ⟨DP, hP, hDP⟩ := hterm 1
  obtain ⟨DQ, hQ, hDQ⟩ := hterm Complex.I
  refine ⟨hP.differentiableAt, hQ.differentiableAt, ?_⟩
  rw [hP.fderiv, hQ.fderiv, hDP, hDQ, chartTerm, if_pos hfz, hev.self_of_nhds.2, hsym]
  show _ = fderiv ℝ A (z, χ z) (1, L 1) * (L Complex.I).re -
    fderiv ℝ A (z, χ z) (Complex.I, L Complex.I) * (L 1).re
  ring

end BorderedFloer.Isotopy
