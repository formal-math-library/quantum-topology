/-
The structures on the disc of a cell, read in the charts of the surface.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Canon.Lemmas.FurtherProofs.BorderedCells.Bend
import Canon.Lemmas.FurtherProofs.BorderedCells.CellMap

/-!
# The structures on the disc in charts

In a chart of the surface a parametrisation of the disc of a cell is a holomorphic function, and the
structures pulled back are conjugate to their coefficients in the chart by its derivative.  So they
are smooth, and superharmonic functions of the chart give superharmonic functions of the disc.

## Main results

* `FurtherProofs.BorderedCells.discStructure_eq`: the structures in a chart.
* `FurtherProofs.BorderedCells.contDiffOn_discStructure`: they are smooth.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients BorderedFloer
  BorderedFloer.Strips FloerTheory.BorderedNice
open BorderedFloer.CurveBootstrap (area)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ) {J : H.StructureFamily} {V : Set H.Surface}
include hΦ

/-- The part of the open disc over a chart is open. -/
theorem isOpen_disc_inter_preimage {O : Set H.Surface} (hO : IsOpen O) :
    IsOpen (ball (0 : ℂ) 1 ∩ Φ ⁻¹' O) :=
  (hΦ.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hO

/-- A parametrisation read in a chart is holomorphic. -/
theorem differentiableOn_chart_comp (x₀ : H.Surface) :
    DifferentiableOn ℂ (fun z => extChartAt 𝓘(ℝ, ℂ) x₀ (Φ z))
      (ball 0 1 ∩ Φ ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₀).source) := by
  have h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => chartAt ℂ x₀ (Φ z))
      (ball 0 1 ∩ Φ ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₀).source) :=
    (mdifferentiableOn_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀)).comp
      (hΦ.holomorphic.mono inter_subset_left) fun z hz => by simpa using hz.2
  exact mdifferentiableOn_iff_differentiableOn.1 h

/-- **The structures in a chart** are conjugate to the coefficients by the derivative. -/
theorem discStructure_eq (J : H.StructureFamily) (x₀ : H.Surface) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hzx : Φ z ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source) (r : ℝ) :
    let h : ℂ → ℂ := fun w => extChartAt 𝓘(ℝ, ℂ) x₀ (Φ w)
    deriv h z ≠ 0 ∧ discStructure Φ J r z = (ContinuousLinearMap.mul ℝ ℂ (deriv h z)⁻¹).comp
      ((coefficients J x₀ (r, h z)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h z))) := by
  intro h
  have hd := mfderiv_param_ne_zero hΦ hz
  obtain ⟨c, hc, hcv, hJ⟩ := exists_apply_eq_coefficients x₀ hzx
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  have hder : deriv h z = c * d := by
    have hh := (differentiableOn_chart_comp hΦ x₀).differentiableAt
      ((isOpen_disc_inter_preimage hΦ (isOpen_extChartAt_source x₀)).mem_nhds ⟨hz, hzx⟩)
    have h1 : HasFDerivAt h ((fderiv ℂ h z).restrictScalars ℝ) z :=
      hh.hasFDerivAt.restrictScalars ℝ
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) (Φ z) :=
      (contMDiffAt_extChartAt' (n := ∞)
        (by rwa [extChartAt_source] at hzx)).mdifferentiableAt (by simp)
    have h3 := (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      hΦ.holomorphic).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    have h4 : (fderiv ℂ h z).restrictScalars ℝ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) (Φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z) := by
      rw [← h1.fderiv, ← mfderiv_eq_fderiv]
      exact mfderiv_comp z h2 h3
    rw [← fderiv_apply_one_eq_deriv]
    exact (DFunLike.congr_fun h4 (1 : ℂ)).trans (hcv d)
  refine ⟨by rw [hder]; exact mul_ne_zero hc hd, ContinuousLinearMap.ext fun v => ?_⟩
  rw [hder]
  have e : discStructure Φ J r z v = d⁻¹ * (show ℂ from J r (Φ z) (d * v)) := rfl
  rw [e, hJ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_inv, mul_assoc]
  exact mul_left_comm _ _ _

/-- **The structures are smooth.** -/
theorem contDiffOn_discStructure
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => discStructure Φ J q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ ball 0 1) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  rintro ⟨r₀, z₀⟩ ⟨hr₀, hz₀⟩
  set x₀ := Φ z₀
  set h : ℂ → ℂ := fun w => extChartAt 𝓘(ℝ, ℂ) x₀ (Φ w)
  set O := ball (0 : ℂ) 1 ∩ Φ ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₀).source
  have hO : IsOpen O := isOpen_disc_inter_preimage hΦ (isOpen_extChartAt_source x₀)
  have hzO : z₀ ∈ O := ⟨hz₀, mem_extChartAt_source x₀⟩
  have hh : DifferentiableOn ℂ h O := differentiableOn_chart_comp hΦ x₀
  have hs : ContDiffOn ℝ ∞ h O := (hh.contDiffOn hO).restrict_scalars ℝ
  have hs' : ContDiffOn ℝ ∞ (deriv h) O := ((hh.deriv hO).contDiffOn hO).restrict_scalars ℝ
  have hne : ∀ z ∈ O, deriv h z ≠ 0 := fun z hz => (discStructure_eq hΦ J x₀ hz.1 hz.2 0).1
  have hmul : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g O →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => ContinuousLinearMap.mul ℝ ℂ (g q.2)) (Icc (0 : ℝ) 1 ×ˢ O) :=
    fun hg => (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
      (hg.comp contDiffOn_snd fun q hq => hq.2)
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => coefficients J x₀ (q.1, h q.2))
      (Icc (0 : ℝ) 1 ×ˢ O) :=
    (contDiffOn_coefficients hJ.1.2 x₀).comp
      (contDiffOn_fst.prodMk (hs.comp contDiffOn_snd fun q hq => hq.2)) fun q hq =>
        ⟨hq.1, (extChartAt 𝓘(ℝ, ℂ) x₀).map_source hq.2.2⟩
  have hall := ((hmul (hs'.inv hne)).clm_comp (hc.clm_comp (hmul hs'))).congr
    fun q hq => (discStructure_eq hΦ J x₀ hq.2.1 hq.2.2 q.1).2
  refine (hall (r₀, z₀) ⟨hr₀, hzO⟩).mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO))

/-- **The curl on the disc** of a function read in a chart is that in the chart up to a positive
factor. -/
theorem curl_discStructure
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (x₀ : H.Surface)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzx : Φ z ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) {G : ℂ → ℝ} (hG : ContDiffAt ℝ 2 G (extChartAt 𝓘(ℝ, ℂ) x₀ (Φ z))) :
    let h : ℂ → ℂ := fun w => extChartAt 𝓘(ℝ, ℂ) x₀ (Φ w)
    curl (fun y => (fderiv ℝ (fun y => G (h y)) y).comp (discStructure Φ J r y)) z =
      ‖deriv h z‖ ^ 2 *
        curl (fun ζ => (fderiv ℝ G ζ).comp (coefficients J x₀ (r, ζ))) (h z) := by
  intro h
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set O := ball (0 : ℂ) 1 ∩ Φ ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₀).source
  have hO : IsOpen O := isOpen_disc_inter_preimage hΦ (isOpen_extChartAt_source x₀)
  have hzO : z ∈ O := ⟨hz, hzx⟩
  have hh : DifferentiableOn ℂ h O := differentiableOn_chart_comp hΦ x₀
  have hη : DifferentiableAt ℝ (fun ζ => (fderiv ℝ G ζ).comp (coefficients J x₀ (r, ζ))) (h z) := by
    have hT := (isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x₀).mem_nhds
      ((extChartAt 𝓘(ℝ, ℂ) x₀).map_source hzx)
    have h1 : ContDiffAt ℝ ∞ (fun ζ => coefficients J x₀ (r, ζ)) (h z) :=
      ((contDiffOn_coefficients hJ.1.2 x₀).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun ζ hζ => ⟨hr, hζ⟩).contDiffAt hT
    exact ((hG.fderiv_right (m := 1) (by norm_num)).clm_comp
      (h1.of_le (by exact_mod_cast le_top))).differentiableAt one_ne_zero
  rw [← curl_pullback hO hzO hh hη]
  have hev : (fun y => (fderiv ℝ (fun y => G (h y)) y).comp (discStructure Φ J r y)) =ᶠ[𝓝 z]
      fun y => ((fderiv ℝ G (h y)).comp (coefficients J x₀ (r, h y))).comp
        (ContinuousLinearMap.mul ℝ ℂ (deriv h y)) := by
    have hG1 : ∀ᶠ ζ in 𝓝 (h z), DifferentiableAt ℝ G ζ :=
      (hG.eventually (by simp)).mono fun ζ hζ => hζ.differentiableAt (by simp)
    filter_upwards [hO.mem_nhds hzO,
      (hh.continuousOn.continuousAt (hO.mem_nhds hzO)).eventually hG1] with y hy hGy
    obtain ⟨hne, he⟩ := discStructure_eq hΦ J x₀ hy.1 hy.2 r
    have h1 : HasFDerivAt h ((ContinuousLinearMap.mul ℝ ℂ) (deriv h y)) y := by
      refine ((hh.differentiableAt (hO.mem_nhds hy)).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).congr_fderiv ?_
      ext v
      simp [mul_comm]
    have h2 : fderiv ℝ (fun y => G (h y)) y =
        (fderiv ℝ G (h y)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h y)) :=
      (hGy.hasFDerivAt.comp y h1).fderiv
    rw [h2, he]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    rw [mul_inv_cancel_left₀ hne]
  rw [curl, curl, hev.fderiv_eq]

end FurtherProofs.BorderedCells
