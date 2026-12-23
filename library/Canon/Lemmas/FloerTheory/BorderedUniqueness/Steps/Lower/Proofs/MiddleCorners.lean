/-
Lemmas only: the quarters of the regions of a wave and a band sum.
-/
import Canon.Lemmas.FloerApplications.Based.BP.CrossingMeasure
import Canon.Lemmas.FloerApplications.Based.BP.FingerMeasures
import Canon.Lemmas.FloerApplications.Based.BP.PairCharts
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleRegions
import Canon.Lemmas.FloerAnalysis.HS.LensClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides

/-!
# The corners in the middle of a slide

For a small wave and a band sum every crossing of the band `k` is a corner of the same regions,
one quarter each: the lenses of `k` and, in the band `j`, the region that goes round.  A function
constant on the regions that vanishes at the basepoints is the combination of these regions, so
its alternating sum at a crossing is that of the values there.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.middleRegion_measures`: the quarters at the crossings.
* `FloerTheory.BorderedUniqueness.Lower.eq_sum_middleRegion`: the combination.
* `FloerTheory.BorderedUniqueness.Lower.alternatingSum_middle_eq`: its jumps at the crossings.
-/

open Set Function Filter Topology Manifold HeegaardFloer Manifold3 FloerAnalysis AlgebraicTopology
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve IsPositiveAt)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **A quarter at a zero of a wave** in positive band coordinates, on the side `σ₁` of the wave
and `σ₂` of the core. -/
theorem isCornerQuarter_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0) {τ : ℝ} (hτ : 0 < τ) {θ : ℝ}
    (hθ : θ = 0 ∨ θ = π) {σ₁ σ₂ e : ℝ} (h1 : σ₁ = 1 ∨ σ₁ = -1) (h2 : σ₂ = 1 ∨ σ₂ = -1)
    (he : e = -(σ₁ * σ₂ * Real.cos θ)) {A B R : Set S}
    (hnear : ∀ᶠ q in 𝓝 ((θ, 0) : ℝ × ℝ), (G q ∈ A ↔ q.2 = τ * Real.sin q.1) ∧
      (G q ∈ B ↔ q.2 = 0) ∧ (G q ∈ R ↔ σ₁ * (q.2 - τ * Real.sin q.1) < 0 ∧ 0 < σ₂ * q.2)) :
    HS.IsCornerQuarter A B R (G (θ, 0)) (if e = 1 then 0 else 3) := by
  have he' : e = 1 ∨ e = -1 := by
    rcases hθ with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [he]
  set L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap with hL
  set φ : ℂ → S := G ∘ L with hφdef
  set O : Set ℂ := L ⁻¹' (Ioo (θ - 1) (θ + 1) ×ˢ Ioo (-1) 1)
  set z : ℂ := (θ : ℂ) with hz
  have hLz : L z = (θ, 0) := by simp [hL, hz]
  have hzO : z ∈ O := by
    show L z ∈ Ioo (θ - 1) (θ + 1) ×ˢ Ioo (-1 : ℝ) 1
    rw [hLz]
    exact ⟨⟨by simp, by simp⟩, by norm_num⟩
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ := hG.contMDiff.comp L.contMDiff
  have hu : ContDiff ℝ ∞ fun w : ℂ => σ₁ * (w.im - τ * Real.sin w.re) :=
    contDiff_const.mul (Complex.imCLM.contDiff.sub
      (contDiff_const.mul (Real.contDiff_sin.comp Complex.reCLM.contDiff)))
  have du : HasFDerivAt (fun w : ℂ => σ₁ * (w.im - τ * Real.sin w.re))
      (σ₁ • (Complex.imCLM - τ • (Real.cos z.re • Complex.reCLM))) z :=
    (Complex.imCLM.hasFDerivAt.sub
      (((Real.hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).const_mul τ))
      |>.const_mul σ₁
  have dv : HasFDerivAt (fun w : ℂ => σ₂ * w.im) (σ₂ • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.const_mul σ₂
  have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : ℂ →L[ℝ] ℂ).det := by
    obtain ⟨m, hm, hme⟩ := HS.exists_pos_det_chartAt_comp (hφ.mdifferentiableAt (by simp))
      (mem_chart_source ℂ (φ z))
    have hc := ((HS.contDiffAt_chart_band hG (x₀ := φ z) (p := L z)
      (mem_chart_source ℂ (φ z))).differentiableAt one_ne_zero).hasFDerivAt.comp z L.hasFDerivAt
    have harea : (fderiv ℝ (chartAt ℂ (φ z) ∘ φ) z).det =
        HS.bandArea G (G (θ, 0)) (θ, 0) := by
      rw [show chartAt ℂ (φ z) ∘ φ = (fun q => chartAt ℂ (φ z) (G q)) ∘ L from rfl, hc.fderiv,
        ModelDisk.clm_det, HS.bandArea, show φ z = G (θ, 0) by rw [hφdef, comp_apply, hLz], hLz]
      simp [hL, ModelDisk.clmHol, ModelDisk.clmAnti, signedArea, Complex.normSq_apply]
      ring
    rw [harea] at hme
    exact pos_of_mul_pos_right (hme ▸ hG.bandArea_pos hpos (p := (θ, 0)) (by simp)) hm.le
  rw [show G (θ, 0) = φ z by rw [hφdef, comp_apply, hLz]]
  refine HS.exists_lensCorner (O := O) ((isOpen_Ioo.prod isOpen_Ioo).preimage L.continuous)
    hφ.contMDiffOn (InjOn.comp (hG.injOn (O := Ioo (θ - 1) (θ + 1) ×ˢ Ioo (-1) 1)
      (fun p hp => abs_lt.2 hp.2) fun p hp q hq => by
        rw [abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, Real.two_le_pi])
      Complex.equivRealProdCLM.injective.injOn fun w hw => hw) hzO hu
    (v := fun w : ℂ => σ₂ * w.im) (contDiff_const.mul Complex.imCLM.contDiff)
    (by rcases hθ with rfl | rfl <;> simp [hz])
    (by simp [hz]) he' rfl ?_ ?_
  · rw [du.fderiv, dv.fderiv]
    simp [hz]
    set t := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : ℂ →L[ℝ] ℂ).det
    rcases hθ with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [he] <;> nlinarith
  · filter_upwards [(hLz ▸ L.continuous.continuousAt :
      Tendsto L (𝓝 z) (𝓝 (θ, 0))).eventually hnear] with w ⟨hA, hB, hR⟩
    have hσ1 : σ₁ ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
    have hσ2 : σ₂ ≠ 0 := by rcases h2 with rfl | rfl <;> norm_num
    simp only [hL, ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply] at hA hB hR
    refine ⟨hA.trans ?_, hB.trans ?_, hR⟩
    · rw [mul_eq_zero, or_iff_right hσ1, sub_eq_zero]
    · rw [mul_eq_zero, or_iff_right hσ2]

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {B : Set D.Surface} {s j : Fin D.d}
  {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η τ : ℝ} {g : ℝ → ℝ} {c : Fin D.d → Circle → D.Surface}
  (hG : IsBandFamily (range D.w) G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) (hg : IsStrandWidth g ε η)
  (hslid : range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
    (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
    ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
  (hτ0 : 0 < τ) (hτ : τ < η) (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
  (hcf : IsDiagramFamily D c) (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c)

include hG hψ hc hε hτ0 hM hcf hx in
/-- The zeros of the waves on the cores are crossings. -/
theorem zero_mem_inter (hη : η < δ) (hτ : τ < η) (k : Fin D.d) {θ : ℝ} (hθ : θ = 0 ∨ θ = π) :
    G k (θ, 0) ∈ circleSet (withCircles hM hcf hx).lower ∩
      circleSet (withCircles hM hcf hx).upper := by
  have hsin : Real.sin θ = 0 := by rcases hθ with rfl | rfl <;> simp
  exact ⟨(mem_wave_iff hG hτ0 (by linarith [hψ.lt]) (p := (θ, 0)) (by simp)).2 (by simp [hsin]),
    core_mem_circleSet hG hψ hc hε fun _ => hsin.ge⟩

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- The indicator of a region is constant on the components. -/
theorem eq_indicator_of_mem_component (c' : Fin D.d × Bool) :
    ∀ p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) p,
        ((middleRegion G ψ s j u₀ w₀ δ η τ g c').indicator 1 q : ℤ) =
          (middleRegion G ψ s j u₀ w₀ δ η τ g c').indicator 1 p := by
  classical
  intro p hp q hq
  obtain ⟨r, -, hr⟩ := (middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ c').1
  have hiff : q ∈ middleRegion G ψ s j u₀ w₀ δ η τ g c' ↔
      p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g c' := by
    rw [← hr]
    constructor <;> intro h
    · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hq]
      exact mem_connectedComponentIn hp
    · rw [connectedComponentIn_eq h]
      exact hq
  simp only [indicator_apply, hiff, Pi.one_apply]

include hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx in
open Classical in
/-- **The quarters at the zeros**: each region has one or none, with the sign of its side. -/
theorem middleRegion_measures (k : Fin D.d) {θ : ℝ} (hθ : θ = 0 ∨ θ = π)
    (c' : Fin D.d × Bool) :
    pointMeasureAt (range ∘ bandCurve G (τ, 0)) (range ∘ c)
        ((middleRegion G ψ s j u₀ w₀ δ η τ g c').indicator 1) (G k (θ, 0)) =
        (if c'.1 = k ∨ c' = (s, false) ∧ k = j then 1 / 4 else 0) ∧
      ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 (G k (θ, 0)) Ψ ∧
        (∀ z ∈ Ψ.source, (z ∈ circleSet (bandCurve G (τ, 0)) ↔ (Ψ z).im = 0) ∧
          (z ∈ circleSet c ↔ (Ψ z).re = 0)) ∧
        (CornerChart.alternatingSum ((middleRegion G ψ s j u₀ w₀ δ η τ g c').indicator 1)
          (CornerChart.onUniv Ψ) : ℝ) = if c'.1 = k then -Real.cos θ
            else if c' = (s, false) ∧ k = j then Real.cos θ else 0 := by
  set R := middleRegion G ψ s j u₀ w₀ δ η τ g c' with hR
  have h3 := hψ.lt
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hconst : ∀ x ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet c,
      ∀ᶠ y in 𝓝 x, (R.indicator 1 y : ℤ) = R.indicator 1 x := fun x hxo => by
    filter_upwards [((isOpen_offCurves (a := range ∘ bandCurve G (τ, 0)) (b := range ∘ c)
      (withCircles hM hcf hx).isCurveFamily_lower.isClosed_range
      (withCircles hM hcf hx).isCurveFamily_upper.isClosed_range).connectedComponentIn
        (x := x)).mem_nhds (mem_connectedComponentIn hxo)] with y hy
    exact eq_indicator_of_mem_component hG hψ hc hε hη hg hslid hτ0 hτ c' x hxo y hy
  have hsin : Real.sin θ = 0 := by rcases hθ with rfl | rfl <;> simp
  have hcross := zero_mem_inter hG hψ hc hε hτ0 hM hcf hx hη hτ k hθ
  -- near the zero the picture is the one of the band
  have hcl : IsClosed ((fun x => Circle.exp (u₀ + x)) '' Icc (-δ) δ) :=
    (isCompact_Icc.image (by fun_prop)).isClosed
  have hstart : Circle.exp θ ∉ (fun x => Circle.exp (u₀ + x)) '' Icc (-δ) δ := by
    rintro ⟨x, hx, e⟩
    have h := sin_neg_of_start hψ (abs_le.2 hx) 0
    rw [Int.cast_zero, zero_mul, add_zero, sin_eq_of_exp_eq e, hsin] at h
    exact lt_irrefl _ h
  have hnear : ∀ᶠ q in 𝓝 ((θ, 0) : ℝ × ℝ), |q.2| < η ∧
      (G k q ∈ circleSet (bandCurve G (τ, 0)) ↔ q.2 = τ * Real.sin q.1) ∧
      (G k q ∈ circleSet c ↔ q.2 = 0) ∧
      (G k q ∈ R ↔ (c'.1 = k ∧ if c'.2 then 0 < q.2 ∧ q.2 < τ * Real.sin q.1
          else τ * Real.sin q.1 < q.2 ∧ q.2 < 0) ∨
        c' = (s, false) ∧ k = j ∧ 0 < q.2 ∧ τ * Real.sin q.1 < q.2) := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (show |((θ, 0) : ℝ × ℝ).2| < η by simpa using hc.pos.2),
      (hcl.isOpen_compl.preimage
        (by fun_prop : Continuous fun q : ℝ × ℝ => Circle.exp q.1)).mem_nhds
        hstart] with q hq hq'
    refine ⟨hq, mem_wave_iff hG hτ0 (by linarith) (by linarith [show |q.2| < η from hq]),
      ⟨fun h => ?_, fun h => ?_⟩,
      band_mem_middleRegion_iff hG hψ hc hε hη hg hτ0 hτ hq fun _ => .inr hq'⟩
    · rcases bandSum_mem_cases hG hψ hc hε hη (hq.trans hη).le h with
        h | ⟨-, h⟩ | ⟨-, -, x, hx, m, e⟩
      · exact h
      · exact absurd ((le_abs_self q.2).trans_lt hq) h.not_gt
      · exact absurd ⟨x, abs_le.1 hx, Circle.exp_eq_exp.2 ⟨-m, by push_cast; linarith⟩⟩ hq'
    · rw [show q = (q.1, 0) from Prod.ext rfl h]
      exact (core_mem_bandSum hG hψ hc hε k q.1).resolve_right fun ⟨_, x, hx, m, e⟩ =>
        hq' ⟨x, abs_le.1 (hx.le.trans hε.le), Circle.exp_eq_exp.2 ⟨-m, by push_cast; linarith⟩⟩
  -- the sides
  by_cases hinc : c'.1 = k ∨ c' = (s, false) ∧ k = j
  · obtain ⟨σ₁, σ₂, h1, h2, hσ, hsg⟩ : ∃ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
        (∀ q : ℝ × ℝ, ((c'.1 = k ∧ if c'.2 then 0 < q.2 ∧ q.2 < τ * Real.sin q.1
            else τ * Real.sin q.1 < q.2 ∧ q.2 < 0) ∨
          c' = (s, false) ∧ k = j ∧ 0 < q.2 ∧ τ * Real.sin q.1 < q.2) ↔
          σ₁ * (q.2 - τ * Real.sin q.1) < 0 ∧ 0 < σ₂ * q.2) ∧
        σ₁ * σ₂ = if c'.1 = k then 1 else -1 := by
      obtain ⟨l, b⟩ := c'
      have hsj := hψ.ne
      by_cases hl : l = k
      · subst hl
        cases b
        · refine ⟨-1, -1, .inr rfl, .inr rfl, fun q => ?_, by simp⟩
          constructor
          · rintro (⟨-, h⟩ | ⟨h, h', -⟩)
            · simp at h; constructor <;> linarith
            · exact absurd ((Prod.ext_iff.1 h).1.symm.trans h') hsj
          · exact fun h => .inl ⟨rfl, by simp; constructor <;> linarith⟩
        · refine ⟨1, 1, .inl rfl, .inl rfl, fun q => ?_, by simp⟩
          simp only [if_true, true_and, Prod.mk.injEq, Bool.true_eq_false, and_false, false_and,
            or_false, one_mul, sub_neg]
          exact and_comm
      · obtain ⟨e, rfl⟩ := hinc.resolve_left hl
        refine ⟨-1, 1, .inr rfl, .inl rfl, fun q => ?_, by simp [hl]⟩
        simp only [hl, e, false_and, false_or, true_and, one_mul, neg_one_mul, neg_lt_zero, sub_pos]
        exact and_comm
    set e : ℝ := -(σ₁ * σ₂ * Real.cos θ) with he
    obtain ⟨Ψ, hΨ, hax, hk⟩ := isCornerQuarter_zero (hG.isBand k) (hψ.positive k) hτ0 hθ h1 h2 he
      (A := circleSet (bandCurve G (τ, 0))) (B := circleSet c) (R := R)
      (hnear.mono fun q h => ⟨h.2.1, h.2.2.1, h.2.2.2.trans (hσ q)⟩)
    have hval : ∀ i, (R.indicator 1 (quadrantPoint (CornerChart.onUniv Ψ) i) : ℤ) =
        if i = (if e = 1 then (0 : ZMod 4) else 3) then 1 else 0 := fun i => by
      simp only [indicator_apply, hk, Pi.one_apply]
    refine ⟨?_, Ψ, hΨ, hax, ?_⟩
    · rw [if_pos hinc, BP.pointMeasureAt_eq_of_chart (a := range ∘ bandCurve G (τ, 0))
        (b := range ∘ c) (FarFloer.Based.BP.eq_on_regions (D := withCircles hM hcf hx) hconst)
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
      simp [hval]
    · simp only [CornerChart.alternatingSum, hval]
      have hec : (if c'.1 = k then -Real.cos θ
          else if c' = (s, false) ∧ k = j then Real.cos θ else 0) = e := by
        rw [he, hsg]
        by_cases hl : c'.1 = k
        · simp [hl]
        · obtain ⟨e', e''⟩ := hinc.resolve_left hl
          simp only [if_neg hl, if_pos (And.intro e' e'')]
          ring
      rw [hec]
      rcases (show e = 1 ∨ e = -1 by
          rcases hθ with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
            simp [he]) with h | h <;> rw [h]
      · simp [show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 0 by decide]
      · norm_num [show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 3 by decide,
          show (2 : ZMod 4) ≠ 3 by decide]
  · rw [if_neg hinc]
    rw [not_or] at hinc
    set V := G k '' interior {q | G k q ∉ R ∧ |q.2| < 1} with hV
    have hVn : V ∈ 𝓝 (G k (θ, 0)) :=
      ((hG.isBand k).isOpen_image isOpen_interior fun q hq => (interior_subset hq).2).mem_nhds
        (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 (hnear.mono fun q h =>
          ⟨fun hm => (h.2.2.2.1 hm).elim (fun h' => hinc.1 h'.1)
            fun h' => hinc.2 ⟨h'.1, h'.2.1⟩, h.1.trans (by linarith)⟩)))
    have hVR : ∀ y ∈ V, (R.indicator 1 y : ℤ) = 0 := by
      rintro _ ⟨q, hq, rfl⟩
      exact indicator_of_notMem (interior_subset hq).1 _
    refine ⟨FarFloer.Based.BP.pointMeasureAt_eq_zero (withCircles hM hcf hx) hconst hcross
      (mem_of_superset hVn hVR), ?_⟩
    obtain ⟨Ψ, hΨ, hsub, hax⟩ :=
      FarFloer.Based.BP.exists_straightening_chart (withCircles hM hcf hx) hcross hVn
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hval : ∀ i, (R.indicator 1 (quadrantPoint (CornerChart.onUniv Ψ) i) : ℤ) = 0 := fun i =>
      hVR _ (hsub (Ψ.map_target (hΨ.target_eq ▸
        mem_ball_zero_iff.2 (CornerChart.middle_mem_sector i).1)))
    simp [CornerChart.alternatingSum, hval, hinc.1, if_neg hinc.2]

include hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx in
/-- **A function constant on the regions that vanishes at the basepoints** is the combination of
the regions of the bands with its values at their middle points. -/
theorem eq_sum_middleRegion (hψw : Disjoint (pathRect ψ δ 1) (range D.w)) {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) p,
        f q = f p)
    (hfw : ∀ m, f (D.w m) = 0) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) :
    f q = ∑ c', f (G c'.1 (middleSample τ c')) *
      (middleRegion G ψ s j u₀ w₀ δ η τ g c').indicator 1 q := by
  classical
  set R := middleRegion G ψ s j u₀ w₀ δ η τ g
  have hreg := middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ
  have hinj := middleRegion_injective hG hψ hc hε hη hg hτ0 hτ
  by_cases h : ∃ c', q ∈ R c'
  · obtain ⟨c', hc'⟩ := h
    have hm : G c'.1 (middleSample τ c') ∈ R c' :=
      (sample_mem_iff hG hψ hc hε hη hg hτ0 hτ).2 rfl
    rw [Finset.sum_eq_single c' (fun c'' _ hne => by
      rw [indicator_of_notMem fun h => hne (hinj (by
        rw [← RegionTable.eq_component (hreg c'').1 h,
          ← RegionTable.eq_component (hreg c').1 hc'])), mul_zero]) (by simp),
      indicator_of_mem hc', Pi.one_apply, mul_one]
    refine hf _ (RegionTable.mem_offCurves (hreg c').1 hm) _ ?_
    rw [RegionTable.eq_component (hreg c').1 hm]
    exact hc'
  · rw [not_exists] at h
    rw [eq_zero_of_notMem_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ
      (isOpen_offCurves (withCircles hM hcf hx).isCurveFamily_lower.isClosed_range
        (withCircles hM hcf hx).isCurveFamily_upper.isClosed_range) hf hψw
      (fun p hp => let ⟨m, hm, _⟩ := hcf.component p hp; ⟨_, mem_range_self m, hfw m, hm⟩) hq h]
    exact (Finset.sum_eq_zero fun c' _ => by rw [indicator_of_notMem (h c'), mul_zero]).symm

include hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx in
open Classical in
/-- **The jumps at the crossings**: in a positive chart at a zero in the band `k` the alternating
sum is that of the values on the regions there, with their signs. -/
theorem alternatingSum_middle_eq (hψw : Disjoint (pathRect ψ δ 1) (range D.w))
    {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) p,
        f q = f p)
    (hfw : ∀ m, f (D.w m) = 0) (k : Fin D.d) {θ : ℝ} (hθ : θ = 0 ∨ θ = π)
    {Ψ : OpenPartialHomeomorph D.Surface ℂ} (hΨ : IsStraightening 1 (G k (θ, 0)) Ψ)
    (hax : ∀ z ∈ Ψ.source, (z ∈ circleSet (bandCurve G (τ, 0)) ↔ (Ψ z).im = 0) ∧
      (z ∈ circleSet c ↔ (Ψ z).re = 0)) :
    (CornerChart.alternatingSum f (CornerChart.onUniv Ψ) : ℝ) =
      -Real.cos θ * (f (G k (middleSample τ (k, true))) + f (G k (middleSample τ (k, false)))) +
        if k = j then Real.cos θ * f (G s (middleSample τ (s, false))) else 0 := by
  set R := middleRegion G ψ s j u₀ w₀ δ η τ g
  set v : Fin D.d × Bool → ℤ := fun c' => f (G c'.1 (middleSample τ c'))
  have hquad : ∀ i, quadrantPoint (CornerChart.onUniv Ψ) i ∈
      offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) := fun i =>
    Isotopy.chartPoint_sector_notMem (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source
      hΨ.map_self hax) (CornerChart.middle_mem_sector i)
  have hlin : CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
      ∑ c', v c' * CornerChart.alternatingSum ((R c').indicator 1) (CornerChart.onUniv Ψ) := by
    simp only [CornerChart.alternatingSum, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hf hfw (hquad 0),
      eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hf hfw (hquad 1),
      eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hf hfw (hquad 2),
      eq_sum_middleRegion hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx hψw hf hfw (hquad 3)]
  have hone : ∀ c', (CornerChart.alternatingSum ((R c').indicator 1) (CornerChart.onUniv Ψ) : ℝ) =
      (if c'.1 = k then -Real.cos θ else 0) +
        if c' = (s, false) ∧ k = j then Real.cos θ else 0 := fun c' => by
    obtain ⟨-, Ψ', hΨ', hax', h⟩ :=
      middleRegion_measures hG hψ hc hε hη hg hslid hτ0 hτ hM hcf hx k hθ c'
    rw [CornerChart.alternatingSum_eq_of_isStraightening
      (eq_indicator_of_mem_component hG hψ hc hε hη hg hslid hτ0 hτ c') one_ne_zero one_ne_zero
      hΨ hΨ' hax hax', h]
    by_cases hl : c'.1 = k
    · rw [if_pos hl, if_pos hl, if_neg fun e => hψ.ne (by rw [← e.2, ← hl, e.1]), add_zero]
    · rw [if_neg hl, if_neg hl, zero_add]
  rw [hlin, Int.cast_sum]
  simp only [Int.cast_mul, hone, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp),
      Fintype.sum_bool]
    simp only [if_pos, v]
    ring
  · by_cases hk : k = j
    · simp only [hk, and_true, if_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, v]
      ring
    · simp [hk]

end FloerTheory.BorderedUniqueness.Lower

end
