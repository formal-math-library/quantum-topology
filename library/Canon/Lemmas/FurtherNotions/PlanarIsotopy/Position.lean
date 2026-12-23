/-
Normal position of planar tangles.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Crossing
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.IsotopicDrawings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Normal position of planar tangles

A diffeomorphism of the unit disc makes the internal discs of a planar tangle round and its strings
straight near all boundary circles.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_outerPosition`: the strings are vertical near the unit circle.
* `FurtherNotions.PlanarIsotopy.exists_position`: every planar tangle has a normal position.
-/

open Set Metric Filter Topology PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The normal position near the outer circle

A diffeomorphism of the unit disc makes the strings of a planar tangle vertical near the circle and
brings the internal discs near the centre. -/

section Outer

/-- Points that move on the line without meeting are followed by a slide. -/
theorem exists_isSlide_graphs {r s t s' : ℝ} (hr : 0 < r) (hs : s' < s) {B : Finset ℝ}
    {g : ℝ → ℝ → ℝ} (hg : ∀ b ∈ B, ContDiff ℝ ∞ (g b)) (hgr : ∀ b ∈ B, ∀ u, |g b u| < r)
    (hmono : ∀ u, StrictMonoOn (fun b => g b u) B) (hBs : ∀ b ∈ B, ∀ u ≤ s, g b u = b)
    (hBt : ∀ b ∈ B, ∀ u, t ≤ u → g b u = b) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧ (∀ w : ℂ, w.im ≤ s' → F w = w.re) ∧
      ∀ w : ℂ, w.re ∈ B ↔ ∃ b ∈ B, F w = g b w.im := by
  have hbr : ∀ b ∈ B, |b| < r := fun b hb => by
    rw [← hBs b hb s le_rfl]
    exact hgr b hb s
  have hL : ∀ y₀ : ℝ, ∃ F : ℂ → ℝ, IsSlide r F ∧ ∀ b ∈ B, ∀ᶠ w : ℂ in 𝓝 ⟨b, y₀⟩,
      F w = w.re + (g b w.im - b) := fun y₀ => by
    have hs : ∀ b ∈ B, ContDiff ℝ ∞ fun w : ℂ => w.re + (g b w.im - b) := fun b hb =>
      Complex.reCLM.contDiff.add (((hg b hb).comp Complex.imCLM.contDiff).sub contDiff_const)
    refine exists_isSlide_germs hr B (fun b w => w.re + (g b w.im - b)) hbr hs (fun b hb w => ?_)
      (fun b hb => by simpa using hgr b hb y₀) fun b hb b' hb' hbb' => by
        simpa using hmono y₀ hb hb' hbb'
    have h1 := hasDerivAt_mk_left ((hs b hb).differentiable (by simp)) w.re w.im
    have h2 : HasDerivAt (fun x : ℝ => x + (g b w.im - b)) 1 w.re := (hasDerivAt_id' _).add_const _
    exact one_pos.trans_eq (h2.unique h1)
  choose L hL hLB using hL
  have hLm : ∀ y₀, ∀ᶠ y in 𝓝 y₀,
      Matches {w | w.re ∈ B} {w | ∃ b ∈ B, w.re = g b w.im} (L y₀) y := fun y₀ => by
    have h1 : ∀ᶠ y in 𝓝 y₀, ∀ b ∈ B, L y₀ ⟨b, y⟩ = g b y := by
      refine (Finset.eventually_all _).2 fun b hb => ?_
      have h2 : Tendsto (fun y : ℝ => (⟨b, y⟩ : ℂ)) (𝓝 y₀) (𝓝 ⟨b, y₀⟩) :=
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto' _ _ rfl
      filter_upwards [h2.eventually (hLB y₀ b hb)] with y hy
      rw [hy]
      ring
    filter_upwards [h1] with y hy x
    refine ⟨fun hx => ⟨x, hx, hy x hx⟩, ?_⟩
    rintro ⟨b, hb, hbx⟩
    have h2 : L y₀ ⟨x, y⟩ = L y₀ ⟨b, y⟩ := hbx.trans (hy b hb).symm
    exact ((hL y₀).strictMono y).injective h2 ▸ hb
  have hre : ∀ y, (∀ b ∈ B, g b y = b) →
      Matches {w | w.re ∈ B} {w | ∃ b ∈ B, w.re = g b w.im} (fun z => z.re) y := fun y hy x =>
    ⟨fun hx => ⟨x, hx, (hy x hx).symm⟩, fun ⟨b, hb, hbx⟩ => by
      have h1 : x = b := hbx.trans (hy b hb)
      exact h1 ▸ hb⟩
  obtain ⟨F, hF, hFm, hFs, -, -⟩ := exists_isSlide_matches hs (lt_add_one t)
    (fun y => B.finite_toSet) (fun y hy => hre y fun b hb => hBs b hb y hy)
    (fun y hy => hre y fun b hb => hBt b hb y hy) L hL hLm ∅ (by simp)
  exact ⟨F, hF, hFs, fun w => hFm w.im w.re⟩

/-- The real part of the point with polar coordinates `w`. -/
theorem polar_re (w : ℂ) : (polar w).re = Real.exp w.im * Real.sin w.re := by
  simp [polar, Complex.exp_re, Complex.exp_im]

/-- The imaginary part of the point with polar coordinates `w`. -/
theorem polar_im (w : ℂ) : (polar w).im = Real.exp w.im * Real.cos w.re := by
  simp [polar, Complex.exp_re, Complex.exp_im]

/-- Scales between `1` and a bound above `2`, which turn the rays into vertical lines. -/
theorem exists_scale {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ u, 0 < m u ∧ a * m u ≤ 1) ∧ (∀ u ≤ Real.log a, m u = 1) ∧
      (∀ u, 1 ≤ u → m u = 1) ∧ ∀ u, -Real.log 2 ≤ u → u ≤ 0 → m u = Real.exp (-u) := by
  have hlog : Real.log a < -Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_lt_log ha (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set p := RibbonGraphB.smoothStep (Real.log a) (-Real.log 2)
  set q := RibbonGraphB.smoothStep 0 1
  have hp : ContDiff ℝ ∞ p := RibbonGraphB.contDiff_smoothStep _ _
  have hq : ContDiff ℝ ∞ q := RibbonGraphB.contDiff_smoothStep _ _
  refine ⟨fun u => Real.exp (-(u * (p u * (1 - q u)))), ?_, fun u => ⟨Real.exp_pos _, ?_⟩,
    fun u hu => ?_, fun u hu => ?_, fun u hu hu' => ?_⟩
  · exact (contDiff_id.mul (hp.mul (contDiff_const.sub hq))).neg.exp
  · have hp0 : 0 ≤ p u := RibbonGraphB.smoothStep_nonneg _ _ _
    have hp1 : p u ≤ 1 := RibbonGraphB.smoothStep_le_one _ _ _
    have hq0 : 0 ≤ q u := RibbonGraphB.smoothStep_nonneg _ _ _
    have hq1 : q u ≤ 1 := RibbonGraphB.smoothStep_le_one _ _ _
    have h0 : 0 ≤ p u * (1 - q u) := mul_nonneg hp0 (by linarith)
    have h1 : p u * (1 - q u) ≤ 1 := mul_le_one₀ hp1 (by linarith) (by linarith)
    have h2 : Real.log a ≤ u * (p u * (1 - q u)) := by
      rcases le_total u (Real.log a) with h | h
      · rw [show p u = 0 from RibbonGraphB.smoothStep_of_le hlog h]
        linarith
      · rcases le_total u 0 with h3 | h3 <;> nlinarith
    calc a * Real.exp (-(u * (p u * (1 - q u)))) ≤ a * Real.exp (-Real.log a) := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log ha, mul_inv_cancel₀ ha.ne']
  · simp only
    rw [show p u = 0 from RibbonGraphB.smoothStep_of_le hlog hu]
    simp
  · simp only
    rw [show q u = 1 from RibbonGraphB.smoothStep_of_ge one_pos hu]
    simp
  · simp only
    rw [show p u = 1 from RibbonGraphB.smoothStep_of_ge hlog hu,
      show q u = 0 from RibbonGraphB.smoothStep_of_le one_pos hu']
    simp

/-- **A map of the plane that turns rays into vertical lines near the unit circle.** -/
theorem exists_vertical (n : ℕ) : ∃ (B : Finset ℝ) (P : ℂ ≃ₜ ℂ), B.card = n ∧
    (∀ b ∈ B, |b| < Real.pi) ∧ IsOrientedDiffeo P ∧ (∀ z, ‖P z‖ = ‖z‖) ∧
      P (-Complex.I) = -Complex.I ∧ ∀ w : ℂ, w.re ∈ Ico (-Real.pi) Real.pi → -Real.log 2 ≤ w.im →
        w.im ≤ 0 → (w.re ∈ B ↔ 0 < (P (polar w)).im ∧ (P (polar w)).re ∈ ends n) := by
  obtain ⟨E, hE⟩ : ∃ E : Finset ℝ, ↑E = ends n :=
    ⟨(Finset.range n).image fun j : ℕ => ((j : ℝ) + 1) / (n + 1) - 1 / 2, by
      ext x
      simp [ends, eq_comm]⟩
  have hEn : E.card = n := by rw [← ncard_coe_finset, hE, ncard_ends]
  have hmE : ∀ x, x ∈ E ↔ x ∈ ends n := fun x => Set.ext_iff.1 hE x
  obtain ⟨a, ha0, ha2, ha⟩ : ∃ a, 0 < a ∧ a < 1 / 2 ∧ ∀ x ∈ E, |x| < a := by
    have h1 : ∀ᶠ a in 𝓝[<] (1 / 2 : ℝ), ∀ x ∈ E, |x| < a := (Finset.eventually_all _).2
      fun x hx => nhdsWithin_le_nhds (lt_mem_nhds (abs_lt_of_mem_ends ((hmE x).1 hx)))
    obtain ⟨a, ha, ha'⟩ := (h1.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨a, ha'.1, ha'.2, ha⟩
  obtain ⟨m, hm, hm0, hma, hm1, hme⟩ := exists_scale ha0 ha2
  have hsin : ∀ x ∈ E, Real.sin (Real.arcsin x) = x := fun x hx => by
    have h1 := abs_lt.1 (ha x hx)
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hxm : ∀ x ∈ E, ∀ u, |x * m u| < 1 := fun x hx u => by
    rw [abs_mul, abs_of_pos (hm0 u).1]
    exact (mul_lt_mul_of_pos_right (ha x hx) (hm0 u).1).trans_le (hm0 u).2
  have hinj : InjOn Real.arcsin E := fun x hx y hy hxy => by
    rw [← hsin x hx, ← hsin y hy, hxy]
  obtain ⟨r, hr, hr'⟩ := exists_between (half_lt_self Real.pi_pos)
  have hr0 : 0 < r := (half_pos Real.pi_pos).trans hr
  have harc : ∀ x, |Real.arcsin x| < r := fun x =>
    (abs_le.2 (Real.arcsin_mem_Icc x)).trans_lt hr
  -- the slide that follows the vertical lines
  have hB : ∀ b ∈ E.image Real.arcsin, ∃ x ∈ E, b = Real.arcsin x ∧ Real.sin b = x := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨x, hx, rfl, hsin x hx⟩
  obtain ⟨F, hF, hFl, hFB⟩ := exists_isSlide_graphs (B := E.image Real.arcsin) (t := 1)
    (g := fun b u => Real.arcsin (Real.sin b * m u)) hr0 (sub_one_lt (Real.log a))
    (fun b hb => by
      obtain ⟨x, hx, -, hbx⟩ := hB b hb
      refine contDiff_iff_contDiffAt.2 fun u => ?_
      have h1 := abs_lt.1 (hxm x hx u)
      rw [← hbx] at h1
      exact ContDiffAt.comp u (g := Real.arcsin) (Real.contDiffAt_arcsin h1.1.ne' h1.2.ne)
        (contDiff_const.mul hm).contDiffAt)
    (fun b hb u => harc _) (fun u b hb b' hb' hbb' => by
      obtain ⟨x, hx, hbx, hbx'⟩ := hB b hb
      obtain ⟨y, hy, hby, hby'⟩ := hB b' hb'
      rw [hbx, hby] at hbb'
      have h1 := mul_lt_mul_of_pos_right (Real.monotone_arcsin.reflect_lt hbb') (hm0 u).1
      simp only
      rw [hbx', hby']
      exact Real.strictMonoOn_arcsin (abs_le.1 (hxm x hx u).le) (abs_le.1 (hxm y hy u).le) h1)
    (fun b hb u hu => by
      obtain ⟨x, hx, hbx, hbx'⟩ := hB b hb
      rw [hma u hu, mul_one, hbx', hbx])
    (fun b hb u hu => by
      obtain ⟨x, hx, hbx, hbx'⟩ := hB b hb
      rw [hm1 u hu, mul_one, hbx', hbx])
  obtain ⟨P, hP, hPn, hP0, hPF⟩ := hF.exists_polar hr0.le hr' hFl
  refine ⟨E.image Real.arcsin, P, by rw [Finset.card_image_of_injOn hinj, hEn], fun b hb => ?_, hP,
    hPn, hP0, fun w hw hw1 hw2 => ?_⟩
  · obtain ⟨x, -, rfl, -⟩ := hB b hb
    exact (harc x).trans hr'
  rw [hPF w hw, polar_re, polar_im, hFB, ← hmE]
  simp only
  have hmw := hme _ hw1 hw2
  have hexp : Real.exp w.im * Real.exp (-w.im) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · rintro ⟨b, hb, hFb⟩
    obtain ⟨x, hx, hbx, hbx'⟩ := hB b hb
    have h1 := abs_lt.1 (hxm x hx w.im)
    rw [hFb, hbx', Real.sin_arcsin h1.1.le h1.2.le, hmw, mul_left_comm, hexp, mul_one]
    rw [hmw] at h1
    exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arcsin.2 h1.1, Real.arcsin_lt_pi_div_two.2 h1.2⟩), hx⟩
  · rintro ⟨hcos, hx⟩
    refine ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [hsin _ hx, hmw, mul_right_comm, hexp, one_mul]
    have h1 := (hF.strictMono w.im).monotone hw.1
    have h2 := (hF.strictMono w.im).monotone hw.2.le
    rw [hF.eq_re ⟨-Real.pi, _⟩ (by simpa [abs_of_pos Real.pi_pos] using hr'.le)] at h1
    rw [hF.eq_re ⟨Real.pi, _⟩ (by simpa [abs_of_pos Real.pi_pos] using hr'.le)] at h2
    have h3 := pos_of_mul_pos_right hcos (Real.exp_pos _).le
    refine (Real.arcsin_sin (not_lt.1 fun h4 => ?_) (not_lt.1 fun h4 => ?_)).symm
    · rw [← Real.cos_neg] at h3
      exact h3.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
    · exact h3.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h4.le (by linarith [Real.pi_pos]))

/-- Polar coordinates of a multiple. -/
theorem smul_polar {m : ℝ} (hm : 0 < m) (w : ℂ) :
    m • polar w = polar ⟨w.re, w.im + Real.log m⟩ := by
  apply Complex.ext
  · rw [Complex.smul_re, polar_re, polar_re, Real.exp_add, Real.exp_log hm, smul_eq_mul]
    ring
  · rw [Complex.smul_im, polar_im, polar_im, Real.exp_add, Real.exp_log hm, smul_eq_mul]
    ring

/-- A map that blows up the disc of radius `1 / 4` inside the unit disc. -/
theorem exists_blowUp {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z, ‖F z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ (∀ z, 1 ≤ ‖z‖ → F z = z) ∧
      (∀ z, ‖F z‖ < r → ‖z‖ < 1 / 4) ∧ ∀ z, ∃ m : ℝ, 0 < m ∧ F z = m • z := by
  obtain ⟨F, hF, h1, h2, -, h3⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0
    (c := 4 * r) (ρ := 1 / 4) (R := 1) (by linarith) (by norm_num) (by norm_num) (by linarith)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at h1 h2 h3
  refine ⟨F, isOrientedDiffeo_iff.2 hF, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, h2, fun z hz => ?_,
    h3⟩
  · by_contra h
    exact h (h2 z (not_le.1 h).le ▸ hz)
  · by_contra h
    rw [F.injective (h2 _ (not_le.1 h).le)] at h
    exact h hz
  · have h4 : ‖(4 * r)⁻¹ • F z‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith
    have h5 := h1 _ h4.le
    rw [smul_inv_smul₀ (by positivity)] at h5
    rwa [F.injective h5] at h4

/-- **The normal position near the outer circle.** -/
theorem exists_outerPosition (D : PlanarDiagram) {p : ℂ}
    (hp : p ∈ D.chart 0 '' sphere 0 1 \ ↑(D.marks 0)) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧ φ p = -Complex.I ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ ‖z‖ →
        (z ∈ φ '' D.curves.support ↔ 0 < z.im ∧ z.re ∈ ends (2 * D.colour 0))) ∧
      ∀ i : Fin D.n, φ '' D.disc i.succ ⊆ ball 0 (1 / 2) := by
  obtain ⟨B, P, hBc, hB, hP, hPn, hP0, hPB⟩ := exists_vertical (2 * D.colour 0)
  obtain ⟨Q, hQ, hQn, hQs, hQB⟩ := exists_rayChart D hp (σ := -1) (Or.inr rfl) (fun z hz => by
    rw [D.chart_zero] at hz
    have h1 := Real.log_nonpos (norm_nonneg z) (norm_le_one_of_mem_support _ hz)
    linarith) hB hBc
  simp only [D.chart_zero, Homeomorph.refl_apply, id_eq] at hQs hQB
  obtain ⟨r, hr0, hr1, hrQ, hrd⟩ : ∃ r, 0 < r ∧ r < 1 ∧ (∀ u ≤ 0, Real.log r ≤ u →
      ∀ x ∈ Ico (-Real.pi) Real.pi, (Q (polar ⟨x, u⟩) ∈ D.curves.support ↔ x ∈ B)) ∧
      ∀ i : Fin D.n, D.disc i.succ ⊆ ball 0 r := by
    obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.1 hQB
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |Real.log r| < ε := by
      have h2 := (Real.continuousAt_log one_ne_zero).abs
      rw [ContinuousAt, Real.log_one, abs_zero] at h2
      exact nhdsWithin_le_nhds (h2.eventually (gt_mem_nhds hε))
    have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i : Fin D.n, D.disc i.succ ⊆ ball 0 r := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨r, hr, hir⟩ := exists_lt_subset_ball (((isCompact_closedBall (0 : ℂ) 1).image
        (D.chart i.succ).continuous).isClosed) (D.inside i)
      exact nhdsWithin_le_nhds ((lt_mem_nhds hr).mono fun r' hr' =>
        hir.trans (ball_subset_ball hr'.le))
    obtain ⟨r, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and (Ioo_mem_nhdsLT one_pos)).exists
    refine ⟨r, h5.1, h5.2, fun u hu hru x hx => hεQ ?_ (by linarith) x hx, h4⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hu]
    linarith [neg_abs_le (Real.log r)]
  obtain ⟨F, hF, hF1, hF1', hFr, hFm⟩ := exists_blowUp hr0 hr1
  set ψ : ℂ ≃ₜ ℂ := (P.symm.trans F).trans Q with hψ
  have hψa : ∀ z, ψ z = Q (F (P.symm z)) := fun z => rfl
  have hPn' : ∀ z, ‖P.symm z‖ = ‖z‖ := fun z => by rw [← hPn, P.apply_symm_apply]
  have hQn' : ∀ z, ‖Q.symm z‖ = ‖z‖ := fun z => by rw [← hQn, Q.apply_symm_apply]
  refine ⟨ψ.symm, isOrientedDiffeo_iff.2 (((((isOrientedDiffeo_iff.1 hP).symm).trans
    (isOrientedDiffeo_iff.1 hF)).trans (isOrientedDiffeo_iff.1 hQ)).symm), ?_, ?_,
    fun z hz hz' => ?_, fun i => ?_⟩
  · ext z
    rw [ψ.symm.image_eq_preimage_symm, ψ.symm_symm, mem_preimage, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, hψa, hQn, hF1, hPn']
  · rw [ψ.symm_apply_eq, hψa, P.symm_apply_eq.2 hP0.symm, hF1' _ (by simp), hQs]
  · rw [ψ.symm.image_eq_preimage_symm, ψ.symm_symm, mem_preimage, hψa]
    have hz0 : P.symm z ≠ 0 := norm_pos_iff.1 (by rw [hPn']; linarith)
    obtain ⟨w, hw, hwz⟩ : ∃ w : ℂ, w.re ∈ Ico (-Real.pi) Real.pi ∧ polar w = P.symm z :=
      ⟨angleLog (P.symm z), angleLog_re_mem _, polar_angleLog hz0⟩
    have hwn : Real.exp w.im = ‖z‖ := by rw [← norm_polar, hwz, hPn']
    have hw0 : w.im ≤ 0 := Real.exp_le_one_iff.1 (hwn.trans_le hz)
    have hw2 : -Real.log 2 ≤ w.im := by
      rw [← Real.log_inv, Real.log_le_iff_le_exp (by norm_num), hwn]
      linarith
    obtain ⟨m, hm, hmF⟩ := hFm (polar w)
    rw [smul_polar hm] at hmF
    have hu : Real.exp (w.im + Real.log m) = ‖F (polar w)‖ := by rw [hmF, norm_polar]
    rw [← hwz, hmF, hrQ _ ?_ ?_ _ hw, hPB w hw hw2 hw0, hwz, P.apply_symm_apply]
    · rw [← Real.exp_le_one_iff, hu, hF1, hwz, hPn']
      exact hz
    · rw [Real.log_le_iff_le_exp hr0, hu]
      by_contra h
      have h1 := hFr _ (not_le.1 h)
      rw [hwz, hPn'] at h1
      linarith
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖F.symm (Q.symm z)‖ < 1 / 4 := by
      refine hFr _ ?_
      rw [F.apply_symm_apply, hQn']
      exact mem_ball_zero_iff.1 (hrd i hz)
    have h2 : ψ.symm z = P (F.symm (Q.symm z)) := rfl
    rw [mem_ball_zero_iff, h2, hPn]
    linarith

end Outer

/-! ### Normal position

A diffeomorphism of the unit disc makes the internal discs of a planar tangle round. Near the
circles the strings become the rays to the marked points of the internal discs and vertical lines
at the outer circle. -/

section Position

/-- The angles of the rays to the marked points of a disc, measured clockwise from the top. -/
def coneAngles (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j => Real.pi / 2 - markAngle n j

/-- The rays to `n` marked points have `n` different angles. -/
theorem card_coneAngles (n : ℕ) : (coneAngles n).card = n := by
  rw [coneAngles, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> have h1 := markAngle_lt (n := n) h <;>
    · simp only at hij
      linarith

/-- The angles of the rays to the marked points lie strictly between `-π` and `π`. -/
theorem abs_lt_of_mem_coneAngles {n : ℕ} {b : ℝ} (hb : b ∈ coneAngles n) : |b| < Real.pi := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
  have h1 := markAngle_mem (Finset.mem_range.1 hj)
  have h2 : 0 < Real.pi / (4 * (n + 1)) := by
    have := Real.pi_pos
    positivity
  rw [abs_lt]
  constructor <;> linarith [Real.pi_pos]

/-- The rays to the marked points in polar coordinates. -/
theorem polar_mem_cone_iff {n : ℕ} {w : ℂ} (hw : w.re ∈ Ico (-Real.pi) Real.pi) :
    polar w ∈ cone n ↔ w.re ∈ coneAngles n := by
  have hdir : ∀ (j : ℕ) (u : ℝ),
      polar ⟨Real.pi / 2 - markAngle n j, u⟩ = (Real.exp u : ℝ) * markDir n j := fun j u => by
    apply Complex.ext
    · rw [polar_re, Complex.re_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_re,
        Real.sin_pi_div_two_sub]
      rfl
    · rw [polar_im, Complex.im_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_im,
        Real.cos_pi_div_two_sub]
      rfl
  constructor
  · rintro (h | ⟨j, hj, t, ht, h⟩)
    · exact absurd h (polar_ne_zero w)
    · have h1 : Real.pi / 2 - markAngle n j ∈ coneAngles n :=
        Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
      have ht0 : 0 < t := ht.lt_of_ne fun h2 => polar_ne_zero w (by simp [h, ← h2])
      rw [← Real.exp_log ht0, ← hdir] at h
      have h2 := congrArg angleLog h
      have h3 := abs_lt.1 (abs_lt_of_mem_coneAngles h1)
      rw [angleLog_polar hw, angleLog_polar ⟨h3.1.le, h3.2⟩] at h2
      rwa [h2]
  · intro h
    obtain ⟨j, hj, hjw⟩ := Finset.mem_image.1 h
    refine Or.inr ⟨j, Finset.mem_range.1 hj, Real.exp w.im, (Real.exp_pos _).le, ?_⟩
    rw [← hdir, hjw]

/-- Disjoint discs in the plane are changed at once, each of them in its chart. -/
theorem exists_inCharts {ι : Type*} [Finite ι] {ψ : ι → ℂ ≃ₜ ℂ} (hψ : ∀ i, IsOrientedDiffeo (ψ i))
    {r : ℝ} (hd : Pairwise fun i j => Disjoint (ψ i '' closedBall 0 r) (ψ j '' closedBall 0 r))
    {h : ι → ℂ ≃ₜ ℂ} (hh : ∀ i, IsOrientedDiffeo (h i)) (hr : ∀ i z, r < ‖z‖ → h i z = z) :
    ∃ Φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo Φ ∧ (∀ i z, ‖z‖ ≤ r → Φ (ψ i z) = ψ i (h i z)) ∧
      ∀ z, (∀ i, z ∉ ψ i '' closedBall 0 r) → Φ z = z := by
  have := Fintype.ofFinite ι
  classical
  have hhr : ∀ i z, ‖z‖ ≤ r → ‖h i z‖ ≤ r := fun i z hz => by
    by_contra h1
    rw [(h i).injective (hr i _ (not_le.1 h1))] at h1
    exact h1 hz
  suffices H : ∀ s : Finset ι, ∃ Φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo Φ ∧
      (∀ i ∈ s, ∀ z, ‖z‖ ≤ r → Φ (ψ i z) = ψ i (h i z)) ∧
      ∀ z, (∀ i ∈ s, z ∉ ψ i '' closedBall 0 r) → Φ z = z by
    obtain ⟨Φ, hΦ, h1, h2⟩ := H Finset.univ
    exact ⟨Φ, hΦ, fun i => h1 i (Finset.mem_univ i), fun z hz => h2 z fun i _ => hz i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, isOrientedDiffeo_iff.2 .refl, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨Φ, hΦ, h1, h2⟩ := ih
    have hout : ∀ z, z ∉ ψ j '' closedBall 0 r → ψ j (h j ((ψ j).symm z)) = z := fun z hz => by
      rw [hr, (ψ j).apply_symm_apply]
      by_contra h3
      exact hz ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 h3), (ψ j).apply_symm_apply z⟩
    refine ⟨Φ.trans (((ψ j).symm.trans (h j)).trans (ψ j)), isOrientedDiffeo_iff.2
      ((isOrientedDiffeo_iff.1 hΦ).trans (((isOrientedDiffeo_iff.1 (hψ j)).symm.trans
      (isOrientedDiffeo_iff.1 (hh j))).trans (isOrientedDiffeo_iff.1 (hψ j)))), fun i hi z hz => ?_,
      fun z hz => ?_⟩
    · change ψ j (h j ((ψ j).symm (Φ (ψ i z)))) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h2, (ψ i).symm_apply_apply]
        intro k hk hk'
        exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hk hj)) hk'
          (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
      · rw [h1 i hi z hz, hout]
        exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hi hj))
          (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hhr i z hz)))
    · change ψ j (h j ((ψ j).symm (Φ z))) = _
      rw [h2 z fun i hi => hz i (Finset.mem_insert_of_mem hi), hout z (hz j (by simp))]

/-- A neighbourhood of the closed unit disc contains the discs that are a little larger. -/
theorem eventually_closedBall_subset {V : Set ℂ} (hV : IsOpen V) (h : closedBall 0 1 ⊆ V) :
    ∀ᶠ r in 𝓝[>] (1 : ℝ), closedBall 0 r ⊆ V := by
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hV h
  rw [thickening_closedBall hδ zero_le_one] at hδV
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (1 : ℝ) < δ + 1 by linarith))] with r hr
  exact (closedBall_subset_ball hr).trans hδV

/-- **Every planar tangle is put in normal position by a diffeomorphism of the unit disc.** -/
theorem exists_position (D : PlanarDiagram) {p : Fin (D.n + 1) → ℂ}
    (hp : ∀ i, p i ∈ D.chart i '' sphere 0 1 \ ↑(D.marks i)) :
    ∃ (φ : ℂ ≃ₜ ℂ) (v : Fin D.n → ℂ) (ρ : Fin D.n → ℝ),
      IsOrientedDiffeo φ ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧ φ (p 0) = -Complex.I ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ ‖z‖ →
        (z ∈ φ '' D.curves.support ↔ 0 < z.im ∧ z.re ∈ ends (2 * D.colour 0))) ∧
      (Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))) ∧
      ∀ i, 0 < ρ i ∧ closedBall (v i) (2 * ρ i) ⊆ ball 0 (1 / 2) ∧
        φ '' D.disc i.succ = closedBall (v i) (ρ i) ∧
        φ (p i.succ) = v i - ρ i * Complex.I ∧
        ∀ z ∈ closedBall (v i) (2 * ρ i) \ ball (v i) (ρ i),
          (z ∈ φ '' D.curves.support ↔ z - v i ∈ cone (2 * D.colour i.succ)) := by
  obtain ⟨φ₀, hφ₀, hball, hstar, hends, hin⟩ := exists_outerPosition D (hp 0)
  have hchart := fun i : Fin D.n => exists_rayChart D (hp i.succ) (σ := 1) (Or.inl rfl)
    (fun z hz => by
      rw [one_mul]
      exact Real.log_nonneg (one_le_norm_of_mem_support _ hz))
    (fun b => abs_lt_of_mem_coneAngles) (card_coneAngles _)
  choose Q hQ hQn hQs hQB using hchart
  set ψ : Fin D.n → ℂ ≃ₜ ℂ := fun i => ((Q i).trans (D.chart i.succ)).trans φ₀
  have hψ : ∀ i, IsOrientedDiffeo (ψ i) := fun i => isOrientedDiffeo_iff.2
    (((isOrientedDiffeo_iff.1 (hQ i)).trans (isOrientedDiffeo_iff.1
    (D.chart_diffeo i.succ))).trans (isOrientedDiffeo_iff.1 hφ₀))
  have hQball : ∀ i, Q i '' closedBall 0 1 = closedBall 0 1 := fun i => by
    ext z
    rw [(Q i).image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, ← hQn i, (Q i).apply_symm_apply]
  have hdisc : ∀ i, ψ i '' closedBall 0 1 = φ₀ '' D.disc i.succ := fun i => by
    have h1 : ψ i '' closedBall 0 1 =
        φ₀ '' (D.chart i.succ '' (Q i '' closedBall 0 1)) := by
      rw [← image_comp, ← image_comp]
      rfl
    rw [h1, hQball]
    rfl
  obtain ⟨r, hr1, hrB, hrd, hrin⟩ : ∃ r, 1 < r ∧ (∀ i, ∀ u, 0 ≤ u → u ≤ Real.log r →
      ∀ x ∈ Ico (-Real.pi) Real.pi, (D.chart i.succ (Q i (polar ⟨x, u⟩)) ∈
        D.curves.support ↔ x ∈ coneAngles (2 * D.colour i.succ))) ∧
      (Pairwise fun i j => Disjoint (ψ i '' closedBall 0 r) (ψ j '' closedBall 0 r)) ∧
      ∀ i, ψ i '' closedBall 0 r ⊆ ball 0 (1 / 2) := by
    have h1 : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i, ∀ u, 0 ≤ u → u ≤ Real.log r →
        ∀ x ∈ Ico (-Real.pi) Real.pi, (D.chart i.succ (Q i (polar ⟨x, u⟩)) ∈
          D.curves.support ↔ x ∈ coneAngles (2 * D.colour i.succ)) := by
      refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
      obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.1 (hQB i)
      have h2 := Real.continuousAt_log one_ne_zero
      rw [ContinuousAt, Real.log_one] at h2
      filter_upwards [h2.eventually (gt_mem_nhds hε)] with r hr u hu hur x hx
      refine hεQ ?_ (by rwa [one_mul]) x hx
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]
      exact hur.trans_lt hr
    have hsub : ∀ i, ∀ {V : Set ℂ}, IsOpen V → φ₀ '' D.disc i.succ ⊆ V →
        ∀ᶠ r in 𝓝[>] (1 : ℝ), ψ i '' closedBall 0 r ⊆ V := fun i V hV h => by
      rw [← hdisc, image_subset_iff] at h
      exact (eventually_closedBall_subset (hV.preimage (ψ i).continuous) h).mono fun r hr =>
        image_subset_iff.2 hr
    have h2 : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i j, i ≠ j →
        Disjoint (ψ i '' closedBall 0 r) (ψ j '' closedBall 0 r) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun hij => ?_
      have hcomp : ∀ i : Fin D.n, IsCompact (φ₀ '' D.disc i.succ) := fun i => by
        rw [← hdisc]
        exact (isCompact_closedBall 0 1).image (ψ i).continuous
      obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hcomp i)
        (hcomp j) ((disjoint_image_iff φ₀.injective).2 (D.disjoint hij))
      filter_upwards [hsub i hU hiU, hsub j hV hjV] with r h3 h4 using hUV.mono h3 h4
    obtain ⟨r, ⟨h3, h4, h5⟩, h6⟩ := ((h1.and (h2.and (eventually_all.2 fun i =>
      hsub i isOpen_ball (hin i)))).and self_mem_nhdsWithin).exists
    exact ⟨r, h6, h3, fun i j => h4 i j, h5⟩
  have h0r : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → ∀ i, ψ i '' closedBall 0 t ⊆ ψ i '' closedBall 0 r :=
    fun _ ht i => image_mono (closedBall_subset_closedBall ht)
  have hc : ∀ i, ψ i 0 ∈ ψ i '' closedBall 0 r := fun i =>
    mem_image_of_mem _ (mem_closedBall_self (by linarith))
  have hinj : Function.Injective fun i => ψ i 0 := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hrd hne) (hc i) (by simpa only [show ψ i 0 = ψ j 0 from hij] using hc j)
  -- the discs are made round near their centres
  obtain ⟨Θ, hΘ, hΘe⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms isOpen_ball
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected (ψ := fun i => ψ i) (a := fun i => ψ i 0)
    (fun i => Eventually.of_forall fun v => (hψ i).1.contDiffAt) (fun i => (hψ i).2.2 0) hinj hinj
    (fun i => hrin i (hc i)) fun i => hrin i (hc i)
  obtain ⟨θ, hθ, hθΘ⟩ := exists_isOrientedDiffeo_of_bijective (hΘ.contDiff 1) (hΘ.bijective 1)
    (hΘ.det_fderiv_pos 1)
  obtain ⟨l, hl0, hl1, hlθ⟩ : ∃ l : ℝ, 0 < l ∧ 2 * l ≤ 1 ∧
      ∀ i, ∀ w : ℂ, ‖w‖ ≤ 2 * l → θ (ψ i w) = ψ i 0 + w := by
    obtain ⟨δ, hδ, hδθ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hΘe)
    refine ⟨min (1 / 2) (δ / 3), by positivity, ?_, fun i w hw => ?_⟩
    · linarith [min_le_left (1 / 2) (δ / 3)]
    · rw [hθΘ]
      refine hδθ ?_ i
      rw [dist_zero_right]
      linarith [min_le_right (1 / 2) (δ / 3)]
  -- the discs are shrunk
  obtain ⟨h, hh, hh1, hhr, -, hhm⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0 hl0
    one_pos hr1 (by linarith)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hh1 hhr hhm
  obtain ⟨Φ, hΦ, hΦψ, hΦr⟩ := exists_inCharts hψ hrd (fun _ => isOrientedDiffeo_iff.2 hh)
    fun _ z hz => hhr z hz.le
  set E : ℂ ≃ₜ ℂ := Φ.trans θ
  have hE : ∀ z, z ∉ ball (0 : ℂ) (1 / 2) → E z = z := fun z hz => by
    change θ (Φ z) = z
    rw [hΦr z fun i hi => hz (hrin i hi), hθΘ, hΘ.eq_of_notMem 1 hz]
  have hEψ : ∀ i z, ‖z‖ ≤ r → ‖h z‖ ≤ 2 * l → E (ψ i z) = ψ i 0 + h z := fun i z hz hhz => by
    change θ (Φ (ψ i z)) = _
    rw [hΦψ i z hz, hlθ i _ hhz]
  have hround : ∀ i, closedBall (ψ i 0) (2 * l) ⊆ θ '' (ψ i '' closedBall 0 r) := fun i z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨_, ⟨z - ψ i 0, mem_closedBall_zero_iff.2 (by linarith), rfl⟩, ?_⟩
    rw [hlθ i _ hz, add_sub_cancel]
  refine ⟨φ₀.trans E, fun i => ψ i 0, fun _ => l, isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 hφ₀).trans ((isOrientedDiffeo_iff.1 hΦ).trans
    (isOrientedDiffeo_iff.1 hθ))), ?_, ?_, fun z hz hz' => ?_,
    fun i j hij => ?_, fun i => ⟨hl0, fun z hz => ?_, ?_, ?_, fun z hz => ?_⟩⟩
  · have hsub : ∀ {z : ℂ}, z ∉ closedBall (0 : ℂ) 1 → E z = z := fun hz => hE _ fun h1 =>
      hz (ball_subset_closedBall (ball_subset_ball (by norm_num) h1))
    rw [show φ₀.trans E '' closedBall 0 1 = E '' (φ₀ '' closedBall 0 1) from image_comp E φ₀ _,
      hball]
    refine Subset.antisymm ?_ fun z hz => ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    · rintro _ ⟨w, hw, rfl⟩
      by_contra h1
      rw [E.injective (hsub h1)] at h1
      exact h1 hw
    · by_contra h1
      have h2 := hsub h1
      rw [E.apply_symm_apply] at h2
      exact h1 (h2 ▸ hz)
  · rw [Homeomorph.trans_apply, hstar, hE _ (by norm_num)]
  · have h1 := hE z fun h1 => hz'.not_gt (mem_ball_zero_iff.1 h1)
    rw [← hends z hz hz', show φ₀.trans E '' D.curves.support =
      E '' (φ₀ '' D.curves.support) from image_comp E φ₀ _]
    conv_lhs => rw [← h1, E.injective.mem_set_image]
  · exact ((disjoint_image_iff θ.injective).2 (hrd hij)).mono (hround i) (hround j)
  · obtain ⟨w, hw, rfl⟩ := hround i hz
    rw [hθΘ]
    exact hΘ.mapsTo 1 (hrin i hw)
  · rw [show φ₀.trans E '' D.disc i.succ = E '' (φ₀ '' D.disc i.succ) from
      image_comp E φ₀ _, ← hdisc]
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      have h1 : ‖h w‖ ≤ l := by
        rw [hh1 w hw, norm_smul, Real.norm_of_nonneg hl0.le]
        exact mul_le_of_le_one_right hl0.le hw
      rw [hEψ i w (hw.trans hr1.le) (by linarith), mem_closedBall, dist_self_add_left]
      exact h1
    · intro hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖l⁻¹ • (z - ψ i 0)‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le]
        exact inv_mul_le_one_of_le₀ hz hl0.le
      refine ⟨_, ⟨l⁻¹ • (z - ψ i 0), mem_closedBall_zero_iff.2 h1, rfl⟩, ?_⟩
      have h2 := hh1 _ h1
      rw [smul_inv_smul₀ hl0.ne'] at h2
      rw [hEψ i _ (h1.trans hr1.le) (by rw [h2]; linarith), h2, add_sub_cancel]
  · rw [← hQs i]
    change E (ψ i (-Complex.I)) = _
    have h1 : h (-Complex.I) = l • -Complex.I := hh1 _ (by simp)
    rw [hEψ i _ (by simpa using hr1.le) (by
      rw [h1, norm_smul, norm_neg, Complex.norm_I, Real.norm_of_nonneg hl0.le]
      linarith), h1]
    simp [sub_eq_add_neg]
  · obtain ⟨hz1, hz2⟩ := hz
    rw [mem_closedBall, dist_eq_norm] at hz1
    rw [mem_ball, dist_eq_norm, not_lt] at hz2
    obtain ⟨w, hw⟩ := h.surjective (z - ψ i 0)
    have hw1 : 1 ≤ ‖w‖ := by
      by_contra h1
      rw [← hw, hh1 w (not_le.1 h1).le, norm_smul, Real.norm_of_nonneg hl0.le] at hz2
      exact hz2.not_gt (mul_lt_of_lt_one_right hl0 (not_le.1 h1))
    have hwr : ‖w‖ ≤ r := by
      by_contra h1
      rw [← hw, hhr w (not_le.1 h1).le] at hz1
      linarith
    have hzw : z = (φ₀.trans E) (D.chart i.succ (Q i w)) := by
      change z = E (ψ i w)
      rw [hEψ i w hwr (by rwa [hw]), hw, add_sub_cancel]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨m, hm, hmw⟩ := hhm w
    rw [← hw, hmw, Complex.real_smul, mul_mem_cone_iff hm, hzw,
      (φ₀.trans E).injective.mem_set_image]
    have h1 := hrB i (angleLog w).im (by rw [angleLog_im]; exact Real.log_nonneg hw1)
      (by rw [angleLog_im]; exact Real.log_le_log (by linarith) hwr) _ (angleLog_re_mem w)
    rwa [← polar_mem_cone_iff (angleLog_re_mem w), Complex.eta, polar_angleLog hw0] at h1

end Position

end FurtherNotions.PlanarIsotopy
