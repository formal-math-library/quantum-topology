/-
Borel sums do not change when the ray turns through a sector without singularities.
-/
import Canon.Lemmas.KnotResurgence.LogLaplace
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Turning the ray of a Borel sum

If the Borel transform of a series continues analytically to the half-plane around the ray of `τ`,
with a growth there of at most `exp (B √|z|)`, then the Laplace integrals along all rays in that
half-plane converge to the same value.

* `FurtherNotions.BorelRay.norm_integral_ray_sub_ray_le`: integrals along two radii of a sector differ
  by at most the length of the arc times the bound of the integrand on it.
* `FurtherNotions.BorelRay.integral_ray_eq`: integrals along two rays of a function that decays between
  them agree.
* `FurtherNotions.BorelRay.hasBorelSumAlong_of_hasBorelSum`: the sum along the ray of `τ` is the sum
  along every ray at an angle less than `π / 2` to it.
-/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Interval

namespace FurtherNotions.BorelRay

/-- The integrals of a holomorphic function along two radii of a sector differ by at most the
length of the arc times the bound on the arc. -/
theorem norm_integral_ray_sub_ray_le {K : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < r₀ → DifferentiableAt ℂ K z) {R α β C : ℝ} (hR : 0 ≤ R)
    (hα : |α| < Real.pi / 2) (hβ : |β| < Real.pi / 2)
    (hC : ∀ φ ∈ [[α, β]], ‖K (R * Circle.exp φ)‖ ≤ C) :
    ‖(∫ t in (0 : ℝ)..R, (Circle.exp β : ℂ) * K (t * Circle.exp β)) -
      ∫ t in (0 : ℝ)..R, (Circle.exp α : ℂ) * K (t * Circle.exp α)‖ ≤ R * C * |β - α| := by
  obtain ⟨θ, hθ0, hθ, hαθ, hβθ⟩ :
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi / 2 ∧ |α| ≤ θ ∧ |β| ≤ θ :=
    ⟨max |α| |β|, (abs_nonneg α).trans (le_max_left _ _), max_lt hα hβ, le_max_left _ _,
      le_max_right _ _⟩
  have hmemθ : ∀ φ ∈ [[α, β]], |φ| ≤ θ := fun φ hφ => by
    have h1 : [[α, β]] ⊆ Icc (-θ) θ :=
      uIcc_subset_Icc (abs_le.1 hαθ) (abs_le.1 hβθ)
    exact abs_le.2 (h1 hφ)
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  -- a disc that contains the sector and lies where `K` is holomorphic
  set M : ℝ := R / (2 * Real.cos θ) + 1 with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  set ε : ℝ := min 1 (r₀ ^ 2 / (2 * M + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (2 * M + 1) ≤ r₀ ^ 2 := by
    have := min_le_right 1 (r₀ ^ 2 / (2 * M + 1))
    rwa [← hε, le_div_iff₀ (by positivity)] at this
  have hnorm : ∀ z : ℂ, ‖z - M‖ ^ 2 = ‖z‖ ^ 2 - 2 * M * z.re + M ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring
  have hball : ∀ z ∈ ball (M : ℂ) (M + ε), DifferentiableAt ℂ K z := by
    intro z hz
    refine hK z ?_
    rcases lt_or_ge 0 z.re with h | h
    · exact Or.inl h
    · right
      rw [mem_ball, dist_eq_norm] at hz
      have h1 : ‖z - M‖ ^ 2 < (M + ε) ^ 2 := by gcongr
      rw [hnorm] at h1
      have h2 : ‖z‖ ^ 2 < r₀ ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hr₀.le h2
  obtain ⟨P, hP⟩ := DifferentiableOn.isExactOn_ball
    (f := K) (c := (M : ℂ)) (r := M + ε) fun z hz => (hball z hz).differentiableWithinAt
  have hmem : ∀ φ : ℝ, |φ| ≤ θ → ∀ t ∈ Icc 0 R,
      ((t : ℂ) * Circle.exp φ) ∈ ball (M : ℂ) (M + ε) := by
    intro φ hφ t ht
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    have hcφ : Real.cos θ ≤ Real.cos φ := by
      rw [← Real.cos_abs φ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ
    have hre : ((t : ℂ) * Circle.exp φ).re = t * Real.cos φ := by
      rw [re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
    rw [hnorm, hre, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : R ≤ 2 * M * Real.cos θ := by
      have : R / (2 * Real.cos θ) ≤ M := by rw [hM]; linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h2 : t ≤ 2 * M * Real.cos φ := by nlinarith [ht.2]
    nlinarith [ht.1]
  have hint : ∀ φ : ℝ, |φ| ≤ θ → (∫ t in (0 : ℝ)..R, (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) =
      P (R * Circle.exp φ) - P 0 := by
    intro φ hφ
    have hd : ∀ t ∈ [[0, R]], HasDerivAt (fun t : ℝ => P (t * Circle.exp φ))
        ((Circle.exp φ : ℂ) * K (t * Circle.exp φ)) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have h1 := hP _ (hmem φ hφ t ht)
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Circle.exp φ) (1 * (Circle.exp φ : ℂ)) t :=
        (hasDerivAt_id t).ofReal_comp.mul_const _
      have h3 := h1.comp t h2
      rwa [one_mul, mul_comm] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp
    · refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [uIcc_of_le hR] at ht
      exact continuousAt_const.mul
        (((hball _ (hmem φ hφ t ht)).continuousAt).comp_of_eq (by fun_prop) rfl)
  rw [hint α hαθ, hint β hβθ, sub_sub_sub_cancel_right]
  -- the arc
  have harc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := R * C)
    (f := fun φ : ℝ => P (R * Circle.exp φ))
    (f' := fun φ : ℝ => (R * Circle.exp φ * I : ℂ) * K (R * Circle.exp φ)) (s := [[α, β]])
    (x := α) (y := β) (fun φ hφ => HasDerivAt.hasDerivWithinAt ?_) (fun φ hφ => ?_)
    (convex_uIcc α β) left_mem_uIcc right_mem_uIcc
  · simpa [Real.norm_eq_abs] using harc
  · have h1 := hP _ (hmem φ (hmemθ φ hφ) R ⟨hR, le_rfl⟩)
    have h2 : HasDerivAt (fun φ : ℝ => (R : ℂ) * Circle.exp φ) (R * Circle.exp φ * I : ℂ) φ := by
      have h3 : HasDerivAt (fun φ : ℝ => cexp (φ * I)) (cexp (φ * I) * (1 * I)) φ :=
        ((hasDerivAt_id φ).ofReal_comp.mul_const I).cexp
      simp only [Circle.coe_exp]
      have h4 := h3.const_mul (R : ℂ)
      rwa [one_mul, ← mul_assoc] at h4
    have h3 := h1.comp φ h2
    rwa [mul_comm] at h3
  · rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_I, mul_one, mul_one,
      Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hC φ hφ) hR

/-- The integral along a radius of a sector differs from that along the real radius by at most the
length of the arc times the bound on the arc. -/
theorem norm_integral_ray_sub_le {K : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < r₀ → DifferentiableAt ℂ K z) {R θ C : ℝ} (hR : 0 ≤ R)
    (hθ : |θ| < Real.pi / 2) (hC : ∀ φ : ℝ, |φ| ≤ |θ| → ‖K (R * Circle.exp φ)‖ ≤ C) :
    ‖(∫ t in (0 : ℝ)..R, (Circle.exp θ : ℂ) * K (t * Circle.exp θ)) -
      ∫ t in (0 : ℝ)..R, K t‖ ≤ R * C * |θ| := by
  have h := norm_integral_ray_sub_ray_le hr₀ hK (α := 0) hR (by simp [Real.pi_pos]) hθ
    fun φ hφ => hC φ (by simpa using abs_sub_left_of_mem_uIcc hφ)
  simpa using h

/-- **Integrals along two rays agree** when the function is holomorphic in the half-plane that
contains them and decays on the arcs between them. -/
theorem integral_ray_eq {K : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < r₀ → DifferentiableAt ℂ K z) {α β : ℝ}
    (hα : |α| < Real.pi / 2) (hβ : |β| < Real.pi / 2) {C : ℝ → ℝ}
    (hC : ∀ᶠ R : ℝ in atTop, ∀ φ ∈ [[α, β]], ‖K (R * Circle.exp φ)‖ ≤ C R)
    (hlim : Tendsto (fun R : ℝ => R * C R) atTop (𝓝 0))
    (hiα : IntegrableOn (fun t : ℝ => (Circle.exp α : ℂ) * K (t * Circle.exp α)) (Ioi 0))
    (hiβ : IntegrableOn (fun t : ℝ => (Circle.exp β : ℂ) * K (t * Circle.exp β)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (Circle.exp α : ℂ) * K (t * Circle.exp α) =
      ∫ t in Ioi (0 : ℝ), (Circle.exp β : ℂ) * K (t * Circle.exp β) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hiα tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 hiβ tendsto_id
  refine (sub_eq_zero.1 (tendsto_nhds_unique (h2.sub h1) ?_)).symm
  refine squeeze_zero_norm' (a := fun R : ℝ => R * C R * |β - α|) ?_ ?_
  · filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with R h hR
    exact norm_integral_ray_sub_ray_le hr₀ hK hR hα hβ h
  · simpa using hlim.mul_const |β - α|

/-- **Turning the ray.**  If the Borel transform continues analytically to the half-plane around the
ray of `τ` and grows there at most like `exp (B √|z|)`, then the Borel sum at `τ` is the sum along
every ray of that half-plane. -/
theorem hasBorelSumAlong_of_hasBorelSum {f : PowerSeries ℂ} {τ s : ℂ} {G : ℂ → ℂ} {A B : ℝ}
    (hG : HasFPowerSeriesAt G (PowerSeries.borelSeries f) 0)
    (hd : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ G (z * τ))
    (hb : ∀ z : ℂ, 0 < z.re → ‖G (z * τ)‖ ≤ A * Real.exp (B * √‖z‖))
    (hs : PowerSeries.HasBorelSum f τ s) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    PowerSeries.HasBorelSumAlong f τ θ s := by
  have hcosφ : ∀ φ : ℝ, |φ| ≤ |θ| → Real.cos θ ≤ Real.cos φ := fun φ hφ => by
    rw [← Real.cos_abs θ, ← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ
  have hcos : 0 < Real.cos θ := by
    have := abs_lt.1 hθ
    exact Real.cos_pos_of_mem_Ioo ⟨this.1, this.2⟩
  have hre : ∀ t φ : ℝ, ((t : ℂ) * Circle.exp φ).re = t * Real.cos φ := fun t φ => by
    rw [re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb 1 (by simp))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have han : ∀ φ : ℝ, |φ| ≤ |θ| → ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ G (t * Circle.exp φ * τ) := by
    intro φ hφ t ht
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hG.analyticAt
    · exact hd _ (by rw [hre]; exact mul_pos ht (hcos.trans_le (hcosφ φ hφ)))
  refine ⟨G, hG, han θ le_rfl, ?_⟩
  set K : ℂ → ℂ := fun z => cexp (-z) * G (z * τ) with hKdef
  -- the integrals along the ray of `τ`
  have h0 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, K t) atTop (𝓝 s) := by
    obtain ⟨g, hg, ha, hlim⟩ := hs
    simp only [Circle.exp_zero, Circle.coe_one, mul_one, one_mul] at ha hlim
    have he : g =ᶠ[𝓝 0] G := by
      filter_upwards [PowerSeries.LogLaplace.hasFPowerSeriesAt_iff_hasSum.mp hg,
        PowerSeries.LogLaplace.hasFPowerSeriesAt_iff_hasSum.mp hG] with z hz hz'
      exact hz.unique hz'
    have hc : Continuous fun t : ℝ => (t : ℂ) * τ := by fun_prop
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := g) (g := G)
      (by rintro z ⟨t, ht, rfl⟩; exact ha t ht)
      (by rintro z ⟨t, ht, rfl⟩; simpa using han 0 (by simp) t ht)
      (isPreconnected_Ici.image _ hc.continuousOn) ⟨0, Set.self_mem_Ici, by simp⟩ he
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hR] at ht
    simp only [hKdef, heq ⟨t, ht.1, rfl⟩]
  -- where the integrand is holomorphic
  obtain ⟨r₀, hr₀, hnear⟩ : ∃ r₀ > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r₀ → DifferentiableAt ℂ G (z * τ) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ G w := hG.analyticAt.eventually_analyticAt
    have h2 : Tendsto (fun z : ℂ => z * τ) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun z : ℂ => z * τ).tendsto 0
    obtain ⟨r₀, hr₀, h⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h1)
    exact ⟨r₀, hr₀, fun z hz => (h (by simpa using hz)).differentiableAt⟩
  have hK : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < r₀ → DifferentiableAt ℂ K z := by
    intro z hz
    have h1 : DifferentiableAt ℂ G (z * τ) := hz.elim (fun h => (hd z h).differentiableAt) (hnear z)
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cexp (-z)) z).mul
      (h1.comp z (by fun_prop))
  have hdiff : Tendsto (fun R : ℝ => (∫ t in (0 : ℝ)..R,
      (Circle.exp θ : ℂ) * K (t * Circle.exp θ)) - ∫ t in (0 : ℝ)..R, K t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ =>
      R * (A * Real.exp (B * √R - R * Real.cos θ)) * |θ|) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine norm_integral_ray_sub_le hr₀ hK hR.le hθ fun φ hφ => ?_
      have hpos : 0 < ((R : ℂ) * Circle.exp φ).re := by
        rw [hre]; exact mul_pos hR (hcos.trans_le (hcosφ φ hφ))
      have hn : ‖(R : ℂ) * Circle.exp φ‖ = R := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have h1 := hb _ hpos
      rw [hn] at h1
      rw [hKdef]
      beta_reduce
      rw [norm_mul, Complex.norm_exp, neg_re, hre, sub_eq_add_neg, Real.exp_add, mul_comm]
      have h2 : Real.exp (-(R * Real.cos φ)) ≤ Real.exp (-(R * Real.cos θ)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hcosφ φ hφ) hR.le))
      calc _ ≤ A * Real.exp (B * √R) * Real.exp (-(R * Real.cos θ)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hA (Real.exp_pos _).le)
        _ = _ := by ring
    · set c := Real.cos θ with hc
      have h1 : Tendsto (fun R : ℝ => R * Real.exp (-(c / 2 * R))) atTop (𝓝 0) := by
        have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (half_pos hcos))
        have h3 := h2.const_mul (c / 2)⁻¹
        rw [mul_zero] at h3
        refine h3.congr fun R => ?_
        simp only [Function.comp_apply, id, pow_one]
        field_simp
      have h4 := h1.const_mul (A * Real.exp (B ^ 2 / (2 * c)) * |θ|)
      rw [mul_zero] at h4
      refine squeeze_zero' ?_ ?_ h4
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        positivity
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have h5 : B * √R - R * c ≤ B ^ 2 / (2 * c) + -(c / 2 * R) := by
          have h6 : 0 ≤ (B - c * √R) ^ 2 / (2 * c) := by positivity
          have h7 : (B - c * √R) ^ 2 / (2 * c) = B ^ 2 / (2 * c) - B * √R + c / 2 * R := by
            field_simp
            linear_combination c ^ 2 * Real.sq_sqrt hR
          linarith
        have h8 := (Real.exp_le_exp.2 h5).trans_eq (Real.exp_add _ _)
        calc R * (A * Real.exp (B * √R - R * c)) * |θ|
            ≤ R * (A * (Real.exp (B ^ 2 / (2 * c)) * Real.exp (-(c / 2 * R)))) * |θ| := by gcongr
          _ = _ := by ring
  have := hdiff.add h0
  simp only [sub_add_cancel, zero_add] at this
  refine this.congr fun R => ?_
  simp only [hKdef, mul_assoc]

end FurtherNotions.BorelRay
