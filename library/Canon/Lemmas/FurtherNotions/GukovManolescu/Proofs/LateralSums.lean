/-
The lateral Borel sums of a knot `5₂` and the partial theta series.
-/
import Canon.Lemmas.FurtherNotions.GukovManolescu.Proofs.MordellRays
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Lateral Borel sums of a partial theta series

The coefficients `∫ (-(4 t² + 9) / 8) ^ k / k! dt / cosh (π t)` are those of a partial theta series
at `q = e ^ h`.  The Borel transform of their series continues to the plane cut along a part of the
negative axis: at `ζ = v²` it is the mean over the circle of `FurtherNotions.BorelRay.circleMean`.  In
polar coordinates its Laplace integral along a ray beside the negative axis is a Gaussian integral
of the secant, and the mean of the integrals on the two sides is the partial theta series.

* `FurtherNotions.BorelRay.laplace_circleMean`: the Laplace integral along a ray.
* `FurtherNotions.BorelRay.hasLateralBorelSum`: the two lateral Borel sums at `h < 0`.
* `FurtherNotions.BorelRay.tendsto_sum_mean`: their mean as a series.
-/

open Complex Filter MeasureTheory Set
open Disproofs.GukovManolescu
open scoped Topology Interval

namespace FurtherNotions.BorelRay

/-- The mean over the circle is an even function. -/
theorem circleMean_neg (v : ℂ) : circleMean (-v) = circleMean v := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun u : ℝ =>
    cexp ((3 / √2 * Real.sin (2 * Real.pi * u) : ℝ) * v * I) /
      cosh ((Real.cos (2 * Real.pi * u) / √2 : ℝ) * v)) 1
  rw [sub_zero, sub_self] at h
  rw [circleMean, circleMean, ← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h1 : 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u := by ring
  simp only [h1, Real.sin_two_pi_sub, Real.cos_two_pi_sub, mul_neg, cosh_neg, ofReal_neg, neg_mul]

/-- The mean over the circle depends on the square of the variable only. -/
theorem circleMean_congr {v w : ℂ} (h : v ^ 2 = w ^ 2) : circleMean v = circleMean w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · exact circleMean_neg w

/-- The mean over the circle, as an integral over the angle. -/
theorem integral_circle (v : ℂ) :
    ∫ ψ in Ioo (-Real.pi) Real.pi, cexp ((3 / √2 * Real.sin ψ : ℝ) * v * I) /
      cosh ((Real.cos ψ / √2 : ℝ) * v) = 2 * Real.pi * circleMean v := by
  set f : ℝ → ℂ := fun ψ => cexp ((3 / √2 * Real.sin ψ : ℝ) * v * I) /
    cosh ((Real.cos ψ / √2 : ℝ) * v) with hf
  have hper : Function.Periodic f (2 * Real.pi) := fun ψ => by
    simp only [hf, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have h1 : ∫ ψ in -Real.pi..Real.pi, f ψ = ∫ ψ in (0 : ℝ)..2 * Real.pi, f ψ := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have h2 : ∫ u in (0 : ℝ)..1, f (2 * Real.pi * u) =
      (2 * Real.pi)⁻¹ • ∫ ψ in (0 : ℝ)..2 * Real.pi, f ψ := by
    rw [intervalIntegral.integral_comp_mul_left f (by positivity), mul_zero, mul_one]
  have h3 : circleMean v = ∫ u in (0 : ℝ)..1, f (2 * Real.pi * u) := rfl
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    h1, h3, h2, real_smul]
  have := Real.pi_ne_zero
  push_cast
  field_simp

/-- An integral over the plane in polar coordinates, first over the angle. -/
theorem integral_polar {F : ℝ × ℝ → ℂ} (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => ∫ ψ in Ioo (-Real.pi) Real.pi,
        r • F (r * Real.cos ψ, r * Real.sin ψ)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), ∫ ψ in Ioo (-Real.pi) Real.pi,
        r • F (r * Real.cos ψ, r * Real.sin ψ) = ∫ p, F p := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn F).1
      hF.integrableOn
    rw [polarCoord_target] at h
    refine h.congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    simp only [det_fderivPolarCoordSymm, abs_of_pos (show 0 < p.1 from hp.1), polarCoord_symm_apply]
  rw [Measure.volume_eq_prod] at hint
  refine ⟨?_, ?_⟩
  · have h := hint
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    exact h.integral_prod_left
  · rw [← setIntegral_prod _ hint, ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm,
      polarCoord_target]
    simp only [polarCoord_symm_apply]

/-- **The Laplace integral of the mean over the circle** along a turned ray is a Gaussian integral
of the secant. -/
theorem laplace_circleMean {φ : ℝ} (hφ0 : Real.sin φ ≠ 0) (hφ : |φ| < Real.pi / 4) (a : ℝ) :
    IntegrableOn (fun t : ℝ => (Circle.exp φ : ℂ) ^ 2 * cexp (-(t * Circle.exp φ ^ 2)) *
        circleMean (I * a * (√t * Circle.exp φ))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Circle.exp φ : ℂ) ^ 2 * cexp (-(t * Circle.exp φ ^ 2)) *
        circleMean (I * a * (√t * Circle.exp φ)) =
        cexp (9 / 8 * a ^ 2) * (2 / √Real.pi) * secantIntegral (a / √2) φ := by
  set ω : ℂ := (Circle.exp φ : ℂ) with hω
  have hpi : (√Real.pi : ℂ) ^ 2 = Real.pi := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi0 : (√Real.pi : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hω0 : ω ≠ 0 := Circle.coe_ne_zero _
  have h2 : (√2 : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h20 : (√2 : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have hcos2 : 0 < Real.cos (2 * φ) := by
    have := abs_lt.1 hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos1 : 0 < Real.cos φ := by
    have := abs_lt.1 hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hω2 : (ω ^ 2).re = Real.cos (2 * φ) := by
    have h := re_sq_ray 1 φ
    rwa [ofReal_one, one_mul, one_pow, one_mul] at h
  -- the two factors of the integrand in the plane
  set F₁ : ℝ → ℂ := fun x => (√Real.pi : ℂ)⁻¹ * (ω * gaussSecant (a / √2) (x * ω)) with hF₁
  set F₂ : ℝ → ℂ := fun y => ω * (√Real.pi : ℂ)⁻¹ *
    cexp (-ω ^ 2 * (y : ℂ) ^ 2 + -(3 * a / √2 * ω) * y + 0) with hF₂
  have hi₁ : Integrable F₁ := (integrable_gaussSecant_ray hφ0 hφ _).const_mul _
  have hi₂ : Integrable F₂ :=
    (integrable_cexp_quadratic' (by simpa [hω2] using hcos2) _ _).const_mul _
  have hI₁ : ∫ x, F₁ x = 2 / √Real.pi * secantIntegral (a / √2) φ := by
    have heven : ∀ x : ℝ, F₁ (-x) = F₁ x := fun x => by
      simp only [hF₁, gaussSecant, ofReal_neg, neg_mul, mul_neg, cos_neg, neg_sq]
    have h1 : ∫ x in Iic (0 : ℝ), F₁ x = ∫ x in Ioi (0 : ℝ), F₁ x := by
      rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
      simp only [heven]
    rw [← intervalIntegral.integral_Iic_add_Ioi hi₁.integrableOn hi₁.integrableOn, h1, ← two_mul,
      hF₁, integral_const_mul, secantIntegral]
    ring
  have hI₂ : ∫ y, F₂ y = cexp (9 / 8 * a ^ 2) := by
    rw [hF₂, integral_const_mul, integral_cexp_quadratic (by simpa [hω2] using hcos2)]
    have h3 : (Real.pi / - -ω ^ 2 : ℂ) ^ (1 / 2 : ℂ) = √Real.pi / ω := by
      rw [neg_neg, ← hpi, ← div_pow, one_div, sq_cpow_two_inv]
      rw [div_eq_mul_inv, re_ofReal_mul, hω, ← Circle.coe_inv, ← Circle.exp_neg]
      refine mul_pos (Real.sqrt_pos.2 Real.pi_pos) ?_
      have h := re_ray 1 (-φ)
      rw [ofReal_one, one_mul, one_mul, Real.cos_neg] at h
      rwa [h]
    rw [h3]
    have h4 : (0 - (-(3 * a / √2 * ω)) ^ 2 / (4 * -ω ^ 2) : ℂ) = 9 / 8 * a ^ 2 := by
      field_simp
      rw [h2]
      ring
    rw [h4]
    field_simp
  have hpol := integral_polar (F := fun p => F₁ p.1 * F₂ p.2) (hi₁.mul_prod hi₂)
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫ ψ in Ioo (-Real.pi) Real.pi,
      r • (F₁ (r * Real.cos ψ) * F₂ (r * Real.sin ψ)) =
      (2 * r ^ ((2 : ℝ) - 1)) • (ω ^ 2 * cexp (-((r ^ (2 : ℝ) : ℝ) * ω ^ 2)) *
        circleMean (I * a * (√(r ^ (2 : ℝ)) * ω))) := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    rw [Real.rpow_two, Real.sqrt_sq hr'.le, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hpt : ∀ ψ : ℝ, r • (F₁ (r * Real.cos ψ) * F₂ (r * Real.sin ψ)) =
        r * (Real.pi : ℂ)⁻¹ * ω ^ 2 * cexp (-((r ^ 2 : ℝ) * ω ^ 2)) *
          (cexp ((3 / √2 * Real.sin ψ : ℝ) * (I * a * (r * ω)) * I) /
            cosh ((Real.cos ψ / √2 : ℝ) * (I * a * (r * ω)))) := fun ψ => by
      have h3 : cosh ((Real.cos ψ / √2 : ℝ) * (I * a * (r * ω))) =
          cos ((a / √2 : ℝ) * ((r * Real.cos ψ : ℝ) * ω)) := by
        rw [← cosh_mul_I]
        congr 1
        push_cast
        ring
      have h4 : cexp (-((r * Real.cos ψ : ℝ) * ω) ^ 2) *
          cexp (-ω ^ 2 * ((r * Real.sin ψ : ℝ) : ℂ) ^ 2 +
            -(3 * a / √2 * ω) * (r * Real.sin ψ : ℝ) + 0) =
          cexp (-((r ^ 2 : ℝ) * ω ^ 2)) *
            cexp ((3 / √2 * Real.sin ψ : ℝ) * (I * a * (r * ω)) * I) := by
        rw [← exp_add, ← exp_add]
        congr 1
        have h5 := Complex.sin_sq_add_cos_sq (ψ : ℂ)
        push_cast
        linear_combination (-(r ^ 2 * ω ^ 2 : ℂ)) * h5 -
          (3 / √2 * Complex.sin ψ * a * (r * ω)) * I_sq
      simp only [hF₁, hF₂, gaussSecant]
      rw [h3, real_smul, ← hpi]
      linear_combination (r * (√Real.pi : ℂ)⁻¹ ^ 2 * ω ^ 2 /
        cos ((a / √2 : ℝ) * ((r * Real.cos ψ : ℝ) * ω))) * h4
    simp only [hpt]
    rw [integral_const_mul, integral_circle, real_smul]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Ioi_comp_rpow_iff _ two_ne_zero, abs_two]
    exact hpol.1.congr_fun hinner measurableSet_Ioi
  · rw [← integral_comp_rpow_Ioi_of_pos two_pos, ← setIntegral_congr_fun measurableSet_Ioi hinner,
      hpol.2, Measure.volume_eq_prod, integral_prod_mul, hI₁, hI₂]
    ring

/-- The Gaussian integral of the secant that gives the Borel sum at `h` along the ray at the angle
`2 φ` to the negative axis. -/
noncomputable def lateralValue (h φ : ℝ) : ℂ :=
  cexp (-(9 / 8 * h)) * (2 / √Real.pi) * secantIntegral √(-h / 2) φ

/-- **The Borel sums along the rays beside the negative axis** of the series of the knot `5₂`. -/
theorem hasBorelSumAlong_secant (c : ℝ) {h θ : ℝ} (hh : h < 0) (hθ0 : θ ≠ 0)
    (hθ : |θ| < Real.pi / 2) :
    PowerSeries.HasBorelSumAlong (PowerSeries.mk fun k : ℕ =>
        ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) : ℝ) : ℂ))
      (h : ℂ) θ ((c * sechMass : ℝ) * lateralValue h (θ / 2)) := by
  set G : ℂ → ℂ := fun ξ => (c * sechMass : ℝ) * circleMean (ξ ^ (1 / 2 : ℂ)) with hG
  have hsq : ∀ ξ : ℂ, (ξ ^ (1 / 2 : ℂ)) ^ 2 = ξ := fun ξ => by
    rw [one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hser : HasFPowerSeriesAt G (PowerSeries.borelSeries (PowerSeries.mk fun k : ℕ =>
      ((c * ((k.factorial : ℝ)⁻¹ *
        ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) : ℝ) : ℂ))) 0 := by
    rw [PowerSeries.LogLaplace.hasFPowerSeriesAt_iff_hasSum]
    have hI : Tendsto (fun v : ℂ => I * v) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun v : ℂ => I * v).tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_circleMean_eq.and (hI.eventually hasSum_discFunction))
    refine Metric.eventually_nhds_iff.2 ⟨ε ^ 2, by positivity, fun {ξ} hξ => ?_⟩
    have hw : dist (ξ ^ (1 / 2 : ℂ)) 0 < ε := by
      rw [dist_zero_right] at hξ ⊢
      rw [← hsq ξ, norm_pow] at hξ
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hξ
    obtain ⟨h1, h2⟩ := hball hw
    have h3 := h2.mul_left (c * (Real.pi : ℂ)⁻¹)
    have h4 : c * (Real.pi : ℂ)⁻¹ * discFunction (I * ξ ^ (1 / 2 : ℂ)) = G ξ := by
      rw [← h1, hG]
      push_cast
      field_simp
    rw [h4] at h3
    refine h3.congr_fun fun k => ?_
    have h5 : ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure =
        (-1) ^ k * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact neg_pow _ _
    rw [mul_pow, I_sq, hsq, neg_mul, one_mul, neg_pow ξ, PowerSeries.coeff_mk, h5]
    push_cast
    field_simp
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    have h1 := abs_lt.1 hθ
    rcases lt_or_gt_of_ne hθ0 with h2 | h2
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hexp : (Circle.exp (θ / 2) : ℂ) ^ 2 = Circle.exp θ := by
    rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves]
  refine ⟨G, hser, fun t ht => ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht
    · simpa using hser.analyticAt
    have hsinθ : Real.sin θ ≠ 0 := by
      have h1 := abs_lt.1 hθ
      rcases lt_or_gt_of_ne hθ0 with h2 | h2
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt h2 (by linarith)).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)).ne'
    have him : ((t : ℂ) * Circle.exp θ * h).im ≠ 0 := by
      rw [im_mul_ofReal, im_ray]
      exact mul_ne_zero (mul_ne_zero ht.ne' hsinθ) hh.ne
    refine analyticAt_const.mul (AnalyticAt.fun_comp ?_
      (analyticAt_id.cpow analyticAt_const (mem_slitPlane_iff.2 (Or.inr him))))
    refine differentiableOn_circleMean.analyticAt
      (isOpen_circleDomain.mem_nhds (Or.inr fun h0 => him ?_))
    rw [← hsq (t * Circle.exp θ * h), sq, mul_im]
    rw [h0]
    ring
  · obtain ⟨h1, h2⟩ := laplace_circleMean hsin
      (by rw [abs_div, abs_two]; linarith : |θ / 2| < Real.pi / 4) √(-h)
    have h3 := (intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id).const_mul
      ((c * sechMass : ℝ) : ℂ)
    have ha : (√(-h) : ℂ) ^ 2 = -h := by
      rw [← ofReal_pow, Real.sq_sqrt (by linarith), ofReal_neg]
    have ha' : √(-h) / √2 = √(-h / 2) := (Real.sqrt_div (by linarith) 2).symm
    rw [h2, ha, ha', mul_neg, ← lateralValue] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [id, uIcc_of_le hR] at ht
    have h4 : circleMean (I * √(-h) * (√t * Circle.exp (θ / 2))) =
        circleMean ((t * Circle.exp θ * h : ℂ) ^ (1 / 2 : ℂ)) := by
      refine circleMean_congr ?_
      have h5 : (√t : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.1]
      rw [hsq, mul_pow, mul_pow, mul_pow, I_sq, ha, h5, hexp]
      ring
    rw [hexp, h4, hG]
    ring

/-- The sums along the rays on one side of the negative axis agree, so they are a lateral sum. -/
theorem hasLateralBorelSum (c : ℝ) {h : ℝ} (hh : h < 0) :
    PowerSeries.HasUpperLateralBorelSum (PowerSeries.mk fun k : ℕ =>
        ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) : ℝ) : ℂ))
      (h : ℂ) ((c * sechMass : ℝ) * lateralValue h (Real.pi / 8)) ∧
      PowerSeries.HasLowerLateralBorelSum (PowerSeries.mk fun k : ℕ =>
        ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, (-((4 * t ^ 2 + 9) / 8)) ^ k ∂sechMeasure) : ℝ) : ℂ))
      (h : ℂ) ((c * sechMass : ℝ) * lateralValue h (-(Real.pi / 8))) := by
  have hpi := Real.pi_pos
  have hpos : 0 < √(-h / 2) := Real.sqrt_pos.2 (by linarith)
  have hmem : Real.pi / 8 ∈ Ioo 0 (Real.pi / 4) := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by linarith)] with θ hθ
    rw [lateralValue, secantIntegral_eq hpos hmem (β := θ / 2)
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    exact hasBorelSumAlong_secant c hh hθ.1.ne' (by rw [abs_of_pos hθ.1]; exact hθ.2)
  · filter_upwards [Ioo_mem_nhdsLT (show -(Real.pi / 2) < (0 : ℝ) by linarith)] with θ hθ
    rw [lateralValue, secantIntegral_neg, secantIntegral_eq hpos hmem (β := -(θ / 2))
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ← secantIntegral_neg, neg_neg]
    exact hasBorelSumAlong_secant c hh hθ.2.ne (by rw [abs_of_neg hθ.2]; linarith [hθ.1])

/-- **The mean of the two lateral sums is a partial theta series.** -/
theorem tendsto_sum_mean {h : ℝ} (hh : h < 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        ((2 * (-1) ^ n * Real.exp (h * (n * (n + 1) / 2 - 1)) : ℝ) : ℂ)) atTop
      (𝓝 ((lateralValue h (Real.pi / 8) + lateralValue h (-(Real.pi / 8))) / 2)) := by
  have hpi := Real.pi_pos
  have hpos : 0 < √(-h / 2) := Real.sqrt_pos.2 (by linarith)
  have h1 := (tendsto_sum_partialTheta hpos (φ := Real.pi / 8)
    ⟨by linarith, by linarith⟩).const_mul (cexp (-(9 / 8 * h)) / √Real.pi)
  have hpi0 : (√Real.pi : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine (h1.congr fun N => ?_).trans_eq ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : h * (n * (n + 1) / 2 - 1) =
        -(9 / 8 * h) + -(((2 * n + 1) * √(-h / 2)) ^ 2 / 4) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [h2, Real.exp_add]
    push_cast
    field_simp
  · congr 1
    rw [lateralValue, lateralValue]
    field_simp

end FurtherNotions.BorelRay
