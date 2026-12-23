/-
The Mordell integral of the knot `5₂` is the Borel sum along every ray.
-/
import Canon.KnotResurgence.Proofs.Continuation.Segments
import Canon.Lemmas.FurtherNotions.GukovManolescu.SecantIntegral
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.MordellSum

/-!
# The Borel sums of a Mordell integral along all rays

The series with the coefficients `∫ ((4 t² + 9) / 8) ^ k / k! dt / cosh (π t)` has a Borel transform
that continues to the plane cut along a part of the positive axis: at `ζ = -v²` it is the mean over
the circle of `exp (3 i v sin φ / √2) / cosh (v cos φ / √2)`, up to a factor.  The growth is that of
an exponential of `√|ζ|`, so its Borel sum at `h < 0`, a Mordell integral, is the same along all
rays at an angle less than `π / 2` to the negative axis.

* `FurtherNotions.BorelRay.circleMean`: the continuation, in the variable `v = √(-ζ)`.
* `FurtherNotions.BorelRay.hasBorelSumAlong_mordell`: the Borel sum along all these rays.
-/

open MeasureTheory Complex Filter Set
open Disproofs.GukovManolescu
open scoped Topology Interval

namespace FurtherNotions.BorelRay

/-- The mean over the circle that continues the Borel transform, in the variable `√(-ζ)`. -/
noncomputable def circleMean (v : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, cexp ((3 / √2 * Real.sin (2 * Real.pi * u) : ℝ) * v * I) /
    cosh ((Real.cos (2 * Real.pi * u) / √2 : ℝ) * v)

/-- The hyperbolic cosine is at least `1` where the real part dominates. -/
theorem one_le_norm_cosh {z : ℂ} (hz : |z.im| ≤ |z.re|) : 1 ≤ ‖cosh z‖ := by
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_cosh]
  have h1 : Real.sin z.im ^ 2 ≤ z.im ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have h2 : z.re ^ 2 ≤ Real.sinh z.re ^ 2 := by
    rw [← sq_abs (Real.sinh _), ← sq_abs z.re, Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  have h3 : z.im ^ 2 ≤ z.re ^ 2 := sq_le_sq.2 hz
  nlinarith [Real.sin_sq_add_cos_sq z.im]

/-- The hyperbolic cosine has no zero in the strip around the real axis. -/
theorem cosh_ne_zero {z : ℂ} (hz : |z.im| < Real.pi / 2) : cosh z ≠ 0 := by
  intro h
  have h1 := normSq_cosh z
  rw [h, map_zero] at h1
  have h2 := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hz).1, (abs_lt.1 hz).2⟩
  nlinarith [sq_nonneg (Real.sinh z.re)]

/-- The open set on which the mean over the circle is holomorphic. -/
def circleDomain : Set ℂ := {v | |v.im| < 2 ∨ v.re ≠ 0}

/-- The domain is open. -/
theorem isOpen_circleDomain : IsOpen circleDomain := by
  refine IsOpen.union (s₁ := {v : ℂ | |v.im| < 2}) (s₂ := {v : ℂ | v.re ≠ 0}) ?_ ?_
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_ne_fun continuous_re continuous_const

/-- The factor of the denominators. -/
theorem abs_cos_div_sqrt_le (x : ℝ) : |Real.cos x / √2| ≤ 3 / 4 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]
  refine (Real.abs_cos_le_one x).trans ?_
  have : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- The denominators do not vanish on the domain. -/
theorem cosh_circle_ne_zero {v : ℂ} (hv : v ∈ circleDomain) {c : ℝ} (hc : |c| ≤ 3 / 4) :
    cosh (c * v) ≠ 0 := by
  rcases hv with h | h
  · refine cosh_ne_zero ?_
    rw [im_ofReal_mul, abs_mul]
    have := Real.pi_gt_three
    nlinarith [abs_nonneg v.im, abs_nonneg c]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    intro h4
    have h5 := normSq_cosh (c * v)
    rw [h4, map_zero, re_ofReal_mul] at h5
    have h6 := sq_pos_of_ne_zero (Real.sinh_ne_zero.2 (mul_ne_zero hc h))
    nlinarith [sq_nonneg (Real.cos ((c : ℂ) * v).im)]

/-- The mean over the circle is holomorphic on the domain. -/
theorem differentiableOn_circleMean : DifferentiableOn ℂ circleMean circleDomain := by
  refine ConjectureProofs.Resurgence.differentiableOn_intervalIntegral isOpen_circleDomain ?_ ?_
  · refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    exact cosh_circle_ne_zero hp.1 (abs_cos_div_sqrt_le _)
  · intro t _
    refine DifferentiableOn.div (Differentiable.differentiableOn (by fun_prop))
      (Differentiable.differentiableOn (by fun_prop)) fun v hv => ?_
    exact cosh_circle_ne_zero hv (abs_cos_div_sqrt_le _)

/-- The growth of the mean in the sector around the real axis. -/
theorem norm_circleMean_le {v : ℂ} (hv : |v.im| ≤ |v.re|) :
    ‖circleMean v‖ ≤ Real.exp (3 * ‖v‖) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (3 * ‖v‖))
    fun u _ => ?_).trans_eq (by simp)
  have h1 : 1 ≤ ‖cosh ((Real.cos (2 * Real.pi * u) / √2 : ℝ) * v)‖ := by
    refine one_le_norm_cosh ?_
    rw [im_ofReal_mul, re_ofReal_mul, abs_mul, abs_mul]
    gcongr
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) h1).trans ?_
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul]
  have h2 : |3 / √2| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    refine div_le_self (by norm_num) ?_
    exact Real.one_le_sqrt.2 (by norm_num)
  nlinarith [Real.abs_sin_le_one (2 * Real.pi * u), abs_nonneg (Real.sin (2 * Real.pi * u)),
    abs_nonneg (3 / √2)]

/-- The mean over the circle of an exponential of a trigonometric sum. -/
theorem integral_exp_circle (a b : ℝ) :
    ∫ u in (0 : ℝ)..1, cexp ((a * Real.sin (2 * Real.pi * u) +
      b * Real.cos (2 * Real.pi * u) : ℝ) * I) =
    ((Real.pi⁻¹ * ∫ θ in Ioc 0 Real.pi, Real.cos (√(a ^ 2 + b ^ 2) * Real.sin θ) : ℝ) : ℂ) := by
  set w : ℂ := a + b * I with hw
  have hρ : ‖w‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hw]
    simp
  set ρ := √(a ^ 2 + b ^ 2)
  have ha : a = ρ * Real.cos w.arg := by
    rw [← hρ, Complex.norm_mul_cos_arg, hw]; simp
  have hb : b = ρ * Real.sin w.arg := by
    rw [← hρ, Complex.norm_mul_sin_arg, hw]; simp
  set f : ℝ → ℂ := fun x => cexp ((ρ * Real.sin x : ℝ) * I) with hf
  have hper : Function.Periodic f (2 * Real.pi) := fun x => by
    simp only [hf, Real.sin_add_two_pi]
  have hcont : Continuous f := by fun_prop
  have h1 : ∀ u : ℝ, cexp ((a * Real.sin (2 * Real.pi * u) +
      b * Real.cos (2 * Real.pi * u) : ℝ) * I) = f (2 * Real.pi * u + w.arg) := fun u => by
    rw [hf]
    beta_reduce
    rw [Real.sin_add, ha, hb]
    congr 3
    ring
  simp only [h1]
  rw [intervalIntegral.integral_comp_mul_add f (by positivity), mul_zero, zero_add, mul_one,
    add_comm (2 * Real.pi), hper.intervalIntegral_add_eq w.arg 0, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h2 : ∫ x in Real.pi..2 * Real.pi, f x = ∫ x in (0 : ℝ)..Real.pi, f (x + Real.pi) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, two_mul]
  rw [h2, ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_of_le
      Real.pi_pos.le, ofReal_mul, ← intervalIntegral.integral_ofReal]
  have h3 : ∀ x : ℝ,
      f x + f (x + Real.pi) = 2 * ((Real.cos (ρ * Real.sin x) : ℝ) : ℂ) := fun x => by
    simp only [hf, Real.sin_add_pi]
    rw [ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  simp only [h3]
  rw [intervalIntegral.integral_const_mul, Complex.real_smul]
  push_cast
  field_simp

/-- The reciprocal of the hyperbolic cosine as a Fourier transform. -/
theorem integral_exp_sechMeasure (x : ℝ) :
    ∫ t, cexp ((2 * x * t : ℝ) * I) ∂sechMeasure = sechMass / cosh x := by
  have h := charFun_sechMeasure_mul x
  rw [charFun_apply_real] at h
  have h1 : cosh (x : ℂ) ≠ 0 := cosh_ne_zero (by simp [Real.pi_pos])
  have h2 : (cexp (2 * x) + 1 : ℂ) = 2 * cexp x * cosh x := by
    rw [cosh, two_mul, exp_add, exp_neg]
    field_simp [exp_ne_zero]
  rw [h2] at h
  rw [eq_div_iff h1]
  have h3 : (2 * cexp x : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (exp_ne_zero _)
  refine mul_left_cancel₀ h3 ?_
  have h4 : ∀ t : ℝ, ((2 * x * t : ℝ) : ℂ) * I = ((2 * x : ℝ) : ℂ) * t * I := fun t => by
    push_cast; ring
  simp only [h4]
  push_cast at h ⊢
  linear_combination h

/-- On the real axis the mean over the circle is the function that gives the Borel transform. -/
theorem circleMean_ofReal (y : ℝ) :
    (Real.pi * sechMass : ℝ) * circleMean y = discFunction (I * y) := by
  set F : ℝ → ℝ → ℂ := fun u t => cexp ((3 / √2 * y * Real.sin (2 * Real.pi * u) +
    √2 * t * y * Real.cos (2 * Real.pi * u) : ℝ) * I) with hF
  have hFc : Continuous (Function.uncurry F) := by fun_prop
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h1 : ∀ u : ℝ, (sechMass : ℂ) * (cexp ((3 / √2 * Real.sin (2 * Real.pi * u) : ℝ) * y * I) /
      cosh ((Real.cos (2 * Real.pi * u) / √2 : ℝ) * y)) = ∫ t, F u t ∂sechMeasure := fun u => by
    have h := integral_exp_sechMeasure (Real.cos (2 * Real.pi * u) / √2 * y)
    rw [ofReal_mul] at h
    rw [mul_div_left_comm, ← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [hF, ← exp_add]
    congr 1
    have h3 : 2 * (Real.cos (2 * Real.pi * u) / √2 * y) * t =
        √2 * t * y * Real.cos (2 * Real.pi * u) := by
      field_simp
      linear_combination -(Real.cos (2 * Real.pi * u) * y * t) * hsq
    rw [h3]
    push_cast
    ring
  have h4 : (sechMass : ℂ) * circleMean y = ∫ t, (∫ u in (0 : ℝ)..1, F u t) ∂sechMeasure := by
    rw [circleMean, ← intervalIntegral.integral_const_mul]
    simp only [h1, intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap (f := F) ?_
    refine Integrable.of_bound hFc.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hF]
    rw [norm_exp_ofReal_mul_I]
  rw [ofReal_mul, mul_assoc, h4, discFunction_I_mul]
  have h5 : ∀ t : ℝ, √((3 / √2 * y) ^ 2 + (√2 * t * y) ^ 2) = |y| * √((4 * t ^ 2 + 9) / 2) := by
    intro t
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg y)]
    congr 1
    rw [mul_pow, div_pow, hsq, mul_pow, mul_pow, hsq]
    ring
  have h6 : ∀ t : ℝ, ∫ u in (0 : ℝ)..1, F u t = ((Real.pi⁻¹ * ∫ θ in Ioc 0 Real.pi,
      Real.cos (|y| * √((4 * t ^ 2 + 9) / 2) * Real.sin θ) : ℝ) : ℂ) := fun t => by
    rw [← h5]
    exact integral_exp_circle _ _
  simp only [h6]
  rw [integral_complex_ofReal, ← ofReal_mul, integral_const_mul,
    mul_inv_cancel_left₀ Real.pi_ne_zero]
  congr 1
  rw [discMeasure, integral_prod]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [discVariable]
    rcases abs_choice y with h | h <;> rw [h]
    · rw [mul_assoc]
    · rw [neg_mul, neg_mul, Real.cos_neg, mul_assoc]
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable
      (by have := continuous_discVariable; fun_prop)) 1 (Eventually.of_forall fun ω => ?_)
    exact Real.abs_cos_le_one _

/-- The origin lies in the domain. -/
theorem zero_mem_circleDomain : (0 : ℂ) ∈ circleDomain := Or.inl (by simp)

/-- Near the origin the mean over the circle gives the Borel transform. -/
theorem eventually_circleMean_eq :
    ∀ᶠ v : ℂ in 𝓝 0, (Real.pi * sechMass : ℝ) * circleMean v = discFunction (I * v) := by
  have h1 : AnalyticAt ℂ (fun v => ((Real.pi * sechMass : ℝ) : ℂ) * circleMean v) 0 :=
    analyticAt_const.mul (differentiableOn_circleMean.analyticAt
      (isOpen_circleDomain.mem_nhds zero_mem_circleDomain))
  have h2 : AnalyticAt ℂ (fun v : ℂ => discFunction (I * v)) 0 :=
    (analyticAt_discFunction (z := I * 0) (by simp)).fun_comp (by fun_prop)
  refine (h1.frequently_eq_iff_eventually_eq h2).1 ?_
  have h3 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact_mod_cast (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · have : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      exact ofReal_ne_zero.2 this
  exact h3.frequently (Frequently.of_forall fun n => circleMean_ofReal _)

/-- The principal square root of a point of the right half-plane has the larger real part. -/
theorem abs_im_cpow_half_lt {z : ℂ} (hz : 0 < z.re) :
    |(z ^ (1 / 2 : ℂ)).im| < |(z ^ (1 / 2 : ℂ)).re| := by
  set w := z ^ (1 / 2 : ℂ) with hw
  have h1 : w ^ 2 = z := by
    rw [hw, one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]
  have h2 : w.re ^ 2 - w.im ^ 2 = z.re := by
    rw [← h1, sq w, mul_re]; ring
  exact sq_lt_sq.1 (by linarith)

/-- **The Mordell integral is the Borel sum along every ray** that makes an angle less than `π / 2`
with the negative axis. -/
theorem hasBorelSumAlong_mordell (c : ℝ) {h θ : ℝ} (hh : h < 0) (hθ : |θ| < Real.pi / 2) :
    PowerSeries.HasBorelSumAlong (PowerSeries.mk fun k : ℕ =>
        ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ))
      (h : ℂ) θ ((c * ∫ t : ℝ, Real.exp (h * ((4 * t ^ 2 + 9) / 8)) ∂sechMeasure : ℝ) : ℂ) := by
  set G : ℂ → ℂ := fun ξ => (c * sechMass : ℝ) * circleMean ((-ξ) ^ (1 / 2 : ℂ)) with hG
  have hsq : ∀ ξ : ℂ, ((-ξ) ^ (1 / 2 : ℂ)) ^ 2 = -ξ := fun ξ => by
    rw [one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hser : HasFPowerSeriesAt G (PowerSeries.borelSeries (PowerSeries.mk fun k : ℕ =>
      ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ)))
        0 := by
    rw [PowerSeries.LogLaplace.hasFPowerSeriesAt_iff_hasSum]
    have hI : Tendsto (fun v : ℂ => I * v) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun v : ℂ => I * v).tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_circleMean_eq.and (hI.eventually hasSum_discFunction))
    refine Metric.eventually_nhds_iff.2 ⟨ε ^ 2, by positivity, fun {ξ} hξ => ?_⟩
    have hw : dist ((-ξ) ^ (1 / 2 : ℂ)) 0 < ε := by
      rw [dist_zero_right] at hξ ⊢
      rw [← norm_neg ξ, ← hsq ξ, norm_pow] at hξ
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hξ
    obtain ⟨h1, h2⟩ := hball hw
    have h3 := h2.mul_left (c * (Real.pi : ℂ)⁻¹)
    have h4 : c * (Real.pi : ℂ)⁻¹ * discFunction (I * (-ξ) ^ (1 / 2 : ℂ)) = G ξ := by
      rw [← h1, hG]
      push_cast
      field_simp
    rw [h4] at h3
    refine h3.congr_fun fun k => ?_
    rw [mul_pow, I_sq, hsq, neg_mul, one_mul, neg_neg, PowerSeries.coeff_mk]
    push_cast
    field_simp
  have hre : ∀ z : ℂ, 0 < z.re → 0 < (-(z * h)).re := fun z hz => by
    rw [neg_re, re_mul_ofReal]
    nlinarith
  refine hasBorelSumAlong_of_hasBorelSum (G := G) (A := |c * sechMass|) (B := 3 * √(-h)) hser
    (fun z hz => ?_) (fun z hz => ?_) (hasBorelSum_mordell c hh) hθ
  · have h1 : AnalyticAt ℂ (fun ξ : ℂ => (-ξ) ^ (1 / 2 : ℂ)) (z * h) :=
      analyticAt_id.neg.cpow analyticAt_const (mem_slitPlane_iff.2 (Or.inl (hre z hz)))
    refine analyticAt_const.mul (AnalyticAt.fun_comp ?_ h1)
    exact differentiableOn_circleMean.analyticAt
      (isOpen_circleDomain.mem_nhds (Or.inr (abs_pos.1
        ((abs_nonneg _).trans_lt (abs_im_cpow_half_lt (hre z hz))))))
  · rw [hG]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_circleMean_le (abs_im_cpow_half_lt (hre z hz)).le).trans_eq ?_
    congr 1
    have h1 : ‖(-(z * h)) ^ (1 / 2 : ℂ)‖ = √(-h) * √‖z‖ := by
      rw [← Real.sqrt_mul (neg_pos.2 hh).le, eq_comm, Real.sqrt_eq_iff_eq_sq
        (mul_nonneg (neg_pos.2 hh).le (norm_nonneg _)) (norm_nonneg _), ← norm_pow, hsq, norm_neg,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hh, mul_comm]
    rw [h1, mul_assoc]

end FurtherNotions.BorelRay
