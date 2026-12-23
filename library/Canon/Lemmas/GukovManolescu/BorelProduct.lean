/-
Borel sums of the product of a series and a convergent series.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicTools
import Canon.Lemmas.KnotResurgence.LogLaplace
import Canon.Lemmas.FurtherNotions.GukovManolescu.ConvergentSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Borel sums and convergent series

Borel summation is linear over the convergent power series: the product of a series with the Borel
sum `s` and a convergent series with the sum `c` has the Borel sum `c s`.  The Borel transform of
the product is a convolution, and its Laplace integral is the product of two Laplace integrals, by
the theorem of Mertens for integrals, as the one of the convergent series converges absolutely.

* `AdditionalLemmas.BorelSum.tendsto_integral_convolution`: the theorem of Mertens for integrals.
* `AdditionalLemmas.BorelSum.add`: Borel sums are additive.
* `AdditionalLemmas.BorelSum.mul_of_le`: Borel sums are linear over convergent series.
-/

open Complex Filter MeasureTheory Set PowerSeries
open scoped Interval Nat Topology

namespace AdditionalLemmas.BorelSum

/-- Fubini's theorem on a triangle. -/
theorem integral_integral_triangle {F : ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, ∫ r in (0 : ℝ)..t, F t r = ∫ r in (0 : ℝ)..R, ∫ t in r..R, F t r := by
  have hint : Integrable (Function.uncurry fun t r : ℝ => (Iic t).indicator (F t) r)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R))) := by
    have h1 : (Function.uncurry fun t r : ℝ => (Iic t).indicator (F t) r) =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => F p.1 p.2 := rfl
    rw [h1, Measure.prod_restrict]
    refine Integrable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h := integral_integral_swap hint
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
    (h.trans (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_))
  · show _ = ∫ r in Ioc 0 R, (Iic t).indicator (F t) r
    rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_indicator measurableSet_Iic]
    congr 2
    ext r
    exact ⟨fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · have h1 : ∀ t, (Iic t).indicator (F t) r = (Ici r).indicator (fun t => F t r) t :=
      fun t => by simp [indicator]
    have h2 : Ioc 0 R ∩ Ici r = Icc r R := by
      ext t
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    simp only [h1]
    rw [setIntegral_indicator measurableSet_Ici, h2, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hr.2]

/-- **The theorem of Mertens for integrals.**  The integral of a convolution over the half line is
the product of the integrals, if both converge and one of them does so absolutely. -/
theorem tendsto_integral_convolution {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hbi : IntegrableOn b (Ioi 0)) {s : ℂ}
    (hs : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, a t) atTop (𝓝 s)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ∫ r in (0 : ℝ)..t, b r * a (t - r)) atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), b t) * s)) := by
  set A : ℝ → ℂ := fun R => ∫ t in (0 : ℝ)..R, a t with hA
  have hAc : Continuous A := intervalIntegral.continuous_primitive
    (fun _ _ => ha.intervalIntegrable _ _) 0
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, 0 ≤ x → ‖A x‖ ≤ C := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.norm.eventually_le_const (lt_add_one ‖s‖))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N)).exists_bound_of_continuousOn
      hAc.continuousOn
    refine ⟨max C (‖s‖ + 1), fun x hx => ?_⟩
    rcases le_total x N with h | h
    · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
    · exact (hN x h).trans (le_max_right _ _)
  have key : ∀ R : ℝ, 0 ≤ R → ∫ t in (0 : ℝ)..R, ∫ r in (0 : ℝ)..t, b r * a (t - r) =
      ∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun r => b r * A (R - r)) r := fun R hR => by
    rw [integral_integral_triangle (F := fun t r => b r * a (t - r)) (by fun_prop) hR,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right a r,
      sub_self, hA]
  refine Tendsto.congr' ((eventually_ge_atTop 0).mono fun R hR => (key R hR).symm) ?_
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖b r‖ * C)
    (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ?_) (hbi.norm.mul_const C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r _ => ?_)
  · exact ((hb.mul (hAc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).indicator
      measurableSet_Iic
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases h : r ≤ R
    · rw [indicator_of_mem (show r ∈ Iic R from h), norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ (sub_nonneg.2 h)) (norm_nonneg _)
    · rw [indicator_of_notMem (show r ∉ Iic R from h), norm_zero]
      exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC 0 le_rfl))
  · have h1 : Tendsto (fun R : ℝ => b r * A (R - r)) atTop (𝓝 (b r * s)) :=
      (hs.comp (tendsto_atTop_add_const_right _ (-r) tendsto_id)).const_mul _
    exact h1.congr' ((eventually_ge_atTop r).mono fun R hR =>
      (indicator_of_mem (show r ∈ Iic R from hR) _).symm)

/-- The integrand of a Borel sum is continuous on the ray. -/
theorem continuousOn_integrand {g : ℂ → ℂ} {τ : ℂ} {θ : ℝ}
    (ha : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp θ * τ)) :
    ContinuousOn (fun t : ℝ =>
      (Circle.exp θ : ℂ) * cexp (-(t * Circle.exp θ)) * g (t * Circle.exp θ * τ)) (Ici 0) :=
  (by fun_prop : Continuous fun t : ℝ =>
    (Circle.exp θ : ℂ) * cexp (-(t * Circle.exp θ))).continuousOn.mul fun t ht =>
      ((ha t ht).continuousAt.comp_of_eq (f := fun t : ℝ => (t : ℂ) * Circle.exp θ * τ)
        (by fun_prop) rfl).continuousWithinAt

/-- **Borel sums are additive.** -/
theorem add {f f' : PowerSeries ℂ} {τ s s' : ℂ} {θ : ℝ} (h : HasBorelSumAlong f τ θ s)
    (h' : HasBorelSumAlong f' τ θ s') : HasBorelSumAlong (f + f') τ θ (s + s') := by
  obtain ⟨g, hg, ha, hs⟩ := h
  obtain ⟨g', hg', ha', hs'⟩ := h'
  have hi : ∀ {g : ℂ → ℂ}, (∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp θ * τ)) →
      ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t : ℝ =>
        (Circle.exp θ : ℂ) * cexp (-(t * Circle.exp θ)) * g (t * Circle.exp θ * τ)) volume 0 R :=
    fun ha R hR => ((continuousOn_integrand ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hR
  refine ⟨g + g', ?_, fun t ht => (ha t ht).add (ha' t ht), ?_⟩
  · have h1 : borelSeries (f + f') = borelSeries f + borelSeries f' := by
      ext n
      simp [borelSeries, borelTransform, FormalMultilinearSeries.ofScalars, add_div]
    rw [h1]
    exact hg.add hg'
  · refine (hs.add hs').congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
    rw [← intervalIntegral.integral_add (hi ha R hR) (hi ha' R hR)]
    exact intervalIntegral.integral_congr fun t _ => by simp only [Pi.add_apply]; ring

/-- The series `0` has the Borel sum `0`. -/
theorem zero (τ : ℂ) (θ : ℝ) : HasBorelSumAlong 0 τ θ 0 := by
  refine ⟨fun _ => 0, LogLaplace.hasFPowerSeriesAt_iff_hasSum.2 (Eventually.of_forall fun z => ?_),
    fun _ _ => analyticAt_const, ?_⟩
  · simp
  · simp

/-- The Borel transform of a convergent series is entire, of exponential type. -/
theorem exists_entire {a : ℕ → ℂ} {r C : ℝ} (hr : 0 < r) (ha : ∀ k, ‖a k‖ * r ^ k ≤ C) :
    ∃ K : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ (∀ z, HasSum (fun k => a k / (k ! : ℂ) * z ^ k) (K z)) ∧
      ∀ z, ‖K z‖ ≤ C * Real.exp (‖z‖ / r) := by
  have hterm : ∀ (z : ℂ) (k : ℕ), ‖a k / (k ! : ℂ) * z ^ k‖ ≤ C * ((‖z‖ / r) ^ k / k !) :=
    fun z k => by
      have h : ‖a k‖ ≤ C / r ^ k := (le_div_iff₀ (pow_pos hr k)).2 (ha k)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_pow]
      calc ‖a k‖ / k ! * ‖z‖ ^ k ≤ C / r ^ k / k ! * ‖z‖ ^ k := by gcongr
        _ = C * (‖z‖ ^ k / r ^ k / k !) := by ring
  have hexp : ∀ x : ℝ, HasSum (fun k : ℕ => C * (x ^ k / k !)) (C * Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).mul_left C
  have hsum : ∀ z : ℂ, HasSum (fun k : ℕ => a k / (k ! : ℂ) * z ^ k)
      (∑' k : ℕ, a k / (k ! : ℂ) * z ^ k) := fun z =>
    (Summable.of_norm_bounded (hexp _).summable (hterm z)).hasSum
  have hser : HasFPowerSeriesOnBall (fun z => ∑' k : ℕ, a k / (k ! : ℂ) * z ^ k)
      (borelSeries (PowerSeries.mk a)) 0 ⊤ := by
    refine ⟨?_, ENNReal.zero_lt_top, fun {z} _ => ?_⟩
    · refine (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun x => ?_).ge
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hexp (x / r)).summable
      have h := hterm (x : ℝ) k
      rw [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq] at h
      simpa [borelSeries, borelTransform] using h
    · simpa [borelSeries, borelTransform, mul_comm] using hsum z
  exact ⟨_, fun z => hser.analyticAt_of_mem (by simp), hsum, fun z =>
    (tsum_of_norm_bounded (hexp _) (hterm z))⟩

/-- Euler's integral for natural exponents. -/
theorem integral_pow_mul_one_sub_pow (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ i * (1 - x) ^ j = (i ! : ℂ) * j ! / (i + j + 1)! := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := i + 1) (t := j + 1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show ((i : ℂ) + 1 + (j + 1)) = ((i + j + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_comm, h]
  congr 1
  exact intervalIntegral.integral_congr fun x _ => by simp

/-- The convolution of two power series. -/
theorem hasSum_convolution {c d : ℕ → ℂ} {K g : ℂ → ℂ} {z : ℂ}
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun k => c k / (k ! : ℂ) * (x * z) ^ k) (K (x * z)))
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun k => d k / (k ! : ℂ) * (x * z) ^ k) (g (x * z))) :
    HasSum (fun n : ℕ => (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * d p.2) /
      ((n + 1)! : ℂ) * z ^ (n + 1)) (z * ∫ x in (0 : ℝ)..1, K (x * z) * g ((1 - x) * z)) := by
  have hKn : Summable fun k => ‖c k / (k ! : ℂ) * z ^ k‖ := by
    simpa using (hK 1 ⟨zero_le_one, le_rfl⟩).summable.norm
  have hgn : Summable fun k => ‖d k / (k ! : ℂ) * z ^ k‖ := by
    simpa using (hg 1 ⟨zero_le_one, le_rfl⟩).summable.norm
  set F : ℕ → ℝ → ℂ := fun n x => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    (c p.1 / (p.1 ! : ℂ) * z ^ p.1) * (d p.2 / (p.2 ! : ℂ) * z ^ p.2) *
      ((x : ℂ) ^ p.1 * (1 - x) ^ p.2) with hF
  have hI : ∀ x ∈ Ι (0 : ℝ) 1, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    rw [uIoc_of_le zero_le_one] at hx
    exact Ioc_subset_Icc_self hx
  have h1 : HasSum (fun n => ∫ x in (0 : ℝ)..1, F n x)
      (∫ x in (0 : ℝ)..1, K (x * z) * g ((1 - x) * z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ‖c p.1 / (p.1 ! : ℂ) * z ^ p.1‖ * ‖d p.2 / (p.2 ! : ℂ) * z ^ p.2‖)
      (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x hx => ?_)
      (ae_of_all _ fun x _ => ?_) intervalIntegrable_const (ae_of_all _ fun x hx => ?_)
    · refine norm_sum_le_of_le _ fun p _ => ?_
      have h := hI x hx
      have h2 : ‖(1 : ℂ) - x‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h.1, h.2]
      have h3 : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h.1, h.2]
      rw [norm_mul, norm_mul, norm_mul ((x : ℂ) ^ p.1), norm_pow, norm_pow ((1 : ℂ) - x)]
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h3)
        (by positivity) (pow_le_one₀ (norm_nonneg _) h2))
    · exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hKn.norm hgn.norm).of_norm
    · have h := hI x hx
      have h2 := hg (1 - x) ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩
      push_cast at h2
      have h3 := (summable_sum_mul_antidiagonal_of_summable_norm' (hK x h).summable.norm
        (hK x h).summable h2.summable.norm h2.summable).hasSum
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hK x h).summable.norm
        h2.summable.norm, (hK x h).tsum_eq, h2.tsum_eq] at h3
      refine h3.congr_fun fun n => Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, mul_pow]
      ring
  refine (h1.mul_left z).congr_fun fun n => ?_
  rw [hF, intervalIntegral.integral_finsetSum fun p _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.sum_div, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  have h3 : ((p.1 ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.1.factorial_ne_zero
  have h4 : ((p.2 ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.factorial_ne_zero
  field_simp
  ring

/-- The germ of the Borel transform of a product. -/
theorem hasFPowerSeriesAt_convolution {c : ℕ → ℂ} {K g : ℂ → ℂ} {f : PowerSeries ℂ}
    (hK : ∀ z, HasSum (fun k => c (k + 1) / (k ! : ℂ) * z ^ k) (K z))
    (hg : HasFPowerSeriesAt g (borelSeries f) 0) :
    HasFPowerSeriesAt (fun z => c 0 * g z + z * ∫ x in (0 : ℝ)..1, K (x * z) * g ((1 - x) * z))
      (borelSeries (PowerSeries.mk c * f)) 0 := by
  rw [LogLaplace.hasFPowerSeriesAt_iff_hasSum] at hg ⊢
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hg
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
  have h1 := hasSum_convolution (z := z) (fun x _ => hK (x * z)) fun x hx => h <| by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hx.2).trans_lt (mem_ball_zero_iff.1 hz)
  have h2 : HasSum (fun n => coeff n (PowerSeries.mk c * f) / (n ! : ℂ) * z ^ n -
      c 0 * (coeff n f / (n ! : ℂ) * z ^ n))
      (z * ∫ x in (0 : ℝ)..1, K (x * z) * g ((1 - x) * z)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, show coeff 0 (PowerSeries.mk c * f) / (0 ! : ℂ) * z ^ 0 -
      c 0 * (coeff 0 f / (0 ! : ℂ) * z ^ 0) = 0 by simp [coeff_mul], sub_zero]
    refine h1.congr_fun fun n => ?_
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [coeff_mk]
    ring
  refine (((h (by simpa using hz)).mul_left (c 0)).add h2).congr_fun fun n => ?_
  ring

/-- The Borel transform of a product is analytic on a ray if that of the factor is. -/
theorem analyticAt_convolution {K g : ℂ → ℂ} (hK : ∀ z, AnalyticAt ℂ K z) {z₀ : ℂ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g ((1 - x) * z₀)) :
    AnalyticAt ℂ (fun z => ∫ x in (0 : ℝ)..1, K (x * z) * g ((1 - x) * z)) z₀ := by
  set U : Set ℂ := {z | ∀ x ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g ((1 - x) * z)} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (by fun_prop : Continuous fun p : ℂ × ℝ => (1 - (p.2 : ℂ)) * p.1).continuousAt.eventually
        ((isOpen_analyticAt ℂ g).mem_nhds (hz x hx))
  refine FarTopology.SkeinFloer.analyticOnNhd_intervalIntegral
    (ψ := fun p : ℂ × ℂ => K (p.2 * p.1) * g ((1 - p.2) * p.1)) hUo (fun z hz x hx => ?_) z₀ hg
  exact ((hK _).comp (f := fun p : ℂ × ℂ => p.2 * p.1) (analyticAt_snd.mul analyticAt_fst)).mul
    ((hz x hx).comp_of_eq (f := fun p : ℂ × ℂ => (1 - p.2) * p.1)
      ((analyticAt_const.sub analyticAt_snd).mul analyticAt_fst) rfl)

/-- A convergent series multiplies all Borel sums by one number. -/
theorem exists_forall_mul {c : ℕ → ℂ} {r C θ : ℝ} {τ : ℂ} (hr : 0 < r)
    (hc : ∀ k, ‖c k‖ * r ^ k ≤ C) (hτ : ‖τ‖ < r * Real.cos θ) :
    ∃ B : ℂ, ∀ {f : PowerSeries ℂ} {s : ℂ}, HasBorelSumAlong f τ θ s →
      HasBorelSumAlong (PowerSeries.mk c * f) τ θ (B * s) := by
  obtain ⟨K, hKa, hKs, hKb⟩ := exists_entire (a := fun k => c (k + 1)) (C := C / r) hr fun k => by
    rw [le_div_iff₀ hr, mul_assoc, ← pow_succ]
    exact hc (k + 1)
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hure : u.re = Real.cos θ := by rw [hu, Circle.coe_exp, exp_ofReal_mul_I_re]
  have hun : ‖u‖ = 1 := Circle.norm_coe _
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun z => (hKa z).continuousAt
  set b : ℝ → ℂ := fun t => cexp (-(t * u)) * (u * τ) * K (t * u * τ) with hb
  have hbc : Continuous b := by fun_prop
  have hbi : IntegrableOn b (Ioi 0) := by
    have h : 0 < u.re - ‖τ‖ / r := by
      rw [hure, sub_pos, div_lt_iff₀ hr, mul_comm]
      exact hτ
    refine ((exp_neg_integrableOn_Ioi 0 h).const_mul (‖τ‖ * (C / r))).mono'
      hbc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have h1 := hKb (t * u * τ)
    rw [norm_mul, norm_mul, hun, Complex.norm_of_nonneg (le_of_lt ht), mul_one] at h1
    rw [hb, norm_mul, norm_mul, norm_mul, hun, one_mul, Complex.norm_exp, neg_re, re_ofReal_mul]
    calc Real.exp (-(t * u.re)) * ‖τ‖ * ‖K (t * u * τ)‖
        ≤ Real.exp (-(t * u.re)) * ‖τ‖ * (C / r * Real.exp (t * ‖τ‖ / r)) := by gcongr
      _ = ‖τ‖ * (C / r) * (Real.exp (-(t * u.re)) * Real.exp (t * ‖τ‖ / r)) := by ring
      _ = ‖τ‖ * (C / r) * Real.exp (-(u.re - ‖τ‖ / r) * t) := by
        rw [← Real.exp_add]
        congr 2
        ring
  refine ⟨c 0 + ∫ t in Ioi (0 : ℝ), b t, fun {f s} => ?_⟩
  rintro ⟨g, hg, ha, hs⟩
  refine ⟨_, hasFPowerSeriesAt_convolution hKs hg, fun t ht => ?_, ?_⟩
  · refine (analyticAt_const.mul (ha t ht)).add (analyticAt_id.mul
      (analyticAt_convolution hKa fun x hx => ?_))
    have h := ha ((1 - x) * t) (mul_nonneg (sub_nonneg.2 hx.2) ht)
    push_cast at h
    rwa [mul_assoc, mul_assoc, ← mul_assoc (t : ℂ)] at h
  set a : ℝ → ℂ := fun t => u * cexp (-((max t 0 : ℝ) * u)) * g ((max t 0 : ℝ) * u * τ) with haf
  have hac : Continuous a := (continuousOn_integrand ha).comp_continuous
    (f := fun t : ℝ => max t 0) (by fun_prop) fun t => le_max_right t 0
  have ha0 : ∀ t : ℝ, 0 ≤ t → a t = u * cexp (-(t * u)) * g (t * u * τ) := fun t ht => by
    rw [haf]
    simp only [max_eq_left ht]
  have hs' : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, a t) atTop (𝓝 s) := by
    refine hs.congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    exact (ha0 t ht.1).symm
  rw [add_mul]
  refine ((hs'.const_mul (c 0)).add (tendsto_integral_convolution hac hbc hbi hs')).congr'
    ((eventually_ge_atTop 0).mono fun R hR => ?_)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    have h1 : ∫ r in (0 : ℝ)..t, b r * a (t - r) =
        t • ∫ x in (0 : ℝ)..1, b (t * x) * a (t - t * x) := by
      simpa using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun r => b r * a (t - r)) t).symm
    have h2 : ∫ x in (0 : ℝ)..1, b (t * x) * a (t - t * x) =
        u * cexp (-(t * u)) * (u * τ) * ∫ x in (0 : ℝ)..1, K (x * (t * u * τ)) *
          g ((1 - x) * (t * u * τ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      have h3 : cexp (-(t * u)) = cexp (-((t * x : ℝ) * u)) * cexp (-((t - t * x : ℝ) * u)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [hb]
      rw [ha0 _ (by nlinarith [hx.2, ht.1]), h3, show ((t * x : ℝ) : ℂ) * u * τ = x * (t * u * τ) by
        push_cast; ring, show ((t - t * x : ℝ) : ℂ) * u * τ = (1 - x) * (t * u * τ) by
        push_cast; ring]
      ring
    simp only [h1, h2, ha0 t ht.1, Complex.real_smul]
    ring
  · exact (hac.const_mul _).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t r => b r * a (t - r)) (by fun_prop) continuous_id).intervalIntegrable _ _

/-- **Borel sums are linear over convergent series.**  If the series `∑ c_k τ^k` converges in the
open disc of radius `r` and `|τ| < r cos θ`, then the product of this series with a series that has
the Borel sum `s` at `τ` in the direction `θ` has the Borel sum `(∑ c_k τ^k) s`. -/
theorem mul_of_le {c : ℕ → ℂ} {r C θ : ℝ} {τ s : ℂ} {f : PowerSeries ℂ} (hr : 0 < r)
    (hc : ∀ k, ‖c k‖ * r ^ k ≤ C) (hτ : ‖τ‖ < r * Real.cos θ) (h : HasBorelSumAlong f τ θ s) :
    HasBorelSumAlong (PowerSeries.mk c * f) τ θ ((∑' k, c k * τ ^ k) * s) := by
  obtain ⟨B, hB⟩ := exists_forall_mul hr hc hτ
  have h1 := hB (LogLaplace.sum_one τ (pos_of_mul_pos_right ((norm_nonneg τ).trans_lt hτ) hr.le))
  rw [mul_one, mul_one] at h1
  rw [← LogLaplace.sum_unique h1 (FurtherNotions.BorelRay.hasBorelSumAlong_of_le hr hc hτ)]
  exact hB h

end AdditionalLemmas.BorelSum
