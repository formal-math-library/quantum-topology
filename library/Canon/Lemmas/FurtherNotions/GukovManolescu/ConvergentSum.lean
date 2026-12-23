/-
Borel summation of convergent series.
-/
import Canon.Lemmas.GukovManolescu.FiniteSeries
import Canon.Lemmas.KnotResurgence.LogLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Borel summation of convergent series

A power series has its sum as Borel sum inside its disc of convergence, along every ray close
enough to the ray of the argument.  So a finite series in rational powers of `q` is at `q = e ^ h`
the upper and the lower lateral Borel sum of its expansion in `h`, for every `h`.

* `FurtherNotions.BorelRay.integral_exp_mul_pow`: the Laplace integral of a monomial along a ray.
* `FurtherNotions.BorelRay.hasBorelSumAlong_of_le`: the Borel sums of a convergent series.
* `FurtherNotions.BorelRay.eq_of_hasExpExpansion`: an asymptotic expansion is unique.
* `FurtherNotions.BorelRay.hasBorelSumAlong_of_finite_support`,
  `FurtherNotions.BorelRay.hasLateralBorelSum_of_finite_support`: the Borel sums of the expansion of a
  finite series.
-/

open Complex Filter MeasureTheory Set
open scoped Nat Topology

namespace FurtherNotions.BorelRay

/-- The functions whose integral is the Gamma function are integrable on a turned ray too. -/
theorem integrableOn_exp_mul_pow {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => u * cexp (-(t * u)) * (t * u) ^ k) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := u.re)
    (by linarith [k.cast_nonneg (α := ℝ)]) one_pos hu).const_mul (‖u‖ ^ (k + 1))
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg ht.le,
    neg_re, re_ofReal_mul, Real.rpow_natCast, Real.rpow_one]
  refine le_of_eq ?_
  ring_nf

/-- The Laplace integral of a monomial along a ray in the right half plane. -/
theorem integral_exp_mul_pow {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), u * cexp (-(t * u)) * (t * u) ^ k = (k ! : ℂ) := by
  have hlim : ∀ k : ℕ, Tendsto (fun t : ℝ => -(cexp (-(t * u)) * (t * u) ^ k)) atTop (𝓝 0) :=
    fun k => by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k u.re hu).const_mul (‖u‖ ^ k)
      rw [mul_zero] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg ht,
        neg_re, re_ofReal_mul, Real.rpow_natCast]
      refine le_of_eq ?_
      ring_nf
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(t * u))) (cexp (-(t * u)) * -u) t :=
    fun t => by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).neg.cexp
  have hpow : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => ((t : ℂ) * u) ^ (k + 1))
      ((k + 1) * (t * u) ^ k * u) t :=
    fun k t => by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).fun_pow (k + 1)
  induction k with
  | zero =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
      (f' := fun t : ℝ => u * cexp (-(t * u)) * (t * u) ^ 0)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun t _ => by simpa [mul_comm] using (hexp t).fun_neg)
      (integrableOn_exp_mul_pow hu 0) (hlim 0)
    simpa using h
  | succ k ih =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
      (f' := fun t : ℝ => u * cexp (-(t * u)) * (t * u) ^ (k + 1) -
        (k + 1) * (u * cexp (-(t * u)) * (t * u) ^ k))
      (Continuous.continuousWithinAt (by fun_prop))
      (fun t _ => ((hexp t).mul (hpow k t)).neg.congr_deriv (by ring))
      ((integrableOn_exp_mul_pow hu (k + 1)).sub ((integrableOn_exp_mul_pow hu k).const_mul _))
      (hlim (k + 1))
    rw [integral_sub (integrableOn_exp_mul_pow hu (k + 1))
      ((integrableOn_exp_mul_pow hu k).const_mul _), integral_const_mul, ih] at h
    rw [Nat.factorial_succ]
    push_cast
    simpa [sub_eq_zero] using h

/-- **Borel summation sums convergent series.**  If the power series converges in the open disc of
radius `r`, it has its sum as Borel sum in each direction `θ` with `|τ| < r cos θ`. -/
theorem hasBorelSumAlong_of_le {a : ℕ → ℂ} {r C θ : ℝ} {τ : ℂ} (hr : 0 < r)
    (ha : ∀ k, ‖a k‖ * r ^ k ≤ C) (hτ : ‖τ‖ < r * Real.cos θ) :
    PowerSeries.HasBorelSumAlong (PowerSeries.mk a) τ θ (∑' k, a k * τ ^ k) := by
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hure : u.re = Real.cos θ := by rw [hu, Circle.coe_exp, exp_ofReal_mul_I_re]
  have hcos : 0 < u.re := by
    rw [hure]
    exact pos_of_mul_pos_right ((norm_nonneg τ).trans_lt hτ) hr.le
  have hun : ‖u‖ = 1 := Circle.norm_coe _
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
  set g : ℂ → ℂ := fun z => ∑' k : ℕ, a k / (k ! : ℂ) * z ^ k with hg
  -- the transform is entire
  have hser : HasFPowerSeriesOnBall g (PowerSeries.borelSeries (PowerSeries.mk a)) 0 ⊤ := by
    refine ⟨?_, ENNReal.zero_lt_top, fun {z} _ => ?_⟩
    · refine (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun x => ?_).ge
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hexp (x / r)).summable
      have h := hterm (x : ℝ) k
      rw [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq] at h
      simpa [PowerSeries.borelSeries, PowerSeries.borelTransform] using h
    · simpa [PowerSeries.borelSeries, PowerSeries.borelTransform, hg, mul_comm] using hsum z
  have han : ∀ z, AnalyticAt ℂ g z := fun z => hser.analyticAt_of_mem (by simp)
  refine ⟨g, hser.hasFPowerSeriesAt, fun t _ => han _, ?_⟩
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => (han z).continuousAt
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ∀ k : ℕ,
      ‖u * cexp (-(t * u)) * (a k / (k ! : ℂ) * (t * u * τ) ^ k)‖ ≤
        Real.exp (-(t * u.re)) * (C * ((t * (‖τ‖ / r)) ^ k / k !)) := fun t ht k => by
    rw [norm_mul, norm_mul, hun, one_mul, Complex.norm_exp, neg_re, re_ofReal_mul]
    gcongr
    refine (hterm _ k).trans_eq ?_
    rw [norm_mul, norm_mul, hun, Complex.norm_of_nonneg (le_of_lt ht), mul_one, mul_div_assoc]
  have hBint : IntegrableOn (fun t : ℝ => Real.exp (-(t * u.re)) *
      (C * Real.exp (t * (‖τ‖ / r)))) (Ioi 0) := by
    have h : 0 < u.re - ‖τ‖ / r := by
      rw [hure, sub_pos, div_lt_iff₀ hr, mul_comm]
      exact hτ
    refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 h).const_mul C) (fun t _ => ?_)
      measurableSet_Ioi
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hB : ∀ t : ℝ, HasSum (fun k : ℕ => Real.exp (-(t * u.re)) *
      (C * ((t * (‖τ‖ / r)) ^ k / k !))) (Real.exp (-(t * u.re)) *
        (C * Real.exp (t * (‖τ‖ / r)))) := fun t => (hexp _).mul_left _
  have hF : ∀ t : ℝ, HasSum (fun k : ℕ => u * cexp (-(t * u)) * (a k / (k ! : ℂ) * (t * u * τ) ^ k))
      (u * cexp (-(t * u)) * g (t * u * τ)) := fun t => (hsum _).mul_left _
  have hint : IntegrableOn (fun t : ℝ => u * cexp (-(t * u)) * g (t * u * τ)) (Ioi 0) := by
    refine hBint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [← (hF t).tsum_eq]
    exact tsum_of_norm_bounded (hB t) (hbound t ht)
  have hval : HasSum (fun k => a k * τ ^ k)
      (∫ t in Ioi (0 : ℝ), u * cexp (-(t * u)) * g (t * u * τ)) := by
    refine (hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (F := fun k (t : ℝ) => u * cexp (-(t * u)) * (a k / (k ! : ℂ) * (t * u * τ) ^ k))
      (fun k t => Real.exp (-(t * u.re)) * (C * ((t * (‖τ‖ / r)) ^ k / k !)))
      (fun k => Continuous.aestronglyMeasurable (by fun_prop))
      (fun k => ?_) (Eventually.of_forall fun t => (hB t).summable)
      (hBint.congr_fun (fun t _ => (hB t).tsum_eq.symm) measurableSet_Ioi)
      (Eventually.of_forall hF)).congr_fun fun k => ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact hbound t ht k
    · have h : ∀ t : ℝ, u * cexp (-(t * u)) * (a k / (k ! : ℂ) * (t * u * τ) ^ k) =
          a k / (k ! : ℂ) * τ ^ k * (u * cexp (-(t * u)) * (t * u) ^ k) := fun t => by
        rw [mul_pow _ τ]
        ring
      simp only [h]
      rw [integral_const_mul, integral_exp_mul_pow hcos]
      have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
  rw [hval.tsum_eq]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

/-- An asymptotic expansion in `h` is unique. -/
theorem eq_of_hasExpExpansion {f : HahnSeries ℚ ℚ} {a b : ℕ → ℝ}
    (ha : GukovManolescu.HasExpExpansion f a) (hb : GukovManolescu.HasExpExpansion f b) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h : (fun x : ℝ => (a k - b k) * x ^ k) =O[𝓝[<] (0 : ℝ)] fun x => x ^ k * x := by
      refine ((hb.2 (k + 1)).sub (ha.2 (k + 1))).congr (fun x => ?_) fun x => pow_succ x k
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj => by rw [← ih j (Finset.mem_range.1 hj)]]
      ring
    have h' : (fun _ : ℝ => a k - b k) =O[𝓝[<] (0 : ℝ)] fun x => x := by
      refine (h.mul (Asymptotics.isBigO_refl (fun x : ℝ => (x ^ k)⁻¹) _)).congr' ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have : x ^ k ≠ 0 := pow_ne_zero k (ne_of_lt hx)
        field_simp
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds
      (h'.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)))

/-- The expansion of a finite sum of monomials. -/
theorem hasExpExpansion_sum (s : Finset ℚ) (c : ℚ → ℚ) :
    GukovManolescu.HasExpExpansion (∑ e ∈ s, HahnSeries.single e (c e))
      fun k => ∑ e ∈ s, ((c e * e ^ k / (k ! : ℚ) : ℚ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using GukovManolescu.hasExpExpansion_monomial 0 0
  | insert e s he ih =>
    simp only [Finset.sum_insert he]
    exact (GukovManolescu.hasExpExpansion_monomial e (c e)).add ih

/-- **A finite series is the Borel sum of its expansion.**  At every real `h` the expansion in `h`
of a finite series in rational powers of `q` has the value at `q = e ^ h` as Borel sum in every
direction between `-π / 2` and `π / 2`. -/
theorem hasBorelSumAlong_of_finite_support {g : HahnSeries ℚ ℚ} (hg : g.support.Finite)
    {a : ℕ → ℝ} (ha : GukovManolescu.HasExpExpansion g a) (h : ℝ) {θ : ℝ} (hθ : 0 < Real.cos θ) :
    PowerSeries.HasBorelSumAlong (PowerSeries.mk fun k => (a k : ℂ)) h θ
      (GukovManolescu.evalExp g h) := by
  set s := hg.toFinset with hs
  have hgs : g = ∑ e ∈ s, HahnSeries.single e (g.coeff e) := by
    ext e
    rw [HahnSeries.coeff_sum]
    by_cases he : e ∈ s
    · rw [Finset.sum_eq_single e (fun e' _ he' => HahnSeries.coeff_single_of_ne he'.symm)
        fun h => absurd he h, HahnSeries.coeff_single_same]
    · rw [Finset.sum_eq_zero fun e' he' =>
        HahnSeries.coeff_single_of_ne (ne_of_mem_of_not_mem he' he).symm]
      simpa [hs] using he
  have hak : a = fun k => ∑ e ∈ s, ((g.coeff e * e ^ k / (k ! : ℚ) : ℚ) : ℝ) :=
    eq_of_hasExpExpansion ha (cast (by rw [← hgs]) (hasExpExpansion_sum s g.coeff))
  set r : ℝ := (|h| + 1) / Real.cos θ with hr
  have hbound : ∀ k, ‖(a k : ℂ)‖ * r ^ k ≤ ∑ e ∈ s, |(g.coeff e : ℝ)| * Real.exp (|(e : ℝ)| * r) :=
    fun k => by
      rw [hak, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      have h1 := Real.pow_div_factorial_le_exp (|(e : ℝ)| * r) (by positivity) k
      have h2 : |((g.coeff e * e ^ k / (k ! : ℚ) : ℚ) : ℝ)| * r ^ k =
          |(g.coeff e : ℝ)| * ((|(e : ℝ)| * r) ^ k / k !) := by
        push_cast
        rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        ring
      rw [h2]
      gcongr
  have hsum : HasSum (fun k => a k * h ^ k) (GukovManolescu.evalExp g h) := by
    rw [GukovManolescu.evalExp_eq_tsum_exp, tsum_eq_sum (s := s) fun e he => by
      rw [show g.coeff e = 0 by simpa [hs] using he, Rat.cast_zero, zero_mul]]
    have h1 : ∀ e ∈ s, HasSum (fun k : ℕ => (g.coeff e : ℝ) * (((e : ℝ) * h) ^ k / k !))
        (g.coeff e * Real.exp (e * h)) := fun e _ => by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ((e : ℝ) * h)).mul_left _
    refine (hasSum_sum h1).congr_fun fun k => ?_
    rw [hak, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring
  have hsum' : HasSum (fun k => (a k : ℂ) * (h : ℂ) ^ k) (GukovManolescu.evalExp g h : ℂ) := by
    simpa using Complex.hasSum_ofReal.2 hsum
  rw [← hsum'.tsum_eq]
  exact hasBorelSumAlong_of_le (by positivity) hbound (by simp [hr, hθ.ne'])

/-- So the value is the upper and the lower lateral Borel sum. -/
theorem hasLateralBorelSum_of_finite_support {g : HahnSeries ℚ ℚ} (hg : g.support.Finite)
    {a : ℕ → ℝ} (ha : GukovManolescu.HasExpExpansion g a) (h : ℝ) :
    PowerSeries.HasUpperLateralBorelSum (PowerSeries.mk fun k => (a k : ℂ)) h
        (GukovManolescu.evalExp g h) ∧
      PowerSeries.HasLowerLateralBorelSum (PowerSeries.mk fun k => (a k : ℂ)) h
        (GukovManolescu.evalExp g h) := by
  have h0 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < Real.cos θ :=
    Real.continuous_cos.continuousAt.eventually_const_lt (by simp)
  have h1 := h0.mono fun θ => hasBorelSumAlong_of_finite_support hg ha h
  exact ⟨h1.filter_mono nhdsWithin_le_nhds, h1.filter_mono nhdsWithin_le_nhds⟩

end FurtherNotions.BorelRay
