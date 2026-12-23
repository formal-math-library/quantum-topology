/-
The square of the series with Borel transform `log (1 + ζ)` and its Borel sums.
-/
import Canon.Lemmas.KnotResurgence.LogLaplace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The square of the logarithmic series

The Borel transform of `φ²`, where `φ` has the transform `log (1 + ζ)`, vanishes at `0` and has the
derivative `2 log (1 + ζ) / (2 + ζ)`.  It continues along every path that misses `-1` and `-2`, and
along a ray off the negative axis the sum of `φ²` is the square of the sum of `φ`.

## Main results

* `PowerSeries.LogLaplace.exists_primitive_along`: primitives continue along a path.
* `PowerSeries.LogLaplace.continuesAlong_sq_logSeries`, `hasBorelSumAlong_sq`.
-/

noncomputable section

open Complex Filter MeasureTheory Set

open scoped Nat Real Topology unitInterval

namespace PowerSeries.LogLaplace

/-- The series `φ` with transform `log (1 + ζ)` solves `τ² φ' = τ - φ`. -/
theorem sq_mul_derivative_logSeries :
    X ^ 2 * derivative ℂ logSeries = X - logSeries := by
  ext n
  rcases n with - | - | n
  · simp [logSeries]
  · simp [logSeries, coeff_X_pow_mul']
  · rw [show n + 1 + 1 = n + 2 from rfl, coeff_X_pow_mul]
    simp [logSeries, coeff_X, coeff_derivative, Nat.factorial_succ]
    ring

/-- The coefficients `ψₙ` of `φ²` satisfy `2 ψₙ₊₁ + n ψₙ = 2 φₙ`. -/
theorem coeff_sq_logSeries (n : ℕ) :
    2 * coeff (n + 1) (logSeries ^ 2) + n * coeff n (logSeries ^ 2) = 2 * coeff n logSeries := by
  have h : X ^ 2 * derivative ℂ (logSeries ^ 2) =
      C 2 * (logSeries * X) - C 2 * logSeries ^ 2 := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have := sq_mul_derivative_logSeries
    calc X ^ 2 * (((2 : ℕ) : PowerSeries ℂ) * (logSeries ^ (2 - 1) * derivative ℂ logSeries))
        = 2 * logSeries * (X ^ 2 * derivative ℂ logSeries) := by push_cast; ring
      _ = _ := by rw [this, show (C 2 : PowerSeries ℂ) = 2 from map_ofNat C 2]; ring
  have h' := congrArg (coeff (n + 1)) h
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_mul_X] at h'
  rcases n with - | n
  · rw [show coeff (0 + 1) (X ^ 2 * derivative ℂ (logSeries ^ 2)) = 0 by
      simp [coeff_X_pow_mul']] at h'
    rw [Nat.cast_zero, zero_mul, add_zero]
    linear_combination h'
  · rw [show n + 1 + 1 = n + 2 from rfl, coeff_X_pow_mul, coeff_derivative] at h'
    push_cast
    linear_combination h'

/-- The germ with derivatives `aₙ` at `0` is the transform of `∑ aₙ τⁿ`. -/
theorem hasFPowerSeriesAt_of_iteratedDeriv {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {f : PowerSeries ℂ}
    (h : ∀ n, iteratedDeriv n g 0 = coeff n f) : HasFPowerSeriesAt g (borelSeries f) 0 := by
  have e : borelSeries f =
      FormalMultilinearSeries.ofScalars ℂ fun n => iteratedDeriv n g 0 / (n ! : ℂ) :=
    congrArg (FormalMultilinearSeries.ofScalars ℂ) (funext fun n => by simp [borelTransform, h])
  exact e ▸ hg.hasFPowerSeriesAt

theorem iteratedDeriv_of_hasFPowerSeriesAt {g : ℂ → ℂ} {f : PowerSeries ℂ}
    (h : HasFPowerSeriesAt g (borelSeries f) 0) (n : ℕ) : iteratedDeriv n g 0 = coeff n f := by
  have h' := congrArg (fun p => FormalMultilinearSeries.coeff p n)
    (h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt)
  simp only [borelSeries, FormalMultilinearSeries.coeff_ofScalars, borelTransform, coeff_mk] at h'
  exact ((div_left_inj' (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp h').symm

/-- The transform of `φ²` is the primitive of `2 log (1 + ζ) / (2 + ζ)` that vanishes at `0`. -/
theorem hasFPowerSeriesAt_sq_logSeries {g : ℂ → ℂ} (h0 : g 0 = 0)
    (hg : ∀ᶠ z in 𝓝 0, HasDerivAt g (2 * log (1 + z) / (2 + z)) z) :
    HasFPowerSeriesAt g (borelSeries (logSeries ^ 2)) 0 := by
  have hga : AnalyticAt ℂ g 0 :=
    analyticAt_iff_eventually_differentiableAt.mpr (hg.mono fun z h => h.differentiableAt)
  have hla : AnalyticAt ℂ (fun z => log (1 + z)) 0 := hasFPowerSeriesAt_logSeries.analyticAt
  have key : ∀ n, ∀ᶠ z in 𝓝 (0 : ℂ), (2 + z) * iteratedDeriv (n + 1) g z +
      n * iteratedDeriv n g z = 2 * iteratedDeriv n (fun z => log (1 + z)) z := by
    intro n
    induction n with
    | zero =>
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 + z ≠ 0 :=
        (by fun_prop : Continuous fun z : ℂ => 2 + z).continuousAt.eventually_ne (by simp)
      filter_upwards [hg, h2] with z hz hz2
      simp [hz.deriv, mul_div_cancel₀ _ hz2]
    | succ n ih =>
      have hd : ∀ {f : ℂ → ℂ} (m : ℕ), AnalyticAt ℂ f 0 →
          ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f z) z := by
        intro f m hf
        have hm : AnalyticAt ℂ (iteratedDeriv m f) 0 := by
          rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv m
        filter_upwards [hm.eventually_analyticAt] with z hz
        rw [iteratedDeriv_succ]
        exact hz.differentiableAt.hasDerivAt
      filter_upwards [eventually_eventually_nhds.mpr ih, hd (n + 1) hga, hd n hga, hd n hla]
        with z hz h1 h2 h3
      have e := (((hasDerivAt_id z).const_add 2).mul h1 |>.add (h2.const_mul (n : ℂ))).unique
        ((h3.const_mul 2).congr_of_eventuallyEq hz)
      simp at e
      push_cast
      linear_combination e
  refine hasFPowerSeriesAt_of_iteratedDeriv hga fun n => ?_
  induction n with
  | zero => simp [h0, logSeries]
  | succ n ih =>
    have h := (key n).self_of_nhds
    rw [iteratedDeriv_of_hasFPowerSeriesAt hasFPowerSeriesAt_logSeries, ih,
      ← coeff_sq_logSeries n, add_zero] at h
    exact mul_left_cancel₀ two_ne_zero (add_right_cancel h)

/-- The Laplace integral of a primitive that vanishes at `0`. -/
theorem integral_exp_mul_primitive {u : ℂ} (hu : 0 < u.re) {k : ℝ → ℂ}
    (hk : IntegrableOn (fun t : ℝ => cexp (-(t * u)) * k t) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => u * cexp (-(x * u)) * ∫ t in (0 : ℝ)..x, k t) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), u * cexp (-(x * u)) * ∫ t in (0 : ℝ)..x, k t =
        ∫ t in Ioi (0 : ℝ), cexp (-(t * u)) * k t := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hre : (-u).re < 0 := by simpa using hu
  have hexp : IntegrableOn (fun t : ℝ => u * cexp (-u * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hre 0).const_mul u
  have hconv : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, ContinuousLinearMap.mul ℝ ℂ
      (cexp (-(t * u)) * k t) (u * cexp (-u * ((x - t : ℝ) : ℂ))) =
      u * cexp (-(x * u)) * ∫ t in (0 : ℝ)..x, k t := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : cexp (-(x * u)) = cexp (-(t * u)) * cexp (-u * ((x - t : ℝ) : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    simp only [ContinuousLinearMap.mul_apply', this]
    ring
  constructor
  · have h := integrable_posConvolution hk hexp (ContinuousLinearMap.mul ℝ ℂ)
    rw [posConvolution, integrable_indicator_iff measurableSet_Ioi] at h
    exact h.congr_fun (fun x _ => hconv x) measurableSet_Ioi
  · have h := integral_posConvolution hk hexp (ContinuousLinearMap.mul ℝ ℂ)
    simp only [hconv] at h
    rw [h, ContinuousLinearMap.mul_apply', integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
    simp [hu0]

theorem one_add_ne_zero {b : ℂ} (hb : b ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) : 1 + (t : ℂ) * b ≠ 0 :=
  slitPlane_ne_zero (one_add_mem_slitPlane hb ht)

theorem two_add_ne_zero {b : ℂ} (hb : b ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    2 + (t : ℂ) * b ≠ 0 := by
  have h := mul_ne_zero two_ne_zero (one_add_ne_zero hb (div_nonneg ht zero_le_two))
  rwa [show (2 : ℂ) * (1 + ((t / 2 : ℝ) : ℂ) * b) = 2 + t * b by push_cast; ring] at h

/-- The integral of `b / (1 + t b)`. -/
theorem integral_div_one_add {b : ℂ} (hb : b ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => b / (1 + t * b)) volume 0 x ∧
      ∫ t in (0 : ℝ)..x, b / (1 + t * b) = log (1 + x * b) := by
  have hi : IntervalIntegrable (fun t : ℝ => b / (1 + t * b)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    exact (ContinuousAt.div (f := fun _ : ℝ => b) (g := fun t : ℝ => 1 + (t : ℂ) * b)
      (by fun_prop) (by fun_prop) (one_add_ne_zero hb ht.1)).continuousWithinAt
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => log (1 + t * b))
    (fun t ht => ?_) hi]
  · simp
  rw [uIcc_of_le hx] at ht
  have h : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * b) b t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const b).const_add 1
  exact h.clog_real (one_add_mem_slitPlane hb ht.1)

/-- The convolution of `b / (1 + t b)` with itself. -/
theorem integral_mul_div_one_add {b : ℂ} (hb : b ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, b / (1 + t * b) * (b / (1 + ((x - t : ℝ) : ℂ) * b)) =
      b * (2 * log (1 + x * b) / (2 + x * b)) := by
  obtain ⟨hi, hlog⟩ := integral_div_one_add hb hx
  have hi' : IntervalIntegrable (fun t : ℝ => b / (1 + ((x - t : ℝ) : ℂ) * b)) volume 0 x := by
    simpa using (hi.comp_sub_left x).symm
  have hlog' : ∫ t in (0 : ℝ)..x, b / (1 + ((x - t : ℝ) : ℂ) * b) = log (1 + x * b) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => b / (1 + (t : ℂ) * b)) x]
    simpa using hlog
  have h2 := two_add_ne_zero hb hx
  have key : ∀ t ∈ uIcc (0 : ℝ) x, b / (1 + t * b) * (b / (1 + ((x - t : ℝ) : ℂ) * b)) =
      b / (2 + x * b) * (b / (1 + t * b) + b / (1 + ((x - t : ℝ) : ℂ) * b)) := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have e1 := one_add_ne_zero hb ht.1
    have e2 := one_add_ne_zero hb (sub_nonneg.mpr ht.2)
    rw [div_mul_div_comm, div_add_div _ _ e1 e2, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero e1 e2) (mul_ne_zero h2 (mul_ne_zero e1 e2))]
    push_cast
    ring
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi hi', hlog, hlog']
  ring

/-- The Laplace integral of the transform of `φ²` is the square of that of `log (1 + ζ)`. -/
theorem laplace_sq {u b : ℂ} (hu : 0 < u.re) (hb : b ∈ slitPlane) {g : ℂ → ℂ} (h0 : g 0 = 0)
    (hg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (2 * log (1 + x * b) / (2 + x * b)) (x * b)) :
    IntegrableOn (fun x : ℝ => u * cexp (-(x * u)) * g (x * b)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), u * cexp (-(x * u)) * g (x * b) = laplace u b ^ 2 := by
  have hk : IntegrableOn (fun t : ℝ => cexp (-(t * u)) * (b / (1 + t * b))) (Ioi 0) := by
    obtain ⟨m, hm, he⟩ := eventually_le_norm_one_add hb
    refine Integrable.mono' ((integrableOn_pow_mul_exp 0 hu).const_mul (‖b‖ / m))
      (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    rw [norm_mul, norm_div, pow_zero, one_mul, mul_comm]
    exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg b) hm
      (he.self_of_nhds.2 t (le_of_lt ht))) (norm_exp_neg_le (le_of_lt ht) le_rfl)
      (norm_nonneg _) (by positivity)
  have hφ : laplace u b = ∫ t in Ioi (0 : ℝ), cexp (-(t * u)) * (b / (1 + t * b)) := by
    rw [← (integral_exp_mul_primitive hu hk).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [integrand, (integral_div_one_add hb (le_of_lt hx)).2]
  have hconv : ∀ x ∈ Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x, ContinuousLinearMap.mul ℝ ℂ
      (cexp (-(t * u)) * (b / (1 + t * b)))
      (cexp (-(((x - t : ℝ) : ℂ) * u)) * (b / (1 + ((x - t : ℝ) : ℂ) * b))) =
      cexp (-(x * u)) * (b * (2 * log (1 + x * b) / (2 + x * b))) := by
    intro x hx
    rw [← integral_mul_div_one_add hb (le_of_lt hx), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : cexp (-(x * u)) = cexp (-(t * u)) * cexp (-(((x - t : ℝ) : ℂ) * u)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    simp only [ContinuousLinearMap.mul_apply', this]
    ring
  have hk₂ : IntegrableOn
      (fun x : ℝ => cexp (-(x * u)) * (b * (2 * log (1 + x * b) / (2 + x * b)))) (Ioi 0) := by
    have h := integrable_posConvolution hk hk (ContinuousLinearMap.mul ℝ ℂ)
    rw [posConvolution, integrable_indicator_iff measurableSet_Ioi] at h
    exact h.congr_fun hconv measurableSet_Ioi
  have hprim : ∀ x ∈ Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x,
      b * (2 * log (1 + t * b) / (2 + t * b)) = g (x * b) := by
    intro x hx
    have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => g (t * b))
        (b * (2 * log (1 + t * b) / (2 + t * b))) t := fun t ht => by
      rw [uIcc_of_le (le_of_lt hx)] at ht
      exact (HasDerivAt.scomp t (hg t ht.1)
        ((hasDerivAt_id t).ofReal_comp.mul_const b)).congr_deriv (by simp)
    have hi : ContinuousOn (fun t : ℝ => b * (2 * log (1 + t * b) / (2 + t * b))) (uIcc 0 x) :=
      fun t ht => by
        rw [uIcc_of_le (le_of_lt hx)] at ht
        exact ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop) (ContinuousAt.div
          (f := fun t : ℝ => 2 * log (1 + (t : ℂ) * b)) (g := fun t : ℝ => 2 + (t : ℂ) * b)
          (ContinuousAt.mul (by fun_prop) (ContinuousAt.clog (by fun_prop)
            (one_add_mem_slitPlane hb ht.1))) (by fun_prop) (two_add_ne_zero hb ht.1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
    simp [h0]
  obtain ⟨h1, h2⟩ := integral_exp_mul_primitive hu hk₂
  refine ⟨h1.congr_fun (fun x hx => by simp only [hprim x hx]) measurableSet_Ioi, ?_⟩
  rw [hφ, sq]
  have h := integral_posConvolution hk hk (ContinuousLinearMap.mul ℝ ℂ)
  rw [ContinuousLinearMap.mul_apply'] at h
  rw [← h, setIntegral_congr_fun measurableSet_Ioi hconv, ← h2]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp only [hprim x hx]

/-- A half-plane that contains a ray off the cut and misses the points from `-1` on. -/
theorem exists_halfPlane {b : ℂ} (hb : b ∈ slitPlane) :
    ∃ d : ℂ, 0 < d.re ∧ 0 ≤ (b * d).re := by
  rcases mem_slitPlane_iff.mp hb with h | h
  · exact ⟨1, by simp, by simpa using h.le⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨-b.im, -b.re⟩, by simpa using h, by simp [mul_re]; linarith⟩
  · exact ⟨⟨b.im, b.re⟩, h, by simp [mul_re]; linarith⟩

/-- The transform of `φ²` near a ray off the cut. -/
theorem exists_transform_sq {b : ℂ} (hb : b ∈ slitPlane) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ HasFPowerSeriesAt g (borelSeries (logSeries ^ 2)) 0 ∧
      ∀ x : ℝ, 0 ≤ x → AnalyticAt ℂ g (x * b) ∧
        HasDerivAt g (2 * log (1 + x * b) / (2 + x * b)) (x * b) := by
  obtain ⟨d, hd, hbd⟩ := exists_halfPlane hb
  set W : Set ℂ := {z | 0 < ((1 + z) * d).re} with hW
  have hopen : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hconv : Convex ℝ W := by
    intro z hz w hw s t hs ht hst
    have e : ((1 + (s • z + t • w)) * d).re = s * ((1 + z) * d).re + t * ((1 + w) * d).re := by
      have : (1 : ℂ) = s + t := by exact_mod_cast hst.symm
      rw [← re_ofReal_mul, ← re_ofReal_mul, ← add_re]
      congr 1
      simp only [real_smul]
      linear_combination d * this
    rw [hW, Set.mem_ofPred_eq, e]
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      rw [zero_mul, zero_add, one_mul]
      exact hw
    · exact add_pos_of_pos_of_nonneg (mul_pos hs hz) (mul_nonneg ht (le_of_lt hw))
  have hslit : ∀ z ∈ W, 1 + z ∈ slitPlane := by
    intro z hz
    by_contra h
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    rw [hW, Set.mem_ofPred_eq, mul_re, h.2, zero_mul, sub_zero] at hz
    nlinarith [h.1]
  have hne : ∀ z ∈ W, 2 + z ≠ 0 := fun z hz h => by
    have := hslit z hz
    rw [show 1 + z = -1 by linear_combination h] at this
    simp [mem_slitPlane_iff] at this
    linarith
  have hray : ∀ x : ℝ, 0 ≤ x → (x : ℂ) * b ∈ W := fun x hx => by
    rw [hW, Set.mem_ofPred_eq, add_mul, one_mul, add_re, mul_assoc, re_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg hx hbd)
  have hdiff : DifferentiableOn ℂ (fun z => 2 * log (1 + z) / (2 + z)) W := fun z hz =>
    (DifferentiableAt.div (((differentiableAt_id.const_add 1).clog (hslit z hz)).const_mul 2)
      (differentiableAt_id.const_add 2) (hne z hz)).differentiableWithinAt
  obtain ⟨g, hg⟩ := hconv.exists_forall_hasDerivWithinAt hdiff
  have hg' : ∀ z ∈ W, HasDerivAt (fun z => g z - g 0) (2 * log (1 + z) / (2 + z)) z := fun z hz =>
    ((hg z hz).hasDerivAt (hopen.mem_nhds hz)).sub_const _
  have h0 : (0 : ℂ) ∈ W := by simpa using hray 0 le_rfl
  refine ⟨fun z => g z - g 0, sub_self _, hasFPowerSeriesAt_sq_logSeries (sub_self _)
    ((hopen.eventually_mem h0).mono hg'), fun x hx => ⟨?_, hg' _ (hray x hx)⟩⟩
  exact analyticAt_iff_eventually_differentiableAt.mpr
    ((hopen.eventually_mem (hray x hx)).mono fun z hz => (hg' z hz).differentiableAt)

/-- Along a ray off the cut the sum of `φ²` is the square of the sum of `φ`. -/
theorem hasBorelSumAlong_sq {τ s : ℂ} {α : ℝ} (hα : 0 < Real.cos α)
    (hb : (Circle.exp α : ℂ) * τ ∈ slitPlane) (h : HasBorelSumAlong logSeries τ α s) :
    HasBorelSumAlong (logSeries ^ 2) τ α (s ^ 2) := by
  obtain ⟨g, h0, hg, hray⟩ := exists_transform_sq hb
  have hu : 0 < (Circle.exp α : ℂ).re := by rwa [re_circle]
  obtain ⟨h1, h2⟩ := laplace_sq hu hb h0 fun x hx => (hray x hx).2
  rw [sum_unique h (hasBorelSumAlong_logSeries hα hb), ← h2]
  refine ⟨g, hg, fun t ht => ?_, ?_⟩
  · rw [mul_assoc]; exact (hray t ht).1
  · refine (intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id).congr fun R => ?_
    simp only [id, mul_assoc]

/-- **Primitives continue along a path**: functions that are analytic at the points of the path,
neighbours equal near it, have primitives with the same property. -/
theorem exists_primitive_along {γ : C(I, ℂ)} {h : I → ℂ → ℂ}
    (ha : ∀ t, AnalyticAt ℂ (h t) (γ t)) (hs : ∀ t, ∀ᶠ s in 𝓝 t, h s =ᶠ[𝓝 (γ s)] h t) :
    ∃ F : I → ℂ → ℂ, F 0 (γ 0) = 0 ∧ (∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (F t) (h t z) z) ∧
      ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t := by
  have hball : ∀ t, ∃ r > 0, DifferentiableOn ℂ (h t) (Metric.ball (γ t) r) := fun t => by
    obtain ⟨r, hr, h'⟩ := Metric.eventually_nhds_iff_ball.mp
      (analyticAt_iff_eventually_differentiableAt.mp (ha t))
    exact ⟨r, hr, fun z hz => (h' z hz).differentiableWithinAt⟩
  choose r hr hd using hball
  have hprim : ∀ t, ∃ G : ℂ → ℂ, ∀ z ∈ Metric.ball (γ t) (r t), HasDerivAt G (h t z) z :=
    fun t => by
      obtain ⟨G, hG⟩ := (convex_ball _ _).exists_forall_hasDerivWithinAt (hd t)
      exact ⟨G, fun z hz => (hG z hz).hasDerivAt (Metric.isOpen_ball.mem_nhds hz)⟩
  choose G hG using hprim
  -- parameters at distance less than `ε` share a ball
  obtain ⟨ε, hε, hcov⟩ : ∃ ε > 0, ∀ s, ∃ t, ∀ u, dist u s < ε →
      γ u ∈ Metric.ball (γ t) (r t) ∧ h u =ᶠ[𝓝 (γ u)] h t := by
    obtain ⟨ε, hε, h'⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (c := fun t => interior {s | γ s ∈ Metric.ball (γ t) (r t) ∧ h s =ᶠ[𝓝 (γ s)] h t})
      (fun _ => isOpen_interior) fun t _ => mem_iUnion.mpr ⟨t, mem_interior_iff_mem_nhds.mpr
        ((γ.continuous.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (hr t))).and (hs t))⟩
    refine ⟨ε, hε, fun s => (h' s trivial).imp fun t ht u hu => ?_⟩
    have hmem := interior_subset (ht hu)
    exact hmem
  choose τ hτ using hcov
  let B : I → Set ℂ := fun a => Metric.ball (γ (τ a)) (r (τ a))
  let E : I → ℂ → ℂ := fun a z => G (τ a) z - G (τ a) (γ a)
  have hE : ∀ a, ∀ z ∈ B a, HasDerivAt (E a) (h (τ a) z) z := fun a z hz =>
    (hG (τ a) z hz).sub_const _
  have key : ∀ a b, dist b a < ε → ∀ z ∈ B a ∩ B b, E a z = E a (γ b) + E b z := by
    intro a b hab
    have hb := hτ b b (by simpa using hε)
    have hopen : IsOpen (B a ∩ B b) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hpre : IsPreconnected (B a ∩ B b) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hmem : γ b ∈ B a ∩ B b := ⟨(hτ a b hab).1, hb.1⟩
    have heq : EqOn (h (τ a)) (h (τ b)) (B a ∩ B b) :=
      (((hd (τ a)).mono inter_subset_left).analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
        (((hd (τ b)).mono inter_subset_right).analyticOnNhd hopen) hpre hmem
        ((hτ a b hab).2.symm.trans hb.2)
    refine hopen.eqOn_of_deriv_eq hpre
      (fun z hz => (hE a z hz.1).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hE b z hz.2).const_add _).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_) hmem (by simp [E])
    rw [(hE a z hz.1).deriv, ((hE b z hz.2).const_add (E a (γ b))).deriv, heq hz]
  -- the constants, added up along a subdivision
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let q : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / (N + 1))
  let p : ℕ → I → I := fun k s => min s (q k)
  have hq0 : q 0 = 0 := by simp [q]
  have hq1 : q (N + 1) = 1 := by
    simp only [q]
    rw [Nat.cast_succ, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
    exact Subtype.ext (by simp [projIcc])
  have hp0 : ∀ s, p 0 s = 0 := fun s => by simp only [p, hq0]; exact min_eq_right s.2.1
  have hp1 : ∀ s, p (N + 1) s = s := fun s => by simp only [p, hq1]; exact min_eq_left s.2.2
  have hq : ∀ k, dist (q (k + 1)) (q k) < ε := fun k => by
    refine lt_of_le_of_lt (abs_projIcc_sub_projIcc _) (lt_of_eq_of_lt ?_ hN)
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hdist : ∀ (s t a b : I), dist s t < ε → dist a b < ε → dist (min s a) (min t b) < ε := by
    intro s t a b h1 h2
    have e : ∀ x y : I, ((min x y : I) : ℝ) = min (x : ℝ) y := fun x y =>
      (Subtype.mono_coe _).map_min
    rw [Subtype.dist_eq, Real.dist_eq, e, e]
    exact lt_of_le_of_lt (abs_min_sub_min_le_max _ _ _ _) (max_lt h1 h2)
  let c : I → ℂ := fun s => ∑ k ∈ Finset.range (N + 1), E (p k s) (γ (p (k + 1) s))
  have hmem : ∀ a b, dist b a < ε → γ b ∈ B a := fun a b hab => (hτ a b hab).1
  have hc : ∀ s t, dist s t < ε → c s = c t + E t (γ s) := by
    intro s t hst
    have hself : ∀ a : I, dist a a < ε := fun a => by simpa using hε
    have hst' : dist t s < ε := by rwa [dist_comm]
    have step : ∀ k, E (p k s) (γ (p (k + 1) s)) - E (p k t) (γ (p (k + 1) t)) =
        E (p (k + 1) t) (γ (p (k + 1) s)) - E (p k t) (γ (p k s)) := by
      intro k
      have h1 := key (p k t) (p k s) (hdist _ _ _ _ hst (hself _)) (γ (p (k + 1) s))
        ⟨hmem _ _ (hdist _ _ _ _ hst (hq k)), hmem _ _ (hdist _ _ _ _ (hself _) (hq k))⟩
      have h2 := key (p k t) (p (k + 1) t) (hdist _ _ _ _ (hself _) (hq k)) (γ (p (k + 1) s))
        ⟨hmem _ _ (hdist _ _ _ _ hst (hq k)), hmem _ _ (hdist _ _ _ _ hst (hself _))⟩
      linear_combination h2 - h1
    have hsum := Finset.sum_congr (rfl : Finset.range (N + 1) = _) fun k _ => step k
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => E (p k t) (γ (p k s))), hp0, hp0,
      hp1, hp1] at hsum
    have h0 : E 0 (γ 0) = 0 := by
      have := key 0 0 (hself 0) (γ 0) ⟨hmem _ _ (hself 0), hmem _ _ (hself 0)⟩
      linear_combination -this
    simp only [c]
    linear_combination hsum - h0
  have hself : ∀ a, γ a ∈ B a := fun a => hmem a a (by simpa using hε)
  refine ⟨fun t z => c t + E t z - (c 0 + E 0 (γ 0)), sub_self _, fun t => ?_, fun t => ?_⟩
  · filter_upwards [Metric.isOpen_ball.eventually_mem (hself t), (hτ t t (by simpa using hε)).2]
      with z hz hz'
    rw [hz']
    exact ((hE t z hz).const_add _).sub_const _
  · filter_upwards [Metric.ball_mem_nhds t hε] with s hst
    filter_upwards [Metric.isOpen_ball.eventually_mem (hself s),
      Metric.isOpen_ball.eventually_mem (hmem t s hst)] with z hz hz'
    rw [hc s t hst, key t s hst z ⟨hz', hz⟩]
    ring

/-- The transform of `φ²` continues along every path that misses `-1` and `-2`. -/
theorem continuesAlong_sq_logSeries {γ : C(I, ℂ)} (h0 : γ 0 = 0) (h1 : ∀ t, 1 + γ t ≠ 0)
    (h2 : ∀ t, 2 + γ t ≠ 0) : ContinuesAlong (borelSeries (logSeries ^ 2)) γ := by
  obtain ⟨l, hl, ha, hs⟩ := continuesAlong_logSeries h0 h1
  obtain ⟨F, hF0, hF, hFs⟩ := exists_primitive_along (h := fun t z => 2 * l t z / (2 + z))
    (fun t => (analyticAt_const.mul (ha t)).div (by fun_prop) (h2 t))
    fun t => (hs t).mono fun s h => h.mono fun z hz => by simp only [hz]
  refine ⟨F, ?_, fun t => analyticAt_iff_eventually_differentiableAt.mpr
    ((hF t).mono fun z h => h.differentiableAt), hFs⟩
  have hF' := hF 0
  rw [h0] at hl hF0 hF' ⊢
  refine hasFPowerSeriesAt_sq_logSeries hF0 ?_
  filter_upwards [hF', hasFPowerSeriesAt_iff_hasSum.mp hl,
    hasFPowerSeriesAt_iff_hasSum.mp hasFPowerSeriesAt_logSeries] with z hz h h'
  rwa [h.unique h'] at hz

end PowerSeries.LogLaplace

end
