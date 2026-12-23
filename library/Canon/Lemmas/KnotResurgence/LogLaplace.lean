/-
Laplace integrals of the logarithm: the Borel sums of a series with one branch point.
-/
import Canon.Analysis.BorelSummation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Borel sums of the series with Borel transform `log (1 + ζ)`

With `u` the unit vector of a direction and `b = u τ`, the sum along a ray is the integral of
`u exp (-s u) log (1 + s b)` over `s > 0`.  It does not depend on `u` as long as the ray does not
cross the negative axis, and crossing that axis changes it by `2πi exp (1/τ)`.
-/

noncomputable section

open Complex Filter MeasureTheory Set

open scoped Nat

open scoped Real Topology

namespace PowerSeries.LogLaplace

/-- The series with Borel transform `log (1 + ζ)`. -/
def logSeries : PowerSeries ℂ :=
  mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) * ((n - 1)! : ℂ)

/-- The germ of the transform, term by term. -/
theorem hasFPowerSeriesAt_iff_hasSum {f : PowerSeries ℂ} {g : ℂ → ℂ} :
    HasFPowerSeriesAt g (borelSeries f) 0 ↔
      ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n f / (n ! : ℂ) * z ^ n) (g z) := by
  rw [hasFPowerSeriesAt_iff]
  simp only [borelSeries, FormalMultilinearSeries.coeff_ofScalars, borelTransform, coeff_mk,
    zero_add, smul_eq_mul, mul_comm]

/-- A series has one Borel sum in each direction. -/
theorem sum_unique {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s s' : ℂ}
    (h : HasBorelSumAlong f τ θ s) (h' : HasBorelSumAlong f τ θ s') : s = s' := by
  obtain ⟨g, hg, ha, hs⟩ := h
  obtain ⟨g', hg', ha', hs'⟩ := h'
  let v : ℂ := (Circle.exp θ : ℂ) * τ
  let P : Set ℂ := (fun t : ℝ => (t : ℂ) * v) '' Ici 0
  have hmem : ∀ {t : ℝ}, 0 ≤ t → (t : ℂ) * Circle.exp θ * τ ∈ P := fun {t} ht =>
    ⟨t, ht, by simp only [v, mul_assoc]⟩
  have hin : ∀ k : ℂ → ℂ, (∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ k (t * Circle.exp θ * τ)) →
      AnalyticOnNhd ℂ k P := fun k hk z hz => by
    obtain ⟨t, ht, rfl⟩ := hz
    simpa only [v, mul_assoc] using hk t ht
  have hP : IsPreconnected P :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * v).continuousOn
  have he : g =ᶠ[𝓝 0] g' := by
    filter_upwards [hasFPowerSeriesAt_iff_hasSum.mp hg, hasFPowerSeriesAt_iff_hasSum.mp hg']
      with z hz hz'
    exact hz.unique hz'
  have heq := (hin g ha).eqOn_of_preconnected_of_eventuallyEq (hin g' ha') hP
    ⟨0, Set.self_mem_Ici, by simp⟩ he
  refine tendsto_nhds_unique hs (hs'.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hR] at ht
  simp only [heq (hmem ht.1)]

/-- The series `1` has the sum `1` where the Laplace integral converges. -/
theorem sum_one (τ : ℂ) {θ : ℝ} (hθ : 0 < Real.cos θ) :
    HasBorelSumAlong (1 : PowerSeries ℂ) τ θ 1 := by
  refine ⟨fun _ => 1, hasFPowerSeriesAt_iff_hasSum.mpr (Eventually.of_forall fun z => ?_),
    fun _ _ => analyticAt_const, ?_⟩
  · have h := hasSum_single (f := fun n => coeff n (1 : PowerSeries ℂ) / (n ! : ℂ) * z ^ n) 0
      fun n hn => by simp [coeff_one, hn]
    simpa using h
  · set u : ℂ := (Circle.exp θ : ℂ) with hu
    have hre : (-u).re < 0 := by
      rw [neg_re, hu, Circle.coe_exp, exp_ofReal_mul_I_re]; linarith
    have hne : u ≠ 0 := fun h => by simp [h] at hre
    have h := intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_exp_mul_complex_Ioi hre 0).const_mul u) tendsto_id
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0] at h
    simpa [hne, mul_comm] using h

/-- The function `u exp (-s u) log (1 + s b)` of `s`.  For `b = u τ` and `ζ = s u` it is the
integrand `exp (-ζ) log (1 + ζ τ)` times `dζ/ds = u`. -/
def integrand (u b : ℂ) (s : ℝ) : ℂ := u * cexp (-(s * u)) * log (1 + s * b)

/-- The integral of `integrand u b` over `s > 0`.  For `b = u τ` it is that of
`exp (-ζ) log (1 + ζ τ)` along the ray of `u`: the Borel sum at `τ` in the direction of `u` of the
series with Borel transform `log (1 + ζ)` (`hasBorelSumAlong_logSeries`). -/
def laplace (u b : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), integrand u b s

/-- The Borel transform of `logSeries` is `log (1 + ζ)`. -/
theorem hasFPowerSeriesAt_logSeries :
    HasFPowerSeriesAt (fun z => log (1 + z)) (borelSeries logSeries) 0 := by
  refine hasFPowerSeriesAt_iff_hasSum.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  refine (hasSum_taylorSeries_log (by simpa using hz)).congr_fun fun n => ?_
  rw [logSeries, coeff_mk]
  rcases n with - | n
  · simp
  · rw [if_neg n.succ_ne_zero, Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- A ray from `0` in a direction other than the negative one misses the cut. -/
theorem one_add_mem_slitPlane {b : ℂ} (hb : b ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    1 + (s : ℂ) * b ∈ slitPlane := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases mem_slitPlane_iff.mp hb with h | h
  · exact mem_slitPlane_iff.mpr (.inl (by simp; positivity))
  · exact mem_slitPlane_iff.mpr (.inr (by simp [hs.ne', h]))

/-- A continuous logarithm of `1` vanishing at a point vanishes near it. -/
theorem eventually_eq_zero_of_exp_eq_one {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hc : ContinuousAt f x) (h0 : f x = 0) (he : ∀ᶠ y in 𝓝 x, cexp (f y) = 1) :
    ∀ᶠ y in 𝓝 x, f y = 0 := by
  filter_upwards [he, hc.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [h0])]
    with y hy hlt
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hy
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hn
  · exfalso
    rw [hn] at hlt
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    simp [Complex.norm_intCast, abs_of_pos Real.pi_pos] at hlt
    nlinarith [Real.pi_gt_three]

/-- The transform of `logSeries` continues along every path that misses `-1`. -/
theorem continuesAlong_logSeries {γ : C(unitInterval, ℂ)} (h0 : γ 0 = 0)
    (hne : ∀ t, 1 + γ t ≠ 0) : ContinuesAlong (borelSeries logSeries) γ := by
  obtain ⟨L, hL⟩ : ∃ L : C(unitInterval, ℂ), L 0 = 0 ∧ ∀ t, cexp (L t) = 1 + γ t := by
    let δ : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨1 + γ t, hne t⟩, by fun_prop⟩
    have hδ : δ 0 = ⟨cexp 0, exp_ne_zero 0⟩ := Subtype.ext (by simp [δ, h0])
    exact ⟨isCoveringMap_exp.liftPath δ 0 hδ, isCoveringMap_exp.liftPath_zero δ 0 hδ,
      fun t => congrArg Subtype.val (congrFun (isCoveringMap_exp.liftPath_lifts δ 0 hδ) t)⟩
  let g : unitInterval → ℂ → ℂ := fun t z => L t + log ((1 + z) / (1 + γ t))
  have hga : ∀ t z, (1 + z) / (1 + γ t) ∈ slitPlane → AnalyticAt ℂ (g t) z := fun t z h =>
    analyticAt_const.add (AnalyticAt.clog (by fun_prop) h)
  have hge : ∀ t z, 1 + z ≠ 0 → cexp (g t z) = 1 + z := fun t z h => by
    simp only [g]
    rw [exp_add, hL.2, exp_log (div_ne_zero h (hne t)), mul_div_cancel₀ _ (hne t)]
  have hone : ∀ t, (1 + γ t) / (1 + γ t) ∈ slitPlane := fun t => by simp [div_self (hne t)]
  refine ⟨g, ?_, fun t => hga t _ (hone t), fun t => ?_⟩
  · simpa [g, h0, hL.1] using hasFPowerSeriesAt_logSeries
  have hin : ∀ᶠ s in 𝓝 t, (1 + γ s) / (1 + γ t) ∈ slitPlane :=
    ((by fun_prop : Continuous fun s => (1 + γ s) / (1 + γ t)).tendsto t).eventually_mem
      (isOpen_slitPlane.mem_nhds (hone t))
  have hmid : ∀ᶠ s in 𝓝 t, g t (γ s) - L s = 0 := by
    refine eventually_eq_zero_of_exp_eq_one
      (((hga t _ (hone t)).continuousAt.comp γ.continuous.continuousAt).sub
        L.continuous.continuousAt) (by simp [g, div_self (hne t)]) (Eventually.of_forall fun s => ?_)
    rw [exp_sub, hge t _ (hne s), hL.2, div_self (hne s)]
  filter_upwards [hin, hmid] with s hs hs'
  have hgs : g s (γ s) = L s := by simp [g, div_self (hne s)]
  refine (eventually_eq_zero_of_exp_eq_one
    ((hga s _ (hone s)).continuousAt.sub (hga t _ hs).continuousAt)
    (by simp only [Pi.sub_apply]; rw [hgs, ← neg_sub, hs', neg_zero]) ?_).mono
    fun z hz => sub_eq_zero.mp hz
  filter_upwards [(by fun_prop : Continuous fun z : ℂ => 1 + z).continuousAt.eventually_ne (hne s)]
    with z hz
  rw [Pi.sub_apply, exp_sub, hge s z hz, hge t z hz, div_self hz]

/-- Near a point off the cut the rays keep away from `-1`. -/
theorem eventually_le_norm_one_add {b₀ : ℂ} (hb : b₀ ∈ slitPlane) :
    ∃ m > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, b ∈ slitPlane ∧ ∀ s : ℝ, 0 ≤ s → m ≤ ‖1 + (s : ℂ) * b‖ := by
  have hslit := isOpen_slitPlane.mem_nhds hb
  rcases mem_slitPlane_iff.mp hb with h | h
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hslit, continuous_re.continuousAt.eventually (lt_mem_nhds h)] with b hb' hre
    refine ⟨hb', fun s hs => ?_⟩
    exact le_trans (by simp; positivity) (re_le_norm _)
  · have hb0 : b₀ ≠ 0 := fun h0 => h (by simp [h0])
    have hpos : 0 < |b₀.im| / ‖b₀‖ := div_pos (abs_pos.mpr h) (norm_pos_iff.mpr hb0)
    refine ⟨|b₀.im| / ‖b₀‖ / 2, half_pos hpos, ?_⟩
    have hc : ContinuousAt (fun b : ℂ => |b.im| / ‖b‖) b₀ :=
      (by fun_prop : Continuous fun b : ℂ => |b.im|).continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hb0)
    filter_upwards [hslit, hc.eventually (lt_mem_nhds (half_lt_self hpos)),
      continuousAt_id.eventually_ne hb0] with b hb' hlt hne
    refine ⟨hb', fun s _ => hlt.le.trans ?_⟩
    refine (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr ?_
    calc |b.im| = |((1 + (s : ℂ) * b) * (starRingEnd ℂ) b).im| := by
          simp [mul_im, mul_re]; ring_nf; simp
      _ ≤ ‖1 + (s : ℂ) * b‖ * ‖b‖ := by
          refine (abs_im_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]

/-- A crude bound of the logarithm in an annulus. -/
theorem norm_log_le {z : ℂ} {a c : ℝ} (ha : 0 < a) (h₁ : a ≤ ‖z‖) (h₂ : ‖z‖ ≤ c) :
    ‖log z‖ ≤ |Real.log a| + |Real.log c| + π := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [log_re, abs_le]
    have l1 := Real.log_le_log ha h₁
    have l2 := Real.log_le_log (ha.trans_le h₁) h₂
    constructor <;>
      linarith [neg_abs_le (Real.log a), le_abs_self (Real.log c), abs_nonneg (Real.log a),
        abs_nonneg (Real.log c)]
  · rw [log_im]; exact abs_arg_le_pi z

/-- The bound of the logarithm that the rays of slope at most `B` share. -/
theorem norm_log_one_add_le {b : ℂ} {s m B : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    (h : m ≤ ‖1 + (s : ℂ) * b‖) (hB : ‖b‖ ≤ B) :
    ‖log (1 + (s : ℂ) * b)‖ ≤ |Real.log m| + s * B + π := by
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  have hup : ‖1 + (s : ℂ) * b‖ ≤ 1 + s * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hs)
  refine (norm_log_le hm h hup).trans ?_
  have h1 : (1 : ℝ) ≤ 1 + s * B := le_add_of_nonneg_right (mul_nonneg hs hB0)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)]

/-- For `c ≤ re u` and `s ≥ 0` the norm of `exp (-s u)` is at most `exp (-s c)`. -/
theorem norm_exp_neg_le {u : ℂ} {s c : ℝ} (hs : 0 ≤ s) (hu : c ≤ u.re) :
    ‖cexp (-((s : ℂ) * u))‖ ≤ Real.exp (-(s * c)) := by
  rw [Complex.norm_exp, neg_re, re_ofReal_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hu hs))

/-- A power of `s` times a decaying exponential is integrable on the positive half-line. -/
theorem integrableOn_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-(s * c))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
    (lt_of_lt_of_le neg_one_lt_zero n.cast_nonneg) one_pos hc).congr_fun (fun s _ => ?_)
    measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul, mul_comm c s]

/-- A polynomial of degree `2` times a decaying exponential is integrable. -/
theorem integrableOn_quadratic_mul_exp (k₀ k₁ k₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => (k₀ + k₁ * s + k₂ * s ^ 2) * Real.exp (-(s * c))) (Ioi 0) :=
  IntegrableOn.congr_fun ((((integrableOn_pow_mul_exp 0 hc).const_mul k₀).add
    ((integrableOn_pow_mul_exp 1 hc).const_mul k₁)).add
    ((integrableOn_pow_mul_exp 2 hc).const_mul k₂))
    (fun s _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- The integrand is measurable in `s`. -/
theorem measurable_integrand (u b : ℂ) : Measurable (integrand u b) :=
  (by fun_prop : Continuous fun s : ℝ => u * cexp (-(s * u))).measurable.mul
    (Complex.measurable_log.comp
      (by fun_prop : Continuous fun s : ℝ => 1 + (s : ℂ) * b).measurable)

/-- The integrand is integrable when `re u > 0` and `b` lies in the slit plane. -/
theorem integrableOn_integrand {u b : ℂ} (hu : 0 < u.re) (hb : b ∈ slitPlane) :
    IntegrableOn (integrand u b) (Ioi 0) := by
  obtain ⟨m, hm, he⟩ := eventually_le_norm_one_add hb
  have hlow := he.self_of_nhds.2
  refine Integrable.mono' (integrableOn_quadratic_mul_exp (‖u‖ * (|Real.log m| + π))
    (‖u‖ * ‖b‖) 0 hu) (measurable_integrand u b).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
  rw [integrand, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_exp_neg_le (le_of_lt hs) le_rfl)
    (norm_nonneg u)) (norm_log_one_add_le (le_of_lt hs) hm (hlow s (le_of_lt hs)) le_rfl)
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

/-- The Borel sum of `logSeries` along a ray off the cut. -/
theorem hasBorelSumAlong_logSeries {τ : ℂ} {α : ℝ} (hα : 0 < Real.cos α)
    (hb : (Circle.exp α : ℂ) * τ ∈ slitPlane) :
    HasBorelSumAlong logSeries τ α (laplace (Circle.exp α) ((Circle.exp α : ℂ) * τ)) := by
  refine ⟨fun z => log (1 + z), hasFPowerSeriesAt_logSeries, fun t ht => ?_, ?_⟩
  · refine AnalyticAt.clog (by fun_prop) ?_
    rw [mul_assoc]; exact one_add_mem_slitPlane hb ht
  · have hre : 0 < (Circle.exp α : ℂ).re := by
      rwa [Circle.coe_exp, exp_ofReal_mul_I_re]
    refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_integrand hre hb)
      tendsto_id).congr' (Eventually.of_forall fun R => ?_)
    simp only [integrand, id, mul_assoc]

/-- The integral is differentiable along affine lines off the cut. -/
theorem differentiableAt_laplace {p₀ p₁ q₀ q₁ z₀ : ℂ} (ha : 0 < (p₀ + p₁ * z₀).re)
    (hb : q₀ + q₁ * z₀ ∈ slitPlane) :
    DifferentiableAt ℂ (fun z => laplace (p₀ + p₁ * z) (q₀ + q₁ * z)) z₀ := by
  obtain ⟨m, hm, he⟩ := eventually_le_norm_one_add hb
  set a : ℂ → ℂ := fun z => p₀ + p₁ * z
  set b : ℂ → ℂ := fun z => q₀ + q₁ * z
  have hac : Continuous a := by fun_prop
  have hbc : Continuous b := by fun_prop
  set c := (a z₀).re / 2
  set A := ‖a z₀‖ + 1
  set B := ‖b z₀‖ + 1
  have hc : 0 < c := half_pos ha
  have hU : ∀ᶠ z in 𝓝 z₀, c ≤ (a z).re ∧ ‖a z‖ ≤ A ∧ ‖b z‖ ≤ B ∧
      b z ∈ slitPlane ∧ ∀ s : ℝ, 0 ≤ s → m ≤ ‖1 + (s : ℂ) * b z‖ := by
    filter_upwards [(continuous_re.comp hac).continuousAt.eventually (le_mem_nhds (half_lt_self ha)),
      hac.norm.continuousAt.eventually (ge_mem_nhds (lt_add_one ‖a z₀‖)),
      hbc.norm.continuousAt.eventually (ge_mem_nhds (lt_add_one ‖b z₀‖)),
      hbc.continuousAt.eventually he] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  let F' : ℂ → ℝ → ℂ := fun z s =>
    (p₁ * cexp (-(s * a z)) + a z * (cexp (-(s * a z)) * (-(s * p₁)))) * log (1 + s * b z) +
      a z * cexp (-(s * a z)) * (s * q₁ / (1 + s * b z))
  set P := ‖p₁‖
  set Q := ‖q₁‖
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z => integrand (a z) (b z))
    (F' := F') hU (Eventually.of_forall fun z => (measurable_integrand _ _).aestronglyMeasurable)
    (integrableOn_integrand ha hb) ?_ ?_
    (integrableOn_quadratic_mul_exp (P * (|Real.log m| + π))
      (P * B + A * P * (|Real.log m| + π) + A * Q / m) (A * P * B) hc) ?_).2.differentiableAt
  · refine Measurable.aestronglyMeasurable ?_
    simp only [F']
    exact ((by fun_prop : Continuous fun s : ℝ =>
        p₁ * cexp (-(s * a z₀)) + a z₀ * (cexp (-(s * a z₀)) * (-(s * p₁)))).measurable.mul
      (Complex.measurable_log.comp
        (by fun_prop : Continuous fun s : ℝ => 1 + (s : ℂ) * b z₀).measurable)).add
      ((by fun_prop : Continuous fun s : ℝ => a z₀ * cexp (-(s * a z₀))).measurable.mul
        ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) * q₁).measurable.div
          (by fun_prop : Continuous fun s : ℝ => 1 + (s : ℂ) * b z₀).measurable))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs z hz => ?_)
    obtain ⟨h1, h2, h3, -, h5⟩ := hz
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hE := norm_exp_neg_le hs0 h1
    have hL := norm_log_one_add_le hs0 hm (h5 s hs0) h3
    have hR : ‖(s : ℂ) * q₁ / (1 + (s : ℂ) * b z)‖ ≤ s * Q / m := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact div_le_div_of_nonneg_left (by positivity) hm (h5 s hs0)
    simp only [F']
    refine (norm_add_le _ _).trans ?_
    calc ‖(p₁ * cexp (-(s * a z)) + a z * (cexp (-(s * a z)) * (-(s * p₁)))) * log (1 + s * b z)‖ +
          ‖a z * cexp (-(s * a z)) * (s * q₁ / (1 + s * b z))‖
        ≤ (P * Real.exp (-(s * c)) + A * (Real.exp (-(s * c)) * (s * P))) *
            (|Real.log m| + s * B + π) + A * Real.exp (-(s * c)) * (s * Q / m) := by
          rw [norm_mul, norm_mul]
          refine add_le_add (mul_le_mul ((norm_add_le _ _).trans ?_) hL (norm_nonneg _)
            (by positivity)) (mul_le_mul ?_ hR (norm_nonneg _) (by positivity))
          · simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0]
            gcongr
          · rw [norm_mul]; gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs z hz => ?_)
    obtain ⟨-, -, -, h4, -⟩ := hz
    have ha' : HasDerivAt a p₁ z := by
      simpa [a] using ((hasDerivAt_id z).const_mul p₁).const_add p₀
    have hb' : HasDerivAt b q₁ z := by
      simpa [b] using ((hasDerivAt_id z).const_mul q₁).const_add q₀
    exact (ha'.mul (ha'.const_mul (s : ℂ)).neg.cexp).mul
      (((hb'.const_mul (s : ℂ)).const_add 1).clog (one_add_mem_slitPlane h4 (le_of_lt hs)))

/-- Scaling the two parameters by a positive number does not change the integral. -/
theorem laplace_smul {t : ℝ} (ht : 0 < t) (u b : ℂ) :
    laplace ((t : ℂ) * u) ((t : ℂ) * b) = laplace u b := by
  have h : ∀ s : ℝ, integrand ((t : ℂ) * u) ((t : ℂ) * b) s = t • integrand u b (t * s) := by
    intro s
    simp only [integrand, real_smul]
    push_cast
    ring_nf
  simp only [laplace, h, integral_smul]
  rw [integral_comp_mul_left_Ioi' (integrand u b) 0 ht, mul_zero]

/-- The integral does not depend on the direction within a half-plane free of the cut. -/
theorem laplace_eq_laplace {τ d : ℂ} (hd : ∀ z : ℂ, 0 < (z * d).re → z ∈ slitPlane) {u v : ℂ}
    (hu : 0 < u.re) (hu' : 0 < (u * τ * d).re) (hv : 0 < v.re) (hv' : 0 < (v * τ * d).re) :
    laplace u (u * τ) = laplace v (v * τ) := by
  let W : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < (z * τ * d).re}
  have hopen : IsOpen W :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (by fun_prop))
  have hconv : Convex ℝ W := (convex_halfSpace_gt ⟨fun x y => by simp,
      fun r x => by simp⟩ 0).inter
    (convex_halfSpace_gt (f := fun z : ℂ => (z * τ * d).re) ⟨fun x y => by simp [add_mul],
      fun r x => by simp [mul_assoc]⟩ 0)
  let f : ℂ → ℂ := fun z => laplace z (z * τ)
  have hdiff : ∀ z ∈ W, DifferentiableAt ℂ f z := fun z hz => by
    have := differentiableAt_laplace (p₀ := 0) (p₁ := 1) (q₀ := 0) (q₁ := τ) (z₀ := z)
      (by simpa using hz.1) (by simpa [mul_comm] using hd _ hz.2)
    simpa [f, mul_comm τ] using this
  have hderiv : W.EqOn (deriv f) 0 := fun z hz => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z
    have h2 := HasDerivAt.scomp (1 : ℝ)
      (show HasDerivAt f (deriv f z) (((1 : ℝ) : ℂ) * z) by simpa using (hdiff z hz).hasDerivAt) h1
    have h3 : HasDerivAt (fun t : ℝ => f ((t : ℂ) * z)) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (f z)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
      simp only [f, mul_assoc]
      exact laplace_smul ht z (z * τ)
    have := h2.unique h3
    simpa [ne_of_gt, show z ≠ 0 from fun h => by simp [h, W] at hz] using this
  exact hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun z hz => (hdiff z hz).differentiableWithinAt) hderiv ⟨hu, hu'⟩ ⟨hv, hv'⟩

/-- A number of positive real part lies in the slit plane. -/
theorem mem_slitPlane_of_re_pos {z : ℂ} (h : 0 < (z * 1).re) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by simpa using h))

/-- A number whose product with `i` has positive real part lies in the slit plane. -/
theorem mem_slitPlane_of_re_mul_I_pos {z : ℂ} (h : 0 < (z * I).re) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inr (by simp at h; exact h.ne))

/-- A number whose product with `-i` has positive real part lies in the slit plane. -/
theorem mem_slitPlane_of_re_mul_neg_I_pos {z : ℂ} (h : 0 < (z * -I).re) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inr (by simp at h; exact h.ne'))

/-- The absolute value of `log (1 - s)` is integrable on `(0, 2]`. -/
theorem integrableOn_abs_log_one_sub :
    IntegrableOn (fun s : ℝ => |Real.log (1 - s)|) (Ioc 0 2) := by
  have h : IntervalIntegrable (fun s : ℝ => Real.log (1 - s)) volume 0 2 := by
    simpa [one_add_one_eq_two] using ((intervalIntegral.intervalIntegrable_log' (a := 1) (b := -1)).comp_sub_left 1)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two).mp h).abs

/-- The dominating function at the branch point. -/
theorem integrableOn_exp_mul_abs_log {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => Real.exp (-(s * c)) * (|Real.log (1 - s)| + s + π)) (Ioi 0) := by
  have hmeas : Measurable fun s : ℝ => Real.exp (-(s * c)) * (|Real.log (1 - s)| + s + π) :=
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * c))).measurable.mul
      (((continuous_abs.measurable.comp (Real.measurable_log.comp
        (measurable_const.sub measurable_id))).add measurable_id).add measurable_const)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_two : (0 : ℝ) ≤ 2)]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' ((integrableOn_abs_log_one_sub.add (integrableOn_const (by simp)
      (by simp) (C := 2 + π)))) hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by
      have := hs.1; positivity)]
    refine (mul_le_of_le_one_left (by have := hs.1; positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans ?_
    simp only [Pi.add_apply]
    linarith [hs.2]
  · refine Integrable.mono' ((integrableOn_quadratic_mul_exp π 2 0 hc).mono_set
      (Ioi_subset_Ioi zero_le_two)) hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
    have hs2 : 2 < s := hs
    have hl : |Real.log (1 - s)| ≤ s := by
      rw [← Real.log_abs, abs_of_neg (by linarith : 1 - s < 0), neg_sub,
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_le_sub_one_of_pos (show 0 < s - 1 by linarith)]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- On the unit circle of slopes the integrand is dominated by that function. -/
theorem norm_integrand_le {u w : ℂ} {s c K : ℝ} (hu : c ≤ u.re) (hK : ‖u‖ ≤ K) (hs : 0 < s)
    (hs1 : s ≠ 1) (hw : ‖w‖ = 1) :
    ‖integrand u w s‖ ≤ K * (Real.exp (-(s * c)) * (|Real.log (1 - s)| + s + π)) := by
  have hn : ‖(s : ℂ) * w‖ = s := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_one]
  have hlow : |1 - s| ≤ ‖1 + (s : ℂ) * w‖ := by
    have := abs_norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * w))
    rwa [norm_one, norm_neg, hn, sub_neg_eq_add] at this
  have hup : ‖1 + (s : ℂ) * w‖ ≤ 1 + s := (norm_add_le _ _).trans (by rw [hn, norm_one])
  have hl : ‖log (1 + (s : ℂ) * w)‖ ≤ |Real.log (1 - s)| + s + π := by
    refine (norm_log_le (abs_pos.mpr (sub_ne_zero.mpr hs1.symm)) hlow hup).trans ?_
    rw [Real.log_abs, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + s))]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + s by linarith)]
  rw [integrand, norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul hK (mul_le_mul (norm_exp_neg_le hs.le hu) hl (norm_nonneg _) (Real.exp_nonneg _))
    (by positivity) ((norm_nonneg u).trans hK)

/-- Crossing the negative axis changes the integral by `2πi exp (1/τ)`. -/
theorem laplace_jump {τ : ℂ} (hτ : τ.re < 0) {u v : ℂ} (hu : 0 < u.re) (hu' : (u * τ).im < 0)
    (hv : 0 < v.re) (hv' : 0 < (v * τ).im) :
    laplace v (v * τ) - laplace u (u * τ) = 2 * π * I * cexp (1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  let w : ℝ → ℂ := fun ψ => -cexp (ψ * I)
  let a : ℝ → ℂ := fun ψ => w ψ / τ
  have haτ : ∀ ψ, a ψ * τ = w ψ := fun ψ => div_mul_cancel₀ _ hτ0
  have hw1 : ∀ ψ, ‖w ψ‖ = 1 := fun ψ => by simp [w, norm_exp_ofReal_mul_I]
  have hwim : ∀ ψ, (w ψ).im = -Real.sin ψ := fun ψ => by simp [w, exp_ofReal_mul_I_im]
  have hac : Continuous a := by simp only [a, w]; fun_prop
  set u₀ : ℂ := -1 / τ with hu0
  have ha0 : a 0 = u₀ := by simp [a, w, hu0]
  have hre : 0 < u₀.re := by
    have := normSq_pos.mpr hτ0
    rw [hu0, div_re]; simp; exact div_pos (neg_pos.mpr hτ) this
  set c := u₀.re / 2
  set K := ‖u₀‖ + 1
  have hnear : ∀ᶠ ψ in 𝓝[>] (0 : ℝ), (c ≤ (a ψ).re ∧ ‖a ψ‖ ≤ K) ∧
      (c ≤ (a (-ψ)).re ∧ ‖a (-ψ)‖ ≤ K) := by
    have h : ∀ᶠ ψ in 𝓝 (0 : ℝ), c ≤ (a ψ).re ∧ ‖a ψ‖ ≤ K :=
      ((continuous_re.comp hac).continuousAt.eventually
          (le_mem_nhds (show c < (a 0).re by rw [ha0]; exact half_lt_self hre))).and
        (hac.norm.continuousAt.eventually (ge_mem_nhds (show ‖a 0‖ < K by rw [ha0]; exact lt_add_one _)))
    exact (h.and ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h)).filter_mono
      nhdsWithin_le_nhds
  have hc : 0 < c := half_pos hre
  have hconst : ∀ᶠ ψ in 𝓝[>] (0 : ℝ),
      (∫ s in Ioi (0 : ℝ), integrand (a (-ψ)) (w (-ψ)) s - integrand (a ψ) (w ψ) s) =
        laplace v (v * τ) - laplace u (u * τ) := by
    filter_upwards [hnear, Ioo_mem_nhdsGT Real.pi_pos] with ψ hψ hψ'
    have hsin := Real.sin_pos_of_mem_Ioo hψ'
    have h1 : (w ψ).im < 0 := by rw [hwim]; linarith
    have h2 : 0 < (w (-ψ)).im := by rw [hwim, Real.sin_neg]; linarith
    have e1 := laplace_eq_laplace (τ := τ) (d := I) (fun z => mem_slitPlane_of_re_mul_I_pos)
      hu (by simp at hu' ⊢; linarith) (v := a ψ) (hc.trans_le hψ.1.1) (by simpa [haτ] using h1)
    have e2 := laplace_eq_laplace (τ := τ) (d := -I) (fun z => mem_slitPlane_of_re_mul_neg_I_pos)
      hv (by simp at hv' ⊢; linarith) (v := a (-ψ)) (hc.trans_le hψ.2.1) (by simpa [haτ] using h2)
    rw [e1, e2, haτ, haτ]
    exact integral_sub
      (integrableOn_integrand (hc.trans_le hψ.2.1) (mem_slitPlane_iff.mpr (.inr h2.ne')))
      (integrableOn_integrand (hc.trans_le hψ.1.1) (mem_slitPlane_iff.mpr (.inr h1.ne)))
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun s => 2 * π * I * (u₀ * cexp (-u₀ * s))
  have hlim : Tendsto
      (fun ψ => ∫ s in Ioi (0 : ℝ), integrand (a (-ψ)) (w (-ψ)) s - integrand (a ψ) (w ψ) s)
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), g s)) := by
    have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 < s ∧ s ≠ 1 :=
      (ae_restrict_mem measurableSet_Ioi).and (Measure.ae_ne _ 1)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => 2 * (K * (Real.exp (-(s * c)) * (|Real.log (1 - s)| + s + π))))
      (Eventually.of_forall fun ψ =>
        ((measurable_integrand _ _).sub (measurable_integrand _ _)).aestronglyMeasurable)
      ?_ (((integrableOn_exp_mul_abs_log hc).const_mul K).const_mul 2) ?_
    · filter_upwards [hnear] with ψ hψ
      filter_upwards [hne] with s hs
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_integrand_le hψ.1.1 hψ.1.2 hs.1 hs.2 (hw1 ψ),
        norm_integrand_le hψ.2.1 hψ.2.2 hs.1 hs.2 (hw1 (-ψ))]
    · filter_upwards [hne] with s ⟨hs, hs1⟩
      have hA : ∀ e : ℝ → ℝ, Continuous e → e 0 = 0 →
          Tendsto (fun ψ => a (e ψ) * cexp (-(s * a (e ψ)))) (𝓝[>] 0)
            (𝓝 (u₀ * cexp (-(s * u₀)))) := fun e he he0 => by
        have : Continuous fun ψ => a (e ψ) * cexp (-((s : ℂ) * a (e ψ))) := by fun_prop
        simpa [he0, ha0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      set z₀ : ℂ := 1 + (s : ℂ) * w 0 with hz0def
      have hz0 : z₀ = ((1 - s : ℝ) : ℂ) := by simp [hz0def, w]; ring
      have hzim : ∀ ψ, (1 + (s : ℂ) * w ψ).im = -(s * Real.sin ψ) := fun ψ => by simp [hwim]
      have hzt : ∀ e : ℝ → ℝ, Continuous e → e 0 = 0 →
          Tendsto (fun ψ => 1 + (s : ℂ) * w (e ψ)) (𝓝[>] 0) (𝓝 z₀) := fun e he he0 => by
        have : Continuous fun ψ => 1 + (s : ℂ) * w (e ψ) := by simp only [w]; fun_prop
        simpa [he0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      rcases lt_or_gt_of_ne hs1 with h | h
      · have hl : ContinuousAt log z₀ :=
          continuousAt_clog (mem_slitPlane_iff.mpr (.inl (by simp [hz0]; linarith)))
        have hlimit := ((hA _ continuous_neg neg_zero).mul
            (hl.tendsto.comp (hzt _ continuous_neg neg_zero))).sub
          ((hA _ continuous_id rfl).mul (hl.tendsto.comp (hzt _ continuous_id rfl)))
        rw [sub_self] at hlimit
        simpa [g, Set.indicator_of_notMem, not_lt.mpr h.le, integrand] using hlimit
      · have hre0 : z₀.re < 0 := by simp [hz0]; linarith
        have him0 : z₀.im = 0 := by simp [hz0]
        have hlo := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre0 him0).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hzt _ continuous_id rfl, by
            filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ψ hψ
            show (1 + (s : ℂ) * w ψ).im < 0
            rw [hzim]; nlinarith [Real.sin_pos_of_mem_Ioo hψ]⟩)
        have hhi := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre0 him0).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hzt _ continuous_neg neg_zero, by
            filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ψ hψ
            show 0 ≤ (1 + (s : ℂ) * w (-ψ)).im
            rw [hzim, Real.sin_neg]; nlinarith [Real.sin_pos_of_mem_Ioo hψ]⟩)
        have hlimit := ((hA _ continuous_neg neg_zero).mul hhi).sub
          ((hA _ continuous_id rfl).mul hlo)
        have hgs : g s = u₀ * cexp (-(s * u₀)) * ((Real.log ‖z₀‖ : ℂ) + π * I) -
            u₀ * cexp (-(s * u₀)) * ((Real.log ‖z₀‖ : ℂ) - π * I) := by
          simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
          rw [show -u₀ * (s : ℂ) = -(s * u₀) by ring]
          ring
        rw [hgs]
        exact hlimit
  have hval := tendsto_nhds_unique (hlim.congr' hconst) tendsto_const_nhds
  rw [← hval, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hre) 1]
  have hu0ne : u₀ ≠ 0 := fun h => by simp [h] at hre
  field_simp
  simp [hu0, div_eq_mul_inv]

/-- The real part of the circle point at angle `θ` is `cos θ`. -/
theorem re_circle (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, exp_ofReal_mul_I_re]

/-- The imaginary part of the circle point at angle `θ` is `sin θ`. -/
theorem im_circle (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, exp_ofReal_mul_I_im]

/-- The direction `α - arg τ`, counted from `τ`, is the ray of argument `α`. -/
theorem circle_sub_arg_mul (τ : ℂ) (α : ℝ) :
    (Circle.exp (α - τ.arg) : ℂ) * τ = (‖τ‖ : ℂ) * Circle.exp α := by
  nth_rw 2 [← norm_mul_exp_arg_mul_I τ]
  rw [Circle.coe_exp, Circle.coe_exp, mul_left_comm, ← exp_add]
  congr 2
  push_cast; ring

/-- The convergence condition of the Laplace integral, seen from `τ`. -/
theorem re_mul_circle_neg (τ : ℂ) (α : ℝ) :
    (τ * Circle.exp (-α)).re = ‖τ‖ * Real.cos (α - τ.arg) := by
  have h : τ * Circle.exp (-α) = (‖τ‖ : ℂ) * Circle.exp (τ.arg - α) := by
    nth_rw 1 [← norm_mul_exp_arg_mul_I τ]
    rw [Circle.coe_exp, Circle.coe_exp, mul_assoc, ← exp_add]
    congr 2
    push_cast; ring
  rw [h, re_ofReal_mul, re_circle, ← Real.cos_neg, neg_sub]

/-- Directions that stay on the side of `τ` have the sum of the direction of `τ`. -/
theorem hasBorelSumAlong_same_side {τ d : ℂ} (hd : ∀ z : ℂ, 0 < (z * d).re → z ∈ slitPlane)
    (hτ : 0 < (τ * d).re) {θ : ℝ} (hθ : 0 < Real.cos θ)
    (hb : 0 < ((Circle.exp θ : ℂ) * τ * d).re) :
    HasBorelSumAlong logSeries τ θ (laplace 1 τ) := by
  have h := hasBorelSumAlong_logSeries hθ (hd _ hb)
  rwa [laplace_eq_laplace hd (by rwa [re_circle]) hb (v := 1) (by simp) (by simpa using hτ),
    one_mul] at h

/-- A direction across the cut from `τ` below the negative axis adds `2πi exp (1/τ)`. -/
theorem hasBorelSumAlong_crossed {τ : ℂ} (hre : τ.re < 0) (him : τ.im < 0) {θ : ℝ}
    (hθ : 0 < Real.cos θ) (hb : 0 < ((Circle.exp θ : ℂ) * τ).im) :
    HasBorelSumAlong logSeries τ θ (laplace 1 τ + 2 * π * I * cexp (1 / τ)) := by
  have h := hasBorelSumAlong_logSeries hθ (mem_slitPlane_iff.mpr (.inr hb.ne'))
  rwa [← laplace_jump hre (u := 1) (v := (Circle.exp θ : ℂ)) (by simp) (by simpa using him)
    (by rwa [re_circle]) hb, one_mul, add_sub_cancel]

/-- The sum of the direction of `τ` is analytic off the cut. -/
theorem analyticOn_laplace_one : AnalyticOn ℂ (fun τ => laplace 1 τ) slitPlane := by
  refine (DifferentiableOn.analyticOnNhd (fun τ hτ => ?_) isOpen_slitPlane).analyticOn
  have := differentiableAt_laplace (p₀ := 1) (p₁ := 0) (q₀ := 0) (q₁ := 1) (z₀ := τ)
    (by simp) (by simpa using hτ)
  simpa using this.differentiableWithinAt

/-- Off the cut the sums in all nearby directions are equal. -/
theorem eventually_hasBorelSumAlong {τ : ℂ} (hτ : τ ∈ slitPlane) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), HasBorelSumAlong logSeries τ θ (laplace 1 τ) := by
  obtain ⟨d, hd, hpos⟩ : ∃ d : ℂ, (∀ z, 0 < (z * d).re → z ∈ slitPlane) ∧ 0 < (τ * d).re := by
    rcases mem_slitPlane_iff.mp hτ with h | h
    · exact ⟨1, fun z => mem_slitPlane_of_re_pos, by simpa using h⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨I, fun z => mem_slitPlane_of_re_mul_I_pos, by simpa using h⟩
    · exact ⟨-I, fun z => mem_slitPlane_of_re_mul_neg_I_pos, by simpa using h⟩
  have hc : Continuous fun θ : ℝ => ((Circle.exp θ : ℂ) * τ * d).re := by fun_prop
  filter_upwards [Real.continuous_cos.continuousAt.eventually
      (lt_mem_nhds (show (0 : ℝ) < Real.cos 0 by simp)),
    hc.continuousAt.eventually (lt_mem_nhds (show 0 < ((Circle.exp 0 : ℂ) * τ * d).re by
      simpa using hpos))] with θ h1 h2
  exact hasBorelSumAlong_same_side hd hpos h1 h2

/-- On the cut both lateral sums exist, the upper one less the lower one being
`-2πi exp (1/τ)`. -/
theorem exists_lateralBorelSums {t : ℝ} (ht : 0 < t) :
    ∃ s₁ s₂ : ℂ, HasUpperLateralBorelSum logSeries (-t : ℂ) s₁ ∧
      HasLowerLateralBorelSum logSeries (-t : ℂ) s₂ ∧
      s₁ - s₂ = -(2 * π * I * cexp (1 / (-t : ℂ))) := by
  set τ : ℂ := -t with hτ
  have him : ∀ θ : ℝ, ((Circle.exp θ : ℂ) * τ).im = -(t * Real.sin θ) := fun θ => by
    rw [hτ, mul_im, im_circle]; simp [mul_comm]
  have hre : τ.re < 0 := by simpa [hτ] using ht
  have h1π : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  have hc1 : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1π⟩
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_mem_Ioo ⟨one_pos, by linarith⟩
  let u : ℂ := Circle.exp 1
  let v : ℂ := Circle.exp (-1)
  have hu : (u * τ).im < 0 := by rw [him]; exact neg_lt_zero.mpr (mul_pos ht hs1)
  have hv : 0 < (v * τ).im := by rw [him, Real.sin_neg]; nlinarith
  refine ⟨laplace u (u * τ), laplace v (v * τ), ?_, ?_, ?_⟩
  · show ∀ᶠ θ in 𝓝[>] (0 : ℝ), _
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one.trans h1π)] with θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hi : ((Circle.exp θ : ℂ) * τ).im < 0 := by
      rw [him]
      exact neg_lt_zero.mpr
        (mul_pos ht (Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩))
    have h := hasBorelSumAlong_logSeries hcos (mem_slitPlane_iff.mpr (.inr hi.ne))
    rwa [laplace_eq_laplace (d := I) (fun z => mem_slitPlane_of_re_mul_I_pos)
      (by rwa [re_circle]) (by simp at hi ⊢; linarith) (v := u) (by rwa [re_circle])
      (by simp at hu ⊢; linarith)] at h
  · show ∀ᶠ θ in 𝓝[<] (0 : ℝ), _
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -(π / 2) < (0 : ℝ))] with θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2]⟩
    have hi : 0 < ((Circle.exp θ : ℂ) * τ).im := by
      rw [him]
      nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 (by linarith [hθ.1, Real.pi_pos])]
    have h := hasBorelSumAlong_logSeries hcos (mem_slitPlane_iff.mpr (.inr hi.ne'))
    rwa [laplace_eq_laplace (d := -I) (fun z => mem_slitPlane_of_re_mul_neg_I_pos)
      (by rwa [re_circle]) (by simp at hi ⊢; linarith) (v := v)
      (by rw [re_circle, Real.cos_neg]; exact hc1) (by simp at hv ⊢; linarith)] at h
  · rw [← neg_sub, laplace_jump hre (by rwa [re_circle]) hu
      (by rw [re_circle, Real.cos_neg]; exact hc1) hv]

/-- The imaginary part of `-1 / τ` is that of `τ` divided by its squared norm. -/
theorem im_neg_one_div (τ : ℂ) : (-1 / τ).im = τ.im / normSq τ := by
  simp [neg_div]

/-- A direction along which `τ` has real part at least `η ‖τ‖` is less than a right angle from `τ`.
-/
theorem cos_pos_of_le {τ : ℂ} (hτ : τ ≠ 0) {α η : ℝ} (hη : 0 < η)
    (h : η * ‖τ‖ ≤ (τ * Circle.exp (-α)).re) : 0 < Real.cos (α - τ.arg) := by
  rw [re_mul_circle_neg] at h
  have hpos := norm_pos_iff.mpr hτ
  nlinarith

/-- The real part of `τ` turned back by `α` is `re τ cos α + im τ sin α`. -/
theorem re_mul_circle_neg' (τ : ℂ) (α : ℝ) :
    (τ * Circle.exp (-α)).re = τ.re * Real.cos α + τ.im * Real.sin α := by
  rw [mul_re, re_circle, im_circle, Real.cos_neg, Real.sin_neg]; ring

/-- The number `τ` turned to the angle `α` has imaginary part `‖τ‖ sin α`. -/
theorem im_dir (τ : ℂ) (α : ℝ) :
    ((Circle.exp (α - τ.arg) : ℂ) * τ).im = ‖τ‖ * Real.sin α := by
  rw [circle_sub_arg_mul, im_ofReal_mul, im_circle]

/-- The number `τ` turned to the angle `α` has real part `‖τ‖ cos α`. -/
theorem re_dir (τ : ℂ) (α : ℝ) :
    ((Circle.exp (α - τ.arg) : ℂ) * τ).re = ‖τ‖ * Real.cos α := by
  rw [circle_sub_arg_mul, re_ofReal_mul, re_circle]

/-- Points of the upper horodisc have positive imaginary part. -/
theorem im_pos_of_upper {τ : ℂ} {R : ℝ} (hR : 0 < R) (h : R < (-1 / τ).im) : 0 < τ.im := by
  rw [im_neg_one_div] at h
  by_contra hle
  linarith [div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (normSq_nonneg τ)]

/-- Points of the lower horodisc have negative imaginary part. -/
theorem im_neg_of_lower {τ : ℂ} {R : ℝ} (hR : 0 < R) (h : (-1 / τ).im < -R) : τ.im < 0 := by
  rw [im_neg_one_div] at h
  by_contra hle
  linarith [div_nonneg (not_lt.mp hle) (normSq_nonneg τ)]

/-- A point of the lower horodisc near `0` at which the sums in the directions `2π - 2a` and
`π - a` both converge. -/
theorem exists_point {a R r₁ r₂ : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 4) (hR : 0 < R) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    ∃ τ : ℂ, (-1 / τ).im < -R ∧ τ.re < 0 ∧ τ.im < 0 ∧ ‖τ‖ < r₁ ∧ ‖τ‖ < r₂ ∧
      Real.sin (a / 2) * ‖τ‖ ≤ (τ * Circle.exp (-(π + π - 2 * a))).re ∧
      Real.sin (a / 2) * ‖τ‖ ≤ (τ * Circle.exp (-(π - a))).re := by
  have hπ := Real.pi_gt_three
  obtain ⟨c, hc⟩ : ∃ c, c = 3 * a / 2 := ⟨_, rfl⟩
  have hcc : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcs : 0 < Real.sin c := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨y, hy0, hy1, hy2, hyR⟩ :
      ∃ y : ℝ, 0 < y ∧ y < r₁ ∧ y < r₂ ∧ y < Real.cos c / R := by
    obtain ⟨y, h1, h2⟩ := exists_between (lt_min (lt_min hr₁ hr₂) (div_pos hcc hR))
    exact ⟨y, h1, lt_of_lt_of_le h2 ((min_le_left _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le h2 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le h2 (min_le_right _ _)⟩
  refine ⟨⟨-(y * Real.sin c), -(y * Real.cos c)⟩, ?_⟩
  set τ : ℂ := ⟨-(y * Real.sin c), -(y * Real.cos c)⟩
  have hre : τ.re = -(y * Real.sin c) := rfl
  have him : τ.im = -(y * Real.cos c) := rfl
  have hn : normSq τ = y ^ 2 := by
    rw [normSq_apply, hre, him]; linear_combination y ^ 2 * Real.sin_sq_add_cos_sq c
  have hnorm : ‖τ‖ = y := by rw [norm_def, hn, Real.sqrt_sq hy0.le]
  have hya := mul_pos hy0 hcc
  have hyb := mul_pos hy0 hcs
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, le_of_eq ?_, le_of_eq ?_⟩
  · rw [im_neg_one_div, hn, him, neg_div, neg_lt_neg_iff, sq, mul_div_mul_left _ _ hy0.ne',
      lt_div_iff₀ hy0, mul_comm]
    exact (lt_div_iff₀ hR).mp hyR
  · rw [re_mul_circle_neg', hre, him, hnorm, show π + π - 2 * a = -(2 * a) + 2 * π by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_neg, Real.cos_neg,
      show a / 2 = 2 * a - c by rw [hc]; ring, Real.sin_sub]
    ring
  · rw [re_mul_circle_neg', hre, him, hnorm, Real.sin_pi_sub, Real.cos_pi_sub,
      show a / 2 = c - a by rw [hc]; ring, Real.sin_sub]
    ring

/-- Reflecting the variable reflects the Borel sums. -/
theorem sum_rescale_neg {f : PowerSeries ℂ} {τ s : ℂ} {θ θ' : ℝ}
    (hθ : Circle.exp θ' = Circle.exp θ) (h : HasBorelSumAlong f (-τ) θ' s) :
    HasBorelSumAlong (rescale (-1) f) τ θ s := by
  obtain ⟨g, hg, ha, hs⟩ := h
  rw [hθ] at ha hs
  refine ⟨fun z => g (-z), hasFPowerSeriesAt_iff_hasSum.mpr ?_, fun t ht => ?_, ?_⟩
  · filter_upwards [(continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually
      (hasFPowerSeriesAt_iff_hasSum.mp hg)] with z hz
    refine hz.congr_fun fun n => ?_
    rw [coeff_rescale, neg_pow z]
    ring
  · have := ha t ht
    rw [mul_neg] at this
    exact this.comp (f := fun z => -z) analyticAt_id.neg
  · refine hs.congr fun R => ?_
    simp only [mul_neg]

/-- A half turn takes the direction seen from `τ` to that seen from `-τ`. -/
theorem circle_half_turn {τ : ℂ} (hτ : τ ≠ 0) {s : ℝ} (hs : (Circle.exp s : ℂ) = -1) (α : ℝ) :
    Circle.exp (α + s - (-τ).arg) = Circle.exp (α - τ.arg) := by
  refine Circle.ext (mul_right_cancel₀ hτ ?_)
  rw [circle_sub_arg_mul, ← neg_inj, ← mul_neg, circle_sub_arg_mul, norm_neg, Circle.exp_add,
    Circle.coe_mul, hs, mul_neg_one, mul_neg]

/-- The same for the convergence condition. -/
theorem re_half_turn (τ : ℂ) {s : ℝ} (hs : (Circle.exp s : ℂ) = -1) (α : ℝ) :
    (-τ * Circle.exp (-(α + s))).re = (τ * Circle.exp (-α)).re := by
  rw [neg_add, Circle.exp_add, Circle.coe_mul, Circle.exp_neg s, Circle.coe_inv, hs]
  simp

end PowerSeries.LogLaplace

end
