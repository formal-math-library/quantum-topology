/-
Fourier modes of smooth functions on a cylinder, and smooth functions with given modes.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Fourier modes on the cylinder

A smooth function on `ℝ × ℝ/ℤ` has modes that are smooth in the first variable, decay rapidly on
compact intervals and determine it, and every family of modes with such bounds on all derivatives
is summed to a smooth function.

## Main definitions and results

* `FarFloer.Taubes.mode f n`: the `n`-th mode.
* `FarFloer.Taubes.exists_mode_le`: rapid decay.
* `FarFloer.Taubes.IsRapid.isPeriodicField_series`: smooth functions with given modes.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- The character `exp (2π i n t)`. -/
def character (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * n * t : ℝ) * Complex.I)

theorem norm_character (n : ℤ) (t : ℝ) : ‖character n t‖ = 1 := by
  rw [character, Complex.norm_exp_ofReal_mul_I]

theorem continuous_character (n : ℤ) : Continuous (character n) := by
  unfold character
  fun_prop

theorem hasDerivAt_character (n : ℤ) (t : ℝ) :
    HasDerivAt (character n) (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * character n t) t := by
  have h : HasDerivAt (fun t : ℝ => ((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 * Real.pi * n)).ofReal_comp).mul_const Complex.I
  exact h.cexp.congr_deriv (by rw [character]; ring)

theorem character_add_one (n : ℤ) (t : ℝ) : character n (t + 1) = character n t := by
  rw [character, character, show ((2 * Real.pi * n * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem fourier_eq_character (n : ℤ) (t : ℝ) : fourier n (t : AddCircle (1 : ℝ)) = character n t := by
  rw [fourier_coe_apply, character]
  push_cast
  ring_nf

/-- A smooth function on the cylinder. -/
structure IsPeriodicField (f : ℝ → ℝ → ℂ) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2
  /-- It has period one in the second variable. -/
  periodic : ∀ s, Function.Periodic (f s) 1

/-- The derivative in the first variable. -/
def timeDerivative (f : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  deriv (fun s' => f s' t) s

/-- The derivative in the second variable. -/
def circleDerivative (f : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  deriv (f s) t

namespace IsPeriodicField

variable {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f)

include hf

theorem hasDerivAt_fst (s t : ℝ) :
    HasDerivAt (fun s' => f s' t) (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (1, 0)) s :=
  (hf.smooth.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun s' => (s', t)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem hasDerivAt_snd (s t : ℝ) :
    HasDerivAt (f s) (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (0, 1)) t :=
  (hf.smooth.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun t' => (s, t')) t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

theorem timeDerivative : IsPeriodicField (timeDerivative f) := by
  refine ⟨?_, fun s t => ?_⟩
  · have e : (fun q : ℝ × ℝ => Taubes.timeDerivative f q.1 q.2) =
        fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (1, 0) :=
      funext fun q => (hf.hasDerivAt_fst q.1 q.2).deriv
    rw [e]
    exact (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · show deriv (fun s' => f s' (t + 1)) s = deriv (fun s' => f s' t) s
    exact congrArg (deriv · s) (funext fun s' => hf.periodic s' t)

theorem circleDerivative : IsPeriodicField (circleDerivative f) := by
  refine ⟨?_, fun s t => ?_⟩
  · have e : (fun q : ℝ × ℝ => Taubes.circleDerivative f q.1 q.2) =
        fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (0, 1) :=
      funext fun q => (hf.hasDerivAt_snd q.1 q.2).deriv
    rw [e]
    exact (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · show deriv (f s) (t + 1) = deriv (f s) t
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun t' => hf.periodic s t')

theorem continuous : Continuous fun q : ℝ × ℝ => f q.1 q.2 :=
  hf.smooth.continuous

theorem continuous_right (s : ℝ) : Continuous (f s) :=
  hf.continuous.comp (Continuous.prodMk_right s)

/-- A smooth function on the cylinder is bounded over a compact interval. -/
theorem exists_bound (R : ℝ) : ∃ C : ℝ, ∀ s t, |s| ≤ R → ‖f s t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) hf.continuous.continuousOn
  refine ⟨C, fun s t hs => ?_⟩
  have h : f s t = f s (Int.fract t) := by
    rw [Int.fract, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
    exact ((hf.periodic s).sub_int_mul_eq ⌊t⌋).symm
  rw [h]
  exact hC (s, Int.fract t) ⟨abs_le.1 hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end IsPeriodicField

/-- The `n`-th mode `∫ exp (-2π i n t) f s t dt` over a period. -/
def mode (f : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, character (-n) t * f s t

section Modes

variable {f : ℝ → ℝ → ℂ}

theorem norm_mode_le {s M : ℝ} (h : ∀ t, ‖f s t‖ ≤ M) (n : ℤ) : ‖mode f n s‖ ≤ M := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t _ => ?_).trans_eq
    (by simp)
  rw [norm_mul, norm_character, one_mul]
  exact h t

variable (hf : IsPeriodicField f)

include hf

/-- The derivative of a mode is the mode of the derivative. -/
theorem hasDerivAt_mode (n : ℤ) (s : ℝ) :
    HasDerivAt (mode f n) (mode (timeDerivative f) n s) s := by
  obtain ⟨C, hC⟩ := hf.timeDerivative.exists_bound (|s| + 1)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => character (-n) t * f x t)
    (F' := fun x t => character (-n) t * timeDerivative f x t) (bound := fun _ => C)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun x =>
      ((continuous_character _).mul (hf.continuous_right x)).aestronglyMeasurable)
    (((continuous_character _).mul (hf.continuous_right s)).intervalIntegrable _ _)
    ((continuous_character _).mul (hf.timeDerivative.continuous_right s)).aestronglyMeasurable
    (Eventually.of_forall fun t _ x hx => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => ?_)).2
  · rw [norm_mul, norm_character, one_mul]
    refine hC x t ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    linarith [abs_sub_abs_le_abs_sub x s]
  · exact ((hf.hasDerivAt_fst x t).differentiableAt.hasDerivAt).const_mul _

/-- The modes are smooth. -/
theorem contDiff_mode (n : ℤ) : ContDiff ℝ ∞ (mode f n) := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing f with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_mode hf n s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_mode hf n s).differentiableAt, by simp, ?_⟩
    rw [show deriv (mode f n) = mode (timeDerivative f) n from
      funext fun s => (hasDerivAt_mode hf n s).deriv]
    exact ih hf.timeDerivative

/-- The mode of the derivative along the circle is `2π i n` times the mode. -/
theorem mode_circleDerivative (n : ℤ) (s : ℝ) :
    mode (circleDerivative f) n s =
      ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * mode f n s := by
  have hd : ∀ t, HasDerivAt (fun t => character (-n) t * f s t)
      (character (-n) t * circleDerivative f s t -
        ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * (character (-n) t * f s t)) t := fun t =>
    ((hasDerivAt_character (-n) t).fun_mul
      (hf.hasDerivAt_snd s t).differentiableAt.hasDerivAt).congr_deriv (by
        simp only [circleDerivative]; push_cast; ring)
  have hi1 : IntervalIntegrable (fun t => character (-n) t * circleDerivative f s t) volume 0 1 :=
    ((continuous_character _).mul (hf.circleDerivative.continuous_right s)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I *
      (character (-n) t * f s t)) volume 0 1 :=
    (((continuous_character _).mul (hf.continuous_right s)).intervalIntegrable _ _).const_mul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at h
  have hp : character (-n) 1 * f s 1 = character (-n) 0 * f s 0 := by
    rw [← zero_add (1 : ℝ), character_add_one, hf.periodic s 0]
  rw [hp, sub_self, sub_eq_zero] at h
  exact h

/-- Over a compact interval the modes decay faster than every power. -/
theorem exists_mode_le (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (n : ℤ) (s : ℝ), |s| ≤ R → (1 + |(n : ℝ)|) ^ k * ‖mode f n s‖ ≤ C := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := hf.exists_bound R
    exact ⟨C, fun n s hs => by simpa using norm_mode_le (fun t => hC s t hs) n⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih hf
    obtain ⟨D, hD⟩ := ih hf.circleDerivative
    refine ⟨C + D, fun n s hs => ?_⟩
    have h1 : |(n : ℝ)| * ‖mode f n s‖ ≤ ‖mode (circleDerivative f) n s‖ := by
      rw [mode_circleDerivative hf, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])) (norm_nonneg _)
    calc (1 + |(n : ℝ)|) ^ (k + 1) * ‖mode f n s‖
        = (1 + |(n : ℝ)|) ^ k * ‖mode f n s‖ +
            (1 + |(n : ℝ)|) ^ k * (|(n : ℝ)| * ‖mode f n s‖) := by ring
      _ ≤ (1 + |(n : ℝ)|) ^ k * ‖mode f n s‖ +
            (1 + |(n : ℝ)|) ^ k * ‖mode (circleDerivative f) n s‖ := by gcongr
      _ ≤ C + D := add_le_add (hC n s hs) (hD n s hs)

/-- All derivatives of the modes decay faster than every power over compact intervals. -/
theorem exists_iteratedDeriv_mode_le (j k : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
      (1 + |(n : ℝ)|) ^ k * ‖iteratedDeriv j (mode f n) s‖ ≤ C := by
  induction j generalizing f with
  | zero => simpa using exists_mode_le hf k R
  | succ j ih =>
    have e : ∀ n, deriv (mode f n) = mode (timeDerivative f) n := fun n =>
      funext fun s => (hasDerivAt_mode hf n s).deriv
    simpa only [iteratedDeriv_succ', e] using ih hf.timeDerivative

/-- The function `f s` on the circle. -/
theorem exists_continuousMap (s : ℝ) : ∃ g : C(AddCircle (1 : ℝ), ℂ),
    (∀ t : ℝ, g t = f s t) ∧ ∀ n, fourierCoeff g n = mode f n s := by
  have hcont : Continuous (hf.periodic s).lift := continuous_coinduced_dom.2 (hf.continuous_right s)
  refine ⟨⟨(hf.periodic s).lift, hcont⟩, fun t => (hf.periodic s).lift_coe t, fun n => ?_⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show fourier (-n) (t : AddCircle (1 : ℝ)) • (hf.periodic s).lift (t : AddCircle (1 : ℝ)) = _
  rw [fourier_eq_character, Function.Periodic.lift_coe, smul_eq_mul]

/-- Bessel's inequality. -/
theorem sum_sq_mode_le {s M : ℝ} (h : ∀ t, ‖f s t‖ ≤ M) (F : Finset ℤ) :
    ∑ n ∈ F, ‖mode f n s‖ ^ 2 ≤ M ^ 2 := by
  have hL2 : MemLp (f s) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound (hf.continuous_right s).aestronglyMeasurable M (Eventually.of_forall h)
  have hs := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  have e : ∀ n, fourierCoeffOn zero_lt_one (f s) n = mode f n s := fun n => by
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    rw [← fourier_eq_character]
  simp only [e] at hs
  refine (sum_le_hasSum F (fun n _ => sq_nonneg _) hs).trans ?_
  rw [sub_zero, inv_one, one_smul]
  refine (intervalIntegral.integral_mono_on zero_le_one
    (((hf.continuous_right s).norm.pow 2).intervalIntegrable _ _)
    (intervalIntegrable_const (c := M ^ 2)) fun t _ => ?_).trans_eq (by simp)
  exact pow_le_pow_left₀ (norm_nonneg _) (h t) 2

/-- A function on the cylinder is the sum of its modes where these are summable. -/
theorem hasSum_mode {s : ℝ} (t : ℝ) (h : Summable fun n => ‖mode f n s‖) :
    HasSum (fun n => mode f n s * character n t) (f s t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨g, hg, hc⟩ := exists_continuousMap hf s
  have hsum : Summable (fourierCoeff g) := by
    refine (Summable.of_norm ?_)
    simpa [hc] using h
  have := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (1 : ℝ))
  simpa only [hc, hg, fourier_eq_character, smul_eq_mul] using this

end Modes

/-- The numbers `(1 + |n|)⁻²` are summable. -/
theorem summable_inv_one_add_sq : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have h : Summable fun n : ℤ => (n : ℝ)⁻¹ ^ 2 + if n = 0 then 1 else 0 := by
    refine (((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two).congr fun n => by simp).add ?_
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    rw [if_neg hn, add_zero, inv_pow, ← sq_abs (n : ℝ)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (by linarith) 2)

/-- A smooth function on the cylinder is the sum of its modes. -/
theorem hasSum_series_mode {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) (s t : ℝ) :
    HasSum (fun n => mode f n s * character n t) (f s t) := by
  obtain ⟨C, hC⟩ := exists_mode_le hf 2 |s|
  refine hasSum_mode hf t ((summable_inv_one_add_sq.mul_left C).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact hC n s le_rfl

/-- A smooth function on the cylinder whose modes vanish is zero. -/
theorem eq_zero_of_mode {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) (h : ∀ n s, mode f n s = 0) :
    f = 0 := by
  funext s t
  have := hasSum_series_mode hf s t
  simp only [h, zero_mul] at this
  exact (hasSum_zero.unique this).symm

/-- A family of modes whose derivatives all decay rapidly over compact intervals. -/
structure IsRapid (a : ℤ → ℝ → ℂ) : Prop where
  /-- Each is smooth. -/
  smooth : ∀ n, ContDiff ℝ ∞ (a n)
  /-- All derivatives decay faster than every power over compact intervals. -/
  bound : ∀ (j k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
    (1 + |(n : ℝ)|) ^ k * ‖iteratedDeriv j (a n) s‖ ≤ C

/-- The function with the given modes. -/
def series (a : ℤ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∑' n, a n s * character n t

namespace IsRapid

variable {a : ℤ → ℝ → ℂ} (ha : IsRapid a)

include ha

theorem deriv : IsRapid fun n => deriv (a n) where
  smooth n := by
    have h := ha.smooth n
    rw [contDiff_infty_iff_deriv] at h
    exact h.2
  bound j k R := by
    simpa only [← iteratedDeriv_succ'] using ha.bound (j + 1) k R

theorem times : IsRapid fun n s => (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I) * a n s where
  smooth n := contDiff_const.mul (ha.smooth n)
  bound j k R := by
    obtain ⟨C, hC⟩ := ha.bound j (k + 1) R
    refine ⟨2 * Real.pi * C, fun n s hs => ?_⟩
    rw [iteratedDeriv_const_mul_field, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    calc (1 + |(n : ℝ)|) ^ k * (2 * Real.pi * |(n : ℝ)| * ‖iteratedDeriv j (a n) s‖)
        ≤ (1 + |(n : ℝ)|) ^ k * (2 * Real.pi * (1 + |(n : ℝ)|) * ‖iteratedDeriv j (a n) s‖) := by
          gcongr; linarith
      _ = 2 * Real.pi * ((1 + |(n : ℝ)|) ^ (k + 1) * ‖iteratedDeriv j (a n) s‖) := by ring
      _ ≤ 2 * Real.pi * C := mul_le_mul_of_nonneg_left (hC n s hs) Real.two_pi_pos.le

theorem exists_le (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ n s, |s| ≤ R → ‖a n s‖ ≤ u n := by
  obtain ⟨C, hC⟩ := ha.bound 0 2 R
  refine ⟨_, summable_inv_one_add_sq.mul_left C, fun n s hs => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  simpa using hC n s hs

theorem hasSum_series (s t : ℝ) :
    HasSum (fun n => a n s * character n t) (series a s t) := by
  obtain ⟨u, hu, hle⟩ := ha.exists_le |s|
  refine (Summable.of_norm (hu.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_)).hasSum
  rw [norm_mul, norm_character, mul_one]
  exact hle n s le_rfl

theorem hasFDerivAt_series (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => series a q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (series (fun n => _root_.deriv (a n)) q.1 q.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (series (fun n s => ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n s) q.1 q.2)) q := by
  obtain ⟨u, hu, hu'⟩ := ha.deriv.exists_le (|q.1| + 1)
  obtain ⟨v, hv, hv'⟩ := ha.times.exists_le (|q.1| + 1)
  let L : ℂ → ℂ → (ℝ × ℝ →L[ℝ] ℂ) := fun x y =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  let U : Set (ℝ × ℝ) := Ioo (-(|q.1| + 1)) (|q.1| + 1) ×ˢ univ
  have hq : q ∈ U := ⟨⟨by linarith [neg_abs_le q.1], by linarith [le_abs_self q.1]⟩, trivial⟩
  have hU : ∀ x ∈ U, |x.1| ≤ |q.1| + 1 := fun x hx => abs_le.2 ⟨hx.1.1.le, hx.1.2.le⟩
  have hterm : ∀ n (x : ℝ × ℝ), HasFDerivAt (fun x : ℝ × ℝ => a n x.1 * character n x.2)
      (L (_root_.deriv (a n) x.1 * character n x.2)
        (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n x.1 * character n x.2)) x := fun n x => by
    refine (((((ha.smooth n).differentiable (by simp) x.1).hasDerivAt).hasFDerivAt.comp x
      (hasFDerivAt_fst (p := x))).mul ((hasDerivAt_character n x.2).hasFDerivAt.comp x
      (hasFDerivAt_snd (p := x)))).congr_fderiv ?_
    ext <;> simp [L] <;> ring
  have h1 := (ha.deriv.hasSum_series q.1 q.2)
  have h2 := (ha.times.hasSum_series q.1 q.2)
  have h3 : HasSum (fun n => L (_root_.deriv (a n) q.1 * character n q.2)
      (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n q.1 * character n q.2))
      (L (series (fun n => _root_.deriv (a n)) q.1 q.2)
        (series (fun n s => ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n s) q.1 q.2)) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasSum h1).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasSum h2)
  have h := hasFDerivAt_tsum_of_isPreconnected (hu.add hv) (isOpen_Ioo.prod isOpen_univ)
    (((convex_Ioo _ _).prod convex_univ).isPreconnected) (fun n x (_ : x ∈ U) => hterm n x)
    (fun n x hx => ?_) hq (ha.hasSum_series q.1 q.2).summable hq
  · rw [h3.tsum_eq] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg ((norm_nonneg _).trans (hu' n x.1 (hU x hx)))
        ((norm_nonneg _).trans (hv' n x.1 (hU x hx)))) fun w => ?_
    calc ‖L (_root_.deriv (a n) x.1 * character n x.2)
          (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n x.1 * character n x.2) w‖
        ≤ ‖w.1‖ * ‖_root_.deriv (a n) x.1‖ +
            ‖w.2‖ * ‖((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n x.1‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [norm_character]
      _ ≤ ‖w‖ * u n + ‖w‖ * v n := by
          gcongr
          exacts [norm_fst_le w, hu' n x.1 (hU x hx), norm_snd_le w, hv' n x.1 (hU x hx)]
      _ = (u n + v n) * ‖w‖ := by ring

theorem contDiff_series : ContDiff ℝ ∞ fun q : ℝ × ℝ => series a q.1 q.2 := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing a with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun q =>
      (ha.hasFDerivAt_series q).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun q => (ha.hasFDerivAt_series q).differentiableAt, by simp, ?_⟩
    rw [funext fun q => (ha.hasFDerivAt_series q).fderiv]
    exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp (ih ha.deriv)).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp (ih ha.times))

/-- The sum of rapidly decaying modes is smooth on the cylinder. -/
theorem isPeriodicField_series : IsPeriodicField (series a) :=
  ⟨ha.contDiff_series, fun s t => by simp only [series, character_add_one]⟩

theorem timeDerivative_series :
    timeDerivative (series a) = series fun n => _root_.deriv (a n) := by
  funext s t
  have h : HasDerivAt (fun s' : ℝ => (s', t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  refine (((ha.hasFDerivAt_series (s, t)).comp_hasDerivAt (f := fun s' => (s', t)) s h).deriv).trans
    ?_
  simp

theorem circleDerivative_series :
    circleDerivative (series a) =
      series fun n s => ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I * a n s := by
  funext s t
  have h : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  refine (((ha.hasFDerivAt_series (s, t)).comp_hasDerivAt (f := fun t' => (s, t')) t h).deriv).trans
    ?_
  simp

end IsRapid

end FarFloer.Taubes

end
