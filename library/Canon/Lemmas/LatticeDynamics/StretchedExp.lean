/-
Stretched exponential decay and decay weights on lattices.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stretched exponential decay

The function `u r = r / (log (e + r)) ^ 2` is the exponent in the decay of the spectral flow.  It
is monotone, subadditive, at most linear, and grows faster than every multiple of `log r`; hence
`exp (-c * u r)` absorbs every power of `r`, is integrable, and has tails bounded by itself.

For a space `V` with a distance `d` with values in `ℕ` whose balls grow at most like
`(1 + n) ^ ν`, the weights `exp (-c * u n) / (1 + n) ^ p`, `ν + 2 ≤ p`, are summable over `V`
and their convolution is bounded by a multiple of themselves.

## Main results

* `logDampedExponent_mono`, `logDampedExponent_add_le`, `logDampedExponent_mul_ge`
* `exists_one_add_pow_mul_exp_neg_le`
* `exists_integral_Ioi_exp_neg_le`
* `card_le_of_forall_natAbs_sub_le`
-/

open MeasureTheory Set Real
open scoped Topology

namespace LatticeDynamics

/-- The exponent `r / (log (e + r)) ^ 2` of stretched exponential decay. -/
noncomputable def logDampedExponent (r : ℝ) : ℝ := r / log (exp 1 + r) ^ 2

variable {r s c : ℝ}

/-- For `r ≥ 0` the logarithm of `e + r` is at least one. -/
theorem one_le_log_exp_one_add (hr : 0 ≤ r) : 1 ≤ log (exp 1 + r) :=
  (le_log_iff_exp_le (by positivity)).2 (by linarith)

/-- The damped exponent is nonnegative on nonnegative arguments. -/
theorem logDampedExponent_nonneg (hr : 0 ≤ r) : 0 ≤ logDampedExponent r :=
  div_nonneg hr (sq_nonneg _)

/-- The damped exponent of `r ≥ 0` is at most `r`. -/
theorem logDampedExponent_le_self (hr : 0 ≤ r) : logDampedExponent r ≤ r :=
  div_le_self hr (one_le_pow₀ (one_le_log_exp_one_add hr))

/-- The quotient rule gives the derivative of the damped exponent at every `r ≥ 0`. -/
theorem hasDerivAt_logDampedExponent (hr : 0 ≤ r) :
    HasDerivAt logDampedExponent
      ((log (exp 1 + r) - 2 * r / (exp 1 + r)) / log (exp 1 + r) ^ 3) r := by
  have hpos : 0 < exp 1 + r := by positivity
  have hL : log (exp 1 + r) ≠ 0 := (zero_lt_one.trans_le (one_le_log_exp_one_add hr)).ne'
  have h := (hasDerivAt_id r).div ((((hasDerivAt_id r).const_add (exp 1)).log hpos.ne').pow 2)
    (pow_ne_zero 2 hL)
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Pi.pow_apply, Nat.add_one_sub_one, pow_one]
  field_simp

/-- The damped exponent increases on nonnegative arguments. -/
theorem logDampedExponent_mono : MonotoneOn logDampedExponent (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun r hr => (hasDerivAt_logDampedExponent hr).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun r hr =>
      (hasDerivAt_logDampedExponent (mem_Ioi.1 hr).le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro r hr
    rw [mem_Ioi] at hr
    rw [(hasDerivAt_logDampedExponent hr.le).deriv]
    refine div_nonneg ?_ (pow_nonneg (zero_le_one.trans (one_le_log_exp_one_add hr.le)) 3)
    have he : 0 < exp 1 := exp_pos 1
    have hs : 0 < exp 1 + r := by linarith
    have h := one_sub_inv_le_log_of_pos (div_pos hs (by linarith : 0 < 2 * exp 1))
    rw [inv_div, log_div hs.ne' (by positivity), log_mul two_ne_zero he.ne', log_exp] at h
    have h2 : 0 ≤ log 2 := log_nonneg one_le_two
    have h3 : 2 * r / (exp 1 + r) = 2 - 2 * exp 1 / (exp 1 + r) := by field_simp; ring
    linarith

/-- For `0 ≤ r ≤ s` the damped exponent of `r` is at most that of `s`. -/
theorem logDampedExponent_le_logDampedExponent (hr : 0 ≤ r) (hrs : r ≤ s) :
    logDampedExponent r ≤ logDampedExponent s :=
  logDampedExponent_mono hr (hr.trans hrs) hrs

/-- The damped exponent is subadditive on nonnegative arguments. -/
theorem logDampedExponent_add_le (hr : 0 ≤ r) (hs : 0 ≤ s) :
    logDampedExponent (r + s) ≤ logDampedExponent r + logDampedExponent s := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / log (exp 1 + b) ^ 2 ≤ logDampedExponent a := by
    intro a b ha hab
    refine div_le_div_of_nonneg_left ha (by nlinarith [one_le_log_exp_one_add ha]) ?_
    exact pow_le_pow_left₀ (zero_le_one.trans (one_le_log_exp_one_add ha))
      (log_le_log (by positivity) (by linarith)) 2
  rw [logDampedExponent, add_div]
  exact add_le_add (key hr (by linarith)) (key hs (by linarith))

/-- Rescaling the argument costs at most a linear factor. -/
theorem logDampedExponent_mul_ge {l : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    min 1 l * logDampedExponent r ≤ logDampedExponent (l * r) := by
  rcases le_total 1 l with h | h
  · rw [min_eq_left h, one_mul]
    exact logDampedExponent_le_logDampedExponent hr (le_mul_of_one_le_left hr h)
  · rw [min_eq_right h, logDampedExponent, logDampedExponent, mul_div_assoc']
    refine div_le_div_of_nonneg_left (by positivity)
      (by nlinarith [one_le_log_exp_one_add (mul_nonneg hl hr)]) ?_
    refine pow_le_pow_left₀ (zero_le_one.trans (one_le_log_exp_one_add (mul_nonneg hl hr)))
      (log_le_log (by positivity) ?_) 2
    nlinarith

/-- The exponent with `log (2 + r)` dominates the one with `log (e + r)`. -/
theorem logDampedExponent_le_div_log_two_add (hr : 0 ≤ r) :
    logDampedExponent r ≤ r / log (2 + r) ^ 2 := by
  have h2 : 0 < log (2 + r) := log_pos (by linarith)
  refine div_le_div_of_nonneg_left hr (by positivity) (pow_le_pow_left₀ h2.le ?_ 2)
  exact log_le_log (by linarith) (by linarith [add_one_le_exp (1 : ℝ)])

/-- The exponent grows at least like a square root. -/
theorem exists_mul_rpow_le_logDampedExponent :
    ∃ δ, 0 < δ ∧ ∀ r, exp 1 ≤ r → δ * sqrt r ≤ logDampedExponent r := by
  refine ⟨1 / 32, by norm_num, fun r hr => ?_⟩
  have he : 0 < exp 1 := exp_pos 1
  have hr0 : 0 < r := he.trans_le hr
  have hx : 0 ≤ exp 1 + r := by linarith
  have hlog : log (exp 1 + r) ≤ (exp 1 + r) ^ (1 / 4 : ℝ) / (1 / 4) :=
    log_le_rpow_div hx (by norm_num)
  have hL := one_le_log_exp_one_add hr0.le
  have hsq : log (exp 1 + r) ^ 2 ≤ 16 * sqrt (exp 1 + r) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hL) hlog 2).trans_eq ?_
    rw [div_pow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
    norm_num
    ring
  have hsqrt : sqrt (exp 1 + r) ≤ 2 * sqrt r := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hr0.le]
    linarith
  rw [logDampedExponent, le_div_iff₀ (by positivity)]
  calc 1 / 32 * sqrt r * log (exp 1 + r) ^ 2 ≤ 1 / 32 * sqrt r * (32 * sqrt r) := by
        gcongr; linarith
    _ = r := by rw [mul_mul_mul_comm, mul_self_sqrt hr0.le]; ring

/-- The stretched exponential absorbs every power. -/
theorem exists_one_add_pow_mul_exp_neg_le (k : ℕ) (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ r, 0 ≤ r → (1 + r) ^ k * exp (-(c * logDampedExponent r)) ≤ C := by
  obtain ⟨δ, hδ, hδr⟩ := exists_mul_rpow_le_logDampedExponent
  have hfac : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨(1 + exp 1) ^ k + 2 ^ k * ((Nat.factorial (2 * k) : ℝ) / (c * δ) ^ (2 * k)),
    by positivity, fun r hr => ?_⟩
  rcases le_total r (exp 1) with h | h
  · have h1 : exp (-(c * logDampedExponent r)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (logDampedExponent_nonneg hr)))
    calc _ ≤ (1 + r) ^ k := mul_le_of_le_one_right (by positivity) h1
      _ ≤ (1 + exp 1) ^ k := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 : (c * δ) ^ (2 * k) * r ^ k ≤
        Nat.factorial (2 * k) * exp (c * logDampedExponent r) := by
      have hexp := pow_div_factorial_le_exp (c * δ * sqrt r) (by positivity) (2 * k)
      rw [div_le_iff₀ hfac, mul_pow, pow_mul (sqrt r), sq_sqrt hr] at hexp
      refine hexp.trans ?_
      rw [mul_comm]
      gcongr ?_ * exp ?_
      nlinarith [hδr r h]
    have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans h
    calc (1 + r) ^ k * exp (-(c * logDampedExponent r))
        ≤ (2 * r) ^ k * exp (-(c * logDampedExponent r)) := by gcongr; linarith
      _ ≤ 2 ^ k * ((Nat.factorial (2 * k) : ℝ) / (c * δ) ^ (2 * k)) := by
          rw [mul_pow, mul_assoc]
          gcongr
          rw [le_div_iff₀ (by positivity), exp_neg, mul_right_comm,
            mul_inv_le_iff₀ (exp_pos _)]
          linarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The damped exponent is measurable. -/
theorem measurable_logDampedExponent : Measurable logDampedExponent := by
  unfold logDampedExponent
  fun_prop

/-- The stretched exponential is integrable on the half-line against every power. -/
theorem integrableOn_pow_mul_exp_neg (k : ℕ) (hc : 0 < c) :
    IntegrableOn (fun r => r ^ k * exp (-(c * logDampedExponent r))) (Ioi 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_one_add_pow_mul_exp_neg_le (k + 2) hc
  refine ((integrable_inv_one_add_sq.const_mul C).integrableOn (s := Ioi 0)).mono'
    ((measurable_id.pow_const k).mul
      (measurable_logDampedExponent.const_mul c).neg.exp).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
  rw [mem_Ioi] at hr
  rw [norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc r ^ k * exp (-(c * logDampedExponent r)) * (1 + r ^ 2)
      = r ^ k * (1 + r ^ 2) * exp (-(c * logDampedExponent r)) := by ring
    _ ≤ (1 + r) ^ (k + 2) * exp (-(c * logDampedExponent r)) := by
        gcongr
        rw [pow_add]
        gcongr
        · linarith
        · nlinarith
    _ ≤ C := hbound r hr.le

/-- The tail of the stretched exponential is bounded by itself at half the rate. -/
theorem exists_integral_Ioi_exp_neg_le (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ T, 0 ≤ T → ∫ r in Ioi T, exp (-(c * logDampedExponent r)) ≤
      C * exp (-(c / 2 * logDampedExponent T)) := by
  have hint : ∀ {a : ℝ}, 0 < a →
      IntegrableOn (fun r => exp (-(a * logDampedExponent r))) (Ioi 0) := fun {a} ha => by
    simpa using integrableOn_pow_mul_exp_neg 0 ha
  have hI : 0 ≤ ∫ r in Ioi (0 : ℝ), exp (-(c / 2 * logDampedExponent r)) :=
    integral_nonneg fun _ => (exp_pos _).le
  refine ⟨(∫ r in Ioi (0 : ℝ), exp (-(c / 2 * logDampedExponent r))) + 1, by linarith,
    fun T hT => ?_⟩
  calc ∫ r in Ioi T, exp (-(c * logDampedExponent r))
      ≤ ∫ r in Ioi T, exp (-(c / 2 * logDampedExponent T)) *
          exp (-(c / 2 * logDampedExponent r)) := by
        refine setIntegral_mono_on ((hint hc).mono_set (Ioi_subset_Ioi hT))
          (((hint (half_pos hc)).mono_set (Ioi_subset_Ioi hT)).const_mul _) measurableSet_Ioi
          fun r hr => ?_
        rw [← exp_add, exp_le_exp]
        nlinarith [logDampedExponent_le_logDampedExponent hT (mem_Ioi.1 hr).le]
    _ = exp (-(c / 2 * logDampedExponent T)) *
          ∫ r in Ioi T, exp (-(c / 2 * logDampedExponent r)) := integral_const_mul _ _
    _ ≤ exp (-(c / 2 * logDampedExponent T)) *
          ((∫ r in Ioi (0 : ℝ), exp (-(c / 2 * logDampedExponent r))) + 1) := by
        gcongr
        exact (setIntegral_mono_set (hint (half_pos hc))
          (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
          (Filter.Eventually.of_forall fun _ h => hT.trans_lt h)).trans
          (le_add_of_nonneg_right zero_le_one)
    _ = _ := mul_comm _ _

section Lattice

variable {V : Type*} {d : V → V → ℕ} {K : ℝ} {ν p : ℕ}

/-- Inverse powers of the distance above the growth of balls are summable. -/
theorem exists_sum_inv_one_add_pow_le (hK : 0 ≤ K)
    (hball : ∀ (x : V) (n : ℕ) (s : Finset V), (∀ z ∈ s, d x z ≤ n) →
      (s.card : ℝ) ≤ K * (1 + n : ℝ) ^ ν) (hp : ν + 2 ≤ p) :
    ∃ C, 0 < C ∧ ∀ (x : V) (s : Finset V), ∑ z ∈ s, ((1 + d x z : ℝ) ^ p)⁻¹ ≤ C := by
  classical
  have hsum : Summable fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹ := by
    simpa [add_comm] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two)
  have ht : 0 ≤ ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹ := tsum_nonneg fun _ => by positivity
  refine ⟨K * ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹ + 1, by positivity, fun x s => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem (d x) hz)]
  calc ∑ n ∈ s.image (d x), ∑ z ∈ s.filter (d x · = n), ((1 + d x z : ℝ) ^ p)⁻¹
      ≤ ∑ n ∈ s.image (d x), K * ((1 + n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2],
          Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (hball x n _ fun z hz => (Finset.mem_filter.1 hz).2.le)
          (by positivity)).trans ?_
        rw [mul_assoc, ← div_eq_mul_inv, ← one_div]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by simp) hp
    _ ≤ K * ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ => by positivity) hK
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

/-- Any stretched exponential of the distance is uniformly summable. -/
theorem exists_sum_exp_neg_le (hK : 0 ≤ K)
    (hball : ∀ (x : V) (n : ℕ) (s : Finset V), (∀ z ∈ s, d x z ≤ n) →
      (s.card : ℝ) ≤ K * (1 + n : ℝ) ^ ν) (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ (x : V) (s : Finset V),
      ∑ z ∈ s, exp (-(c * logDampedExponent (d x z))) ≤ C := by
  obtain ⟨A, hA, hpow⟩ := exists_one_add_pow_mul_exp_neg_le (ν + 2) hc
  obtain ⟨C, hC, h⟩ := exists_sum_inv_one_add_pow_le hK hball (le_refl (ν + 2))
  refine ⟨A * C, by positivity, fun x s => ?_⟩
  calc ∑ z ∈ s, exp (-(c * logDampedExponent (d x z)))
      ≤ ∑ z ∈ s, A * ((1 + d x z : ℝ) ^ (ν + 2))⁻¹ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact hpow _ (Nat.cast_nonneg _)
    _ = A * ∑ z ∈ s, ((1 + d x z : ℝ) ^ (ν + 2))⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ A * C := mul_le_mul_of_nonneg_left (h x s) hA.le

/-- The weights `exp (-c * u n) / (1 + n) ^ p` convolve to a multiple of themselves. -/
theorem exists_sum_weight_mul_weight_le (hK : 0 ≤ K)
    (hball : ∀ (x : V) (n : ℕ) (s : Finset V), (∀ z ∈ s, d x z ≤ n) →
      (s.card : ℝ) ≤ K * (1 + n : ℝ) ^ ν) (hp : ν + 2 ≤ p) (hc : 0 ≤ c)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x y ≤ d x z + d z y) :
    ∃ C, 0 < C ∧ ∀ (x y : V) (s : Finset V),
      ∑ z ∈ s, exp (-(c * logDampedExponent (d x z))) / (1 + d x z : ℝ) ^ p *
          (exp (-(c * logDampedExponent (d z y))) / (1 + d z y : ℝ) ^ p) ≤
        C * (exp (-(c * logDampedExponent (d x y))) / (1 + d x y : ℝ) ^ p) := by
  obtain ⟨C, hC, h⟩ := exists_sum_inv_one_add_pow_le hK hball hp
  refine ⟨2 ^ p * (C + C), by positivity, fun x y s => ?_⟩
  set F : ℝ := exp (-(c * logDampedExponent (d x y))) / (1 + d x y : ℝ) ^ p with hF
  calc _ ≤ ∑ z ∈ s, 2 ^ p * F * (((1 + d x z : ℝ) ^ p)⁻¹ + ((1 + d y z : ℝ) ^ p)⁻¹) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hsymm y z, hF, div_mul_div_comm, ← exp_add]
        set a : ℝ := (d x z : ℝ) with ha
        set b : ℝ := (d z y : ℝ) with hb
        set D : ℝ := (d x y : ℝ) with hD
        have hab : D ≤ a + b := by rw [ha, hb, hD]; exact_mod_cast htri x y z
        have ha0 : 0 ≤ a := Nat.cast_nonneg _
        have hb0 : 0 ≤ b := Nat.cast_nonneg _
        have hD0 : 0 ≤ D := Nat.cast_nonneg _
        have hexp : exp (-(c * logDampedExponent a) + -(c * logDampedExponent b)) ≤
            exp (-(c * logDampedExponent D)) := by
          rw [exp_le_exp]
          nlinarith [(logDampedExponent_le_logDampedExponent hD0 hab).trans
            (logDampedExponent_add_le ha0 hb0)]
        have hkey : (1 + D) ^ p ≤ 2 ^ p * ((1 + a) ^ p + (1 + b) ^ p) := by
          refine (pow_le_pow_left₀ (by linarith)
            (by linarith : 1 + D ≤ (1 + a) + (1 + b)) p).trans ?_
          refine (add_pow_le (by linarith) (by linarith) p).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega))
            (by positivity)
        rw [inv_add_inv (by positivity) (by positivity), ← mul_div_assoc,
          mul_div_assoc' _ _ ((1 + D) ^ p), div_mul_eq_mul_div,
          div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hexp hkey (by positivity) (exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left this
          (by positivity : (0 : ℝ) ≤ (1 + a) ^ p * (1 + b) ^ p)]
    _ = 2 ^ p * F * ((∑ z ∈ s, ((1 + d x z : ℝ) ^ p)⁻¹) + ∑ z ∈ s, ((1 + d y z : ℝ) ^ p)⁻¹) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 ^ p * F * (C + C) :=
        mul_le_mul_of_nonneg_left (add_le_add (h x s) (h y s)) (by positivity)
    _ = _ := by ring

end Lattice

/-- Cubes in `ℤ ^ ι` of radius `n` have at most `(2 * n + 1) ^ card ι` points; the balls of the
`ℓ¹` and of the `ℓ∞` distance lie in cubes of the same radius. -/
theorem card_le_of_forall_natAbs_sub_le {ι : Type*} [Fintype ι] (x : ι → ℤ) (n : ℕ)
    (s : Finset (ι → ℤ)) (hs : ∀ z ∈ s, ∀ i, (z i - x i).natAbs ≤ n) :
    (s.card : ℝ) ≤ 2 ^ Fintype.card ι * (1 + n : ℝ) ^ Fintype.card ι := by
  classical
  have hsub : s ⊆ Fintype.piFinset fun i => Finset.Icc (x i - n) (x i + n) := fun z hz =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by have := hs z hz i; omega)
  have hcard : ∀ i, (Finset.Icc (x i - n) (x i + n)).card = 2 * n + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  have h := Finset.card_le_card hsub
  simp only [Fintype.card_piFinset, hcard, Finset.prod_const, Finset.card_univ] at h
  calc (s.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ Fintype.card ι := by exact_mod_cast h
    _ ≤ (2 * (1 + n : ℝ)) ^ Fintype.card ι := by gcongr; push_cast; linarith
    _ = _ := mul_pow ..

end LatticeDynamics
