import Canon.Lemmas.GopakumarVafa.LogSinhc
import Canon.Lemmas.GopakumarVafa.PolylogSeries
import Mathlib.NumberTheory.Bernoulli

/-!
# The derivatives of `log (sinh (x / 2) / (x / 2))`

At positive arguments they are polylogarithms and powers; at the origin they are Bernoulli
numbers, read off from `(x L'(x) + 1 - x / 2) (e ^ x - 1) = x` by Leibniz's rule.

## Main results

* `GopakumarVafa.iteratedDeriv_logSinhc`: the derivatives of order at least two at `x > 0`.
* `GopakumarVafa.iteratedDeriv_logSinhc_zero`: those at the origin, `B_n / n`.
-/

noncomputable section

open Real Set Filter Finset
open scoped Topology Nat ContDiff

namespace GopakumarVafa

/-- At positive `x`, `log (sinh (x/2) / (x/2)) = x / 2 + log (1 - e^{-x}) - log x`. -/
theorem logSinhc_eq {x : ℝ} (hx : 0 < x) :
    logSinhc x = x / 2 - expSum (-1) x - log x := by
  have h1 : 0 < 1 - exp (-x) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have h2 : 2 * sinh (x / 2) = exp (x / 2) * (1 - exp (-x)) := by
    rw [sinh_eq, mul_sub, ← exp_add, show x / 2 + -x = -(x / 2) by ring]
    ring
  have h := log_two_mul_sinh_half hx
  rw [h2, log_mul (exp_pos _).ne' h1.ne', log_exp] at h
  rw [expSum_neg_one hx]
  linarith

/-- The iterated derivatives of `log` away from the origin. -/
theorem iteratedDeriv_log_succ (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv (m + 1) log x = (-1) ^ m * m ! / x ^ (m + 1) := by
  induction m generalizing x with
  | zero => simp [iteratedDeriv_one, deriv_log']
  | succ m ih =>
    have h : iteratedDeriv (m + 1) log =ᶠ[𝓝 x] fun y => (-1) ^ m * m ! / y ^ (m + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using ih hy
    have hd : HasDerivAt (fun y : ℝ => (-1) ^ m * m ! / y ^ (m + 1))
        ((-1) ^ (m + 1) * (m + 1) ! / x ^ (m + 1 + 1)) x := by
      refine ((hasDerivAt_const x ((-1 : ℝ) ^ m * m !)).div (hasDerivAt_pow (m + 1) x)
        (pow_ne_zero _ hx)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    rw [iteratedDeriv_succ, h.deriv_eq, hd.deriv]

/-- The derivative of `logSinhc` at positive arguments. -/
theorem hasDerivAt_logSinhc {x : ℝ} (hx : 0 < x) :
    HasDerivAt logSinhc (1 / 2 + expSum 0 x - x⁻¹) x := by
  have h : HasDerivAt (fun y : ℝ => y / 2 - expSum (-1) y - log y)
      (1 / 2 + expSum 0 x - x⁻¹) x := by
    refine ((((hasDerivAt_id x).div_const 2).sub (hasDerivAt_expSum (-1) hx)).sub
      (hasDerivAt_log hx.ne')).congr_deriv ?_
    norm_num
  exact h.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hx) fun y hy => logSinhc_eq hy)

/-- The derivatives of order at least two of `logSinhc` at positive arguments. -/
theorem iteratedDeriv_logSinhc (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m + 2) logSinhc x =
      (-1) ^ (m + 1) * expSum (m + 1) x + (-1) ^ m * (m + 1) ! / x ^ (m + 2) := by
  induction m generalizing x with
  | zero =>
    have h : deriv logSinhc =ᶠ[𝓝 x] fun y => 1 / 2 + expSum 0 y - y⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (hasDerivAt_logSinhc hy).deriv
    have hd : HasDerivAt (fun y : ℝ => 1 / 2 + expSum 0 y - y⁻¹)
        (-expSum (0 + 1) x + (x ^ 2)⁻¹) x := by
      refine (((hasDerivAt_expSum 0 hx).const_add (1 / 2)).sub
        (hasDerivAt_inv hx.ne')).congr_deriv ?_
      ring
    rw [show 0 + 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq, hd.deriv]
    simp
  | succ m ih =>
    have h : iteratedDeriv (m + 2) logSinhc =ᶠ[𝓝 x] fun y =>
        (-1) ^ (m + 1) * expSum (m + 1) y + (-1) ^ m * (m + 1) ! / y ^ (m + 2) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ih hy
    have hd : HasDerivAt (fun y : ℝ =>
        (-1) ^ (m + 1) * expSum (m + 1) y + (-1) ^ m * (m + 1) ! / y ^ (m + 2))
        ((-1) ^ (m + 2) * expSum (m + 1 + 1) x +
          (-1) ^ (m + 1) * (m + 2) ! / x ^ (m + 3)) x := by
      refine (((hasDerivAt_expSum (m + 1) hx).const_mul _).add
        ((hasDerivAt_const x ((-1 : ℝ) ^ m * (m + 1) !)).div (hasDerivAt_pow (m + 2) x)
          (pow_ne_zero _ hx.ne'))).congr_deriv ?_
      rw [Nat.factorial_succ (m + 1), show m + 2 - 1 = m + 1 by omega]
      push_cast
      field_simp
      ring
    rw [show m + 1 + 2 = m + 2 + 1 by rfl, iteratedDeriv_succ, h.deriv_eq, hd.deriv]
    push_cast
    rfl

/-- The odd derivatives at the origin of the even function `logSinhc` vanish. -/
theorem iteratedDeriv_logSinhc_zero_of_odd {n : ℕ} (hn : Odd n) :
    iteratedDeriv n logSinhc 0 = 0 := by
  have h := iteratedDeriv_comp_neg n logSinhc 0
  simp only [logSinhc_neg, neg_zero, hn.neg_one_pow, neg_smul, one_smul] at h
  linarith

/-- The function `x / (e ^ x - 1)`, expressed through the derivative of `logSinhc`. -/
def bernoulliGen (x : ℝ) : ℝ :=
  x * deriv logSinhc x + (1 - x / 2)

theorem contDiff_deriv_logSinhc {n : ℕ} : ContDiff ℝ n (deriv logSinhc) := by
  have h : ContDiff ℝ ((n : ℕ∞) + 1 : ℕ∞) logSinhc := contDiff_logSinhc
  exact ((contDiff_succ_iff_deriv).1 (by exact_mod_cast h)).2.2

theorem contDiff_bernoulliGen {n : ℕ} : ContDiff ℝ n bernoulliGen :=
  (contDiff_id.mul contDiff_deriv_logSinhc).add (contDiff_const.sub (contDiff_id.div_const 2))

/-- The defining relation of the Bernoulli generating function. -/
theorem bernoulliGen_mul_exp_sub_one (x : ℝ) : bernoulliGen x * (exp x - 1) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have key : ∀ y : ℝ, 0 < y → bernoulliGen y * (exp y - 1) = y := fun y hy => by
    have h1 : exp (-y) ≠ 1 := fun h => hy.ne' (by simpa using h)
    have hs : expSum 0 y = exp (-y) / (1 - exp (-y)) := by
      have hg := hasSum_geometric_of_lt_one (exp_pos (-y)).le (exp_lt_one_iff.2 (neg_lt_zero.2 hy))
      rw [expSum, div_eq_mul_inv, ← (hg.mul_left (exp (-y))).tsum_eq]
      refine tsum_congr fun n => ?_
      rw [zpow_zero, one_mul, ← exp_nat_mul, ← exp_add]
      ring_nf
    have h2 : 1 - exp (-y) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [bernoulliGen, (hasDerivAt_logSinhc hy).deriv, hs]
    rw [exp_neg] at h2 ⊢
    have h3 : exp y - 1 ≠ 0 := sub_ne_zero.2 (by simp [hy.ne'])
    field_simp
    ring
  rcases hx.lt_or_gt with h | h
  · have hodd : deriv logSinhc x = -deriv logSinhc (-x) := by
      simpa [iteratedDeriv_one, logSinhc_neg] using iteratedDeriv_comp_neg 1 logSinhc x
    have hk := key (-x) (neg_pos.2 h)
    rw [bernoulliGen, exp_neg] at hk
    rw [bernoulliGen, hodd]
    have := (exp_pos x).ne'
    field_simp at hk ⊢
    linarith
  · exact key x h

/-- The Taylor coefficients of the generating function are the Bernoulli numbers. -/
theorem iteratedDeriv_bernoulliGen_zero (m : ℕ) :
    iteratedDeriv m bernoulliGen 0 = bernoulli m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := iteratedDeriv_fun_mul (n := m + 1) (x := (0 : ℝ))
      contDiff_bernoulliGen.contDiffAt (contDiff_exp.sub contDiff_const (g := fun _ => (1 : ℝ))
        |>.contDiffAt)
    simp only [bernoulliGen_mul_exp_sub_one, iteratedDeriv_fun_id_zero] at h
    rw [sum_range_succ] at h
    simp only [Nat.sub_self, iteratedDeriv_zero, exp_zero, sub_self, mul_zero, add_zero] at h
    have he : ∀ i ∈ Finset.range (m + 1),
        iteratedDeriv (m + 1 - i) (fun y : ℝ => exp y - 1) 0 = 1 := fun i hi => by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - i by
        have := Finset.mem_range.1 hi; omega)
      rw [hj, iteratedDeriv_succ', show deriv (fun y : ℝ => exp y - 1) = exp by
        funext y; simp, iteratedDeriv_eq_iterate, iter_deriv_exp, exp_zero]
    rw [sum_congr rfl fun i hi => by rw [he i hi, mul_one]] at h
    have hb : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℝ) * (bernoulli i : ℝ) =
        if m + 1 = 1 then 1 else 0 := by
      rw [show (if m + 1 = 1 then (1 : ℝ) else 0) = ((if m + 1 = 1 then (1 : ℚ) else 0 : ℚ) : ℝ) by
        split_ifs <;> simp, ← sum_bernoulli (m + 1)]
      push_cast
      rfl
    rw [sum_range_succ] at h hb
    rw [sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]] at h
    have hm : ((m + 1).choose m : ℝ) ≠ 0 := by simp; positivity
    exact mul_left_cancel₀ hm (by linarith)

/-- The derivatives of order at least two at the origin: `B_n / n`. -/
theorem iteratedDeriv_logSinhc_zero {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n logSinhc 0 = bernoulli n / n := by
  rw [← iteratedDeriv_bernoulliGen_zero n]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show bernoulliGen = fun x => x * deriv logSinhc x + (1 - x / 2) from rfl,
    iteratedDeriv_fun_add (f := fun x : ℝ => x * deriv logSinhc x) (g := fun x : ℝ => 1 - x / 2)
      (contDiff_id.mul contDiff_deriv_logSinhc).contDiffAt
      (contDiff_const.sub (contDiff_id.div_const 2)).contDiffAt,
    iteratedDeriv_fun_mul (f := fun x : ℝ => x) contDiff_id.contDiffAt
      contDiff_deriv_logSinhc.contDiffAt,
    Finset.sum_eq_single 1 (fun i _ hi => by simp [iteratedDeriv_fun_id_zero, hi])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h),
    show 2 + k - 1 = k + 1 by omega, ← iteratedDeriv_succ',
    show k + 1 + 1 = 2 + k by omega]
  have hlin : iteratedDeriv (2 + k) (fun x : ℝ => 1 - x / 2) 0 = 0 := by
    rw [show 2 + k = k + 1 + 1 by omega, iteratedDeriv_succ',
      show deriv (fun x : ℝ => 1 - x / 2) = fun _ => -(1 / 2) by funext x; simp,
      iteratedDeriv_const]
    simp
  rw [hlin, add_zero, iteratedDeriv_fun_id_zero]
  simp
  field_simp

end GopakumarVafa
