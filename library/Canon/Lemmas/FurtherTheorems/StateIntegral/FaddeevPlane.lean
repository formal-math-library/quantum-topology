/-
Faddeev's quantum dilogarithm as a quotient of infinite products in the whole plane.
-/
import Canon.Lemmas.Checks.StateIntegral.FaddeevProduct

/-!
# The quantum dilogarithm in the whole plane

For a parameter in the open first quadrant Faddeev's quantum dilogarithm is a quotient of infinite
products on the strip of its defining integral.  The functional equation with which it is continued
splits off finitely many factors of one product and leaves the other, so the formula holds at every
point of the plane which is not a pole.

## Main results

* `FurtherTheorems.StateIntegral.faddeevPhiC_mul_infProd`: the quotient of infinite products.
-/

open Complex Filter Topology Finset
open Checks.FaddeevProduct (partialProd tendsto_partialProd exp_log_mul_tprod partialProd_add_inv)

open scoped Real

namespace FurtherTheorems.StateIntegral

variable {a : ℂ}

/-- An infinite product of the quantum dilogarithm: for `s = 1` the one in the numerator, for
`s = -1` and the inverse parameter the one in the denominator. -/
noncomputable def infProd (s a z : ℂ) : ℂ :=
  ∏' j : ℕ, (1 + exp (2 * π * a * (z + s * (j + 1 / 2) * a * I)))

/-- The infinite products have the period `i / a`. -/
theorem infProd_add_inv (ha : a ≠ 0) {s : ℂ} (h : 0 < (s * a ^ 2).im) (z : ℂ) (n : ℕ) :
    infProd s a (z + n * a⁻¹ * I) = infProd s a z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    refine tendsto_nhds_unique (tendsto_partialProd h _)
      ((tendsto_partialProd h (z + n * a⁻¹ * I)).congr fun m => ?_)
    rw [← partialProd_add_inv ha]
    push_cast
    ring_nf

/-- The first `n` factors of an infinite product split off. -/
theorem infProd_eq {s : ℂ} (h : 0 < (s * a ^ 2).im) (n : ℕ) (z : ℂ) :
    infProd s a z = partialProd s a n z * infProd s a (z + n * s * a * I) := by
  refine tendsto_nhds_unique
    ((tendsto_partialProd h z).comp ((tendsto_add_atTop_iff_nat n).2 tendsto_id))
    (((tendsto_partialProd h (z + n * s * a * I)).const_mul (partialProd s a n z)).congr
      fun m => ?_)
  show _ = partialProd s a (m + n) z
  rw [add_comm m, partialProd, partialProd, partialProd, prod_range_add]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- The first `n` factors in the opposite order. -/
theorem partialProd_sub {s : ℂ} (n : ℕ) (z : ℂ) :
    partialProd s a n (z - n * s * a * I) = partialProd (-s) a n z := by
  rw [partialProd, partialProd, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show ((n - 1 - j : ℕ) : ℂ) = n - 1 - j by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
  ring_nf

/-- **The quantum dilogarithm in the whole plane.**  For a parameter in the open first quadrant it
is a quotient of infinite products at every point which is not a pole. -/
theorem faddeevPhiC_mul_infProd (ha : 0 < a.re) (him : 0 < a.im) {z : ℂ}
    (hz : ∀ j k : ℕ, z ≠ I * ((j + 1 / 2) * a + (k + 1 / 2) * a⁻¹)) :
    faddeevPhiC a z * infProd (-1) a⁻¹ z = infProd 1 a z := by
  have h0 : a ≠ 0 := Complex.ne_zero_of_re_pos ha
  have ha' := AndersenKashaev.inv_re_pos ha
  have hn : 0 < normSq a := normSq_pos.2 h0
  have h1 : 0 < (1 * a ^ 2).im := by
    rw [one_mul, sq, mul_im]; positivity
  have h2 : 0 < (-1 * a⁻¹ ^ 2).im := by
    rw [neg_one_mul, neg_im, sq, mul_im, inv_im]
    have : 0 < a⁻¹.re * (a.im / normSq a) := by positivity
    rw [neg_div]
    linarith
  obtain ⟨hp, hw, -, -⟩ := AndersenKashaev.faddeevPeriod_spec ha
  set β := faddeevPeriod a with hβ
  have hβ' : β = a ∨ β = a⁻¹ := by
    rw [hβ, faddeevPeriod]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  set n : ℕ := ⌊|z.im| / β.re⌋₊ with hnz
  have hle : (n : ℝ) * β.re ≤ |z.im| := (le_div_iff₀ hp).1 (Nat.floor_le (by positivity))
  have hlt : |z.im| < (n + 1) * β.re := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one _)
  have him' : (n * β * I).im = n * β.re := by simp
  simp only [faddeevPhiC, if_neg ha.le.not_gt, if_neg ha.not_ge, ← hβ, ← hnz]
  rcases le_or_gt 0 z.im with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hle hlt
    have hwz : |(z - n * β * I).im| < AndersenKashaev.width a / 2 := by
      rw [sub_im, him', abs_of_nonneg (by linarith)]
      linarith
    have key := exp_log_mul_tprod ha him hwz
    have hP : ∏ j ∈ range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))) ≠ 0 := by
      refine prod_ne_zero_iff.2 fun j hj hj0 => ?_
      have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
      obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp
          (2 * π * β * (z - (j + 1 / 2) * β * I) - π * I) = 1 by
        rw [exp_sub, exp_pi_mul_I, div_neg, div_one]
        linear_combination -hj0)
      have hβ0 : β ≠ 0 := Complex.ne_zero_of_re_pos hp
      have hzk : z = I * ((j + 1 / 2) * β + (k + 1 / 2) * β⁻¹) := by
        have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
        refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hβ0) ?_
        linear_combination hk + π * I * (2 * k + 1) * (mul_inv_cancel₀ hβ0).symm
      have hk0 : 0 ≤ k := by
        have h3 : z.im = (j + 1 / 2) * β.re + (k + 1 / 2) * β⁻¹.re := by
          rw [hzk, I_mul_im, add_re]
          have e1 : ((j : ℂ) + 1 / 2) * β = ((j + 1 / 2 : ℝ) : ℂ) * β := by push_cast; ring
          have e2 : ((k : ℂ) + 1 / 2) * β⁻¹ = ((k + 1 / 2 : ℝ) : ℂ) * β⁻¹ := by push_cast; ring
          rw [e1, e2, re_ofReal_mul, re_ofReal_mul]
        have h4 : 0 < (k + 1 / 2 : ℝ) * β⁻¹.re := by nlinarith
        have h5 : 0 < (k + 1 / 2 : ℝ) := pos_of_mul_pos_left h4 (AndersenKashaev.inv_re_pos hp).le
        have h6 : (-1 : ℝ) < k := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast h6
        omega
      lift k to ℕ using hk0
      rcases hβ' with h | h
      · exact hz j k (by rw [hzk, h, Int.cast_natCast])
      · exact hz k j (by rw [hzk, h, inv_inv, Int.cast_natCast, add_comm])
    rw [if_pos hz0, div_mul_eq_mul_div, div_eq_iff hP]
    have hP' : ∏ j ∈ range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))) =
        partialProd (-1) β n z := prod_congr rfl fun j _ => by ring_nf
    rw [hP']
    rcases hβ' with h | h
    · rw [h] at key ⊢
      have e1 := infProd_add_inv (inv_ne_zero h0) h2 (z - n * a * I) n
      have e2 := infProd_eq h1 n (z - n * a * I)
      have e3 := partialProd_sub (s := 1) (a := a) n z
      rw [inv_inv, sub_add_cancel] at e1
      rw [mul_one, sub_add_cancel] at e2
      rw [mul_one] at e3
      rw [e1]
      refine key.trans (e2.trans ?_)
      rw [e3, mul_comm]
    · rw [h] at key ⊢
      have e1 := infProd_add_inv h0 h1 (z - n * a⁻¹ * I) n
      have e2 := infProd_eq h2 n z
      rw [sub_add_cancel] at e1
      rw [mul_neg_one, neg_mul, neg_mul, ← sub_eq_add_neg] at e2
      rw [e1, e2, mul_left_comm, mul_comm (infProd 1 a _)]
      exact congrArg _ key
  · rw [abs_of_neg hz0] at hle hlt
    have hwz : |(z + n * β * I).im| < AndersenKashaev.width a / 2 := by
      rw [add_im, him', abs_of_nonpos (by linarith)]
      linarith
    have key := exp_log_mul_tprod ha him hwz
    have hP' : ∏ j ∈ range n, (1 + exp (2 * π * β * (z + (j + 1 / 2) * β * I))) =
        partialProd 1 β n z := prod_congr rfl fun j _ => by ring_nf
    rw [if_neg hz0.not_ge, hP']
    rcases hβ' with h | h
    · rw [h] at key ⊢
      have e1 := infProd_add_inv (inv_ne_zero h0) h2 z n
      have e2 := infProd_eq h1 n z
      rw [inv_inv] at e1
      rw [mul_one] at e2
      rw [e2, ← e1, mul_right_comm, mul_comm (partialProd 1 a n z)]
      exact congrArg (· * _) key
    · rw [h] at key ⊢
      have e1 := infProd_add_inv h0 h1 z n
      have e2 := infProd_eq h2 n (z + n * a⁻¹ * I)
      have e3 := partialProd_sub (s := -1) (a := a⁻¹) n z
      rw [mul_neg_one, neg_mul, neg_mul, ← sub_eq_add_neg, add_sub_cancel_right] at e2
      rw [mul_neg_one, neg_mul, neg_mul, sub_neg_eq_add, neg_neg] at e3
      rw [e3] at e2
      rw [← e1, mul_assoc, ← e2]
      exact key

end FurtherTheorems.StateIntegral
