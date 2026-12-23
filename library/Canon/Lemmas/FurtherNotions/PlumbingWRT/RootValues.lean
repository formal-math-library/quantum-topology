/-
The values of the coloured unknot and Hopf link at the root of unity of the quantum invariant.
-/
import Canon.GPPV.SurgerySum
import Canon.Lemmas.Plumbing.WRTSum
import Canon.Lemmas.FurtherNotions.PlumbingWRT.HopfValue
import Canon.Lemmas.WRT.KnotSurgeryTools

/-!
# The coloured values at the root of unity

At the variable `-exp (πi/(2k))` of the Kauffman bracket the coloured unknot and the coloured Hopf
link have, up to signs, quantum integers as values, and a full twist is a power of
`ζ = exp (2πi/k)`.

## Main results

* `FurtherNotions.PlumbingWRT.unknotValue_wittenRoot`: the unknot.
* `FurtherNotions.PlumbingWRT.unknotValue_mul_ringValue_wittenRoot`: the Hopf link.
* `FurtherNotions.PlumbingWRT.twistFactor_wittenRoot_zpow`: the twists.
-/

open Polynomial

noncomputable section

namespace FurtherNotions.PlumbingWRT

/-- A Chebyshev polynomial at `-x - y`, where `x y = 1`, by powers. -/
theorem sub_mul_eval_S {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (m : ℕ) :
    (x - y) * (Chebyshev.S R m).eval (-x - y) = (-1) ^ m * (x ^ (m + 1) - y ^ (m + 1)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Chebyshev.S_one, eval_X]
    ring
  | more m h0 h1 =>
    have h2 := congrArg (eval (-x - y)) (Chebyshev.S_add_two R m)
    rw [eval_sub, eval_mul, eval_X] at h2
    push_cast at h1 ⊢
    rw [h2]
    linear_combination (-x - y) * h1 - h0 + (-1) ^ m * (x ^ (m + 1) - y ^ (m + 1)) * h

variable {k : ℕ}

/-- The Chebyshev polynomials at the root of unity are the quantum integers. -/
theorem eval_S_wittenRoot (hk : 2 ≤ k) (m : ℕ) :
    (Chebyshev.S ℂ m).eval (-((WRT.wittenRoot k ^ 2 : ℂˣ) : ℂ) - ((WRT.wittenRoot k ^ 2)⁻¹ : ℂˣ)) =
      (-1) ^ m * Plumbing.qNumber k (m + 1) := by
  have h0 := WRT.exp_sub_exp_neg_ne_zero hk
  have h1 : Complex.exp (Real.pi * Complex.I / k) * Complex.exp (-(Real.pi * Complex.I / k)) =
      1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [WRT.loopValue_wittenRoot, Plumbing.qNumber]
  refine mul_left_cancel₀ h0 ((sub_mul_eval_S h1 m).trans ?_)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_left_comm, mul_div_cancel₀ _ h0]
  congr 3 <;> push_cast <;> ring

/-- The value of the unknot at the root of unity. -/
theorem unknotValue_wittenRoot (hk : 2 ≤ k) (a : ℕ) :
    unknotValue (WRT.wittenRoot k) a = (-1) ^ a * Plumbing.qNumber k (a + 1) :=
  eval_S_wittenRoot hk a

/-- The value of the Hopf link at the root of unity. -/
theorem unknotValue_mul_ringValue_wittenRoot (hk : 2 ≤ k) (a b : ℕ) :
    unknotValue (WRT.wittenRoot k) a * ringValue (WRT.wittenRoot k) a b =
      (-1) ^ a * (-1) ^ b * Plumbing.qNumber k ((a + 1 : ℕ) * (b + 1 : ℕ)) := by
  have h := eval_S_mul_eval_S (Units.mul_inv (WRT.wittenRoot k ^ 2)) a b
  have e : ((a : ℤ) + 1) * (b + 1) - 1 = ((a * b + a + b : ℕ) : ℤ) := by push_cast; ring
  have e' : ((a * b + a + b : ℕ) : ℤ) + 1 = (a + 1 : ℕ) * (b + 1 : ℕ) := by push_cast; ring
  have e'' : (-1 : ℂ) ^ (a * b) * (-1) ^ (a * b + a + b) = (-1) ^ a * (-1) ^ b := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  rw [e, eval_S_wittenRoot hk (a * b + a + b), e', ← mul_assoc, e''] at h
  rw [← h, unknotValue, ringValue]
  simp only [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_add, mul_one]

/-- The twist factors at the root of unity. -/
theorem twistFactor_wittenRoot_zpow (k a : ℕ) (w : ℤ) :
    ((WRT.twistFactor (WRT.wittenRoot k) a ^ w : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (w * (((a + 1 : ℕ) : ℤ) ^ 2 - 1) : ℤ) / (4 * k)) := by
  rw [Units.val_zpow_eq_zpow_val, WRT.coe_twistFactor_wittenRoot, ← Complex.exp_nat_mul,
    ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The quantum integers `[1], …, [k - 1]` are not zero. -/
theorem qNumber_ne_zero {x : ℕ} (h1 : 1 ≤ x) (h2 : x < k) : Plumbing.qNumber k x ≠ 0 := by
  have h3 : Plumbing.qNumber k x = Plumbing.quantumSine k x / Plumbing.quantumSine k 1 := by
    simp [Plumbing.qNumber, Plumbing.quantumSine]
  rw [h3]
  refine div_ne_zero (fun h => ?_) (Plumbing.quantumSine_one_ne_zero (by omega))
  have := Int.le_of_dvd (by omega) ((Plumbing.quantumSine_eq_zero_iff (by omega) _).1 h)
  omega

end FurtherNotions.PlumbingWRT
