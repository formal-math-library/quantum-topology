/-
Quantum integers at integer arguments and their shifts by the parameter r.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Shifted quantum integers

For parameters `P` write `[j] = (q ^ j - q ^ (-j)) / (q - q⁻¹)` and
`[y + j] = (r q ^ j - r⁻¹ q ^ (-j)) / (q - q⁻¹)`, the numbers `[y + n]_q` of the formulas for
the `q`-dimensions. Both are defined without division, so that they make sense at `q = ±1`;
there they are `± j` and the affine functions of `j` through the loop value.

* `TubaWenzl.Param.qz`, `TubaWenzl.Param.shifted`: the two numbers.
* `TubaWenzl.Param.qz_add`, `TubaWenzl.Param.shifted_add`: the addition formulas.
* `TubaWenzl.Param.exists_sign_of_shifted_eq_zero`: if `[y + m] = 0`, then `r = ± q ^ (-m)` and
  `[y + j] = ± [j - m]` with the same sign.
-/

namespace TubaWenzl

namespace Param

variable {k : Type*} [Field k] (P : Param k)

/-- The quantum integer `[j]` at an integer `j`. -/
def qz : ℤ → k
  | .ofNat n => qInt P.q n
  | .negSucc n => -qInt P.q (n + 1)

/-- The shifted quantum integer `[y + j]`, with `[y] = d - 1`. -/
def shifted (j : ℤ) : k := (P.q : k) ^ j * (P.d - 1) + (P.r : k)⁻¹ * P.qz j

/-- Multiplied by `η`, the integer `[j]` is `q ^ j - q ^ (-j)`. -/
theorem eta_mul_qz (j : ℤ) : P.eta * P.qz j = (P.q : k) ^ j - (P.q : k) ^ (-j) := by
  rcases j with n | n
  · rw [qz, eta, mul_comm, qInt_mul_sub, Int.ofNat_eq_natCast, zpow_natCast, zpow_neg,
      zpow_natCast, inv_pow]
  · rw [qz, eta, mul_comm, neg_mul, qInt_mul_sub, zpow_negSucc, Int.neg_negSucc, inv_pow]
    rw [zpow_natCast]
    ring

/-- Multiplied by `η`, the number `[y + j]` is `r q ^ j - r⁻¹ q ^ (-j)`. -/
theorem eta_mul_shifted (j : ℤ) :
    P.eta * P.shifted j = (P.r : k) * (P.q : k) ^ j - (P.r : k)⁻¹ * (P.q : k) ^ (-j) := by
  have h1 := P.eta_mul_qz j
  have h2 := P.skein
  simp only [shifted, eta] at h1 ⊢
  linear_combination (P.r : k)⁻¹ * h1 - (P.q : k) ^ j * h2

/-- For `η = 0` the parameter `q` squares to one. -/
theorem sq_q_of_eta_eq_zero (h : P.eta = 0) : (P.q : k) * (P.q : k) = 1 := by
  rw [eta, sub_eq_zero] at h
  conv_lhs => rw [h]
  rw [← h]
  conv_lhs => arg 1; rw [h]
  exact inv_mul_cancel₀ P.q.ne_zero

/-- For `η = 0` the parameter `r` squares to one. -/
theorem sq_r_of_eta_eq_zero (h : P.eta = 0) : (P.r : k) * (P.r : k) = 1 := by
  have h2 := P.skein
  rw [show (P.q : k) - (P.q : k)⁻¹ = P.eta from rfl, h, zero_mul, sub_eq_zero] at h2
  conv_lhs => arg 1; rw [h2]
  exact inv_mul_cancel₀ P.r.ne_zero

/-- At `q = ±1` the quantum integer `[j]` is `j q ^ (j + 1)`. -/
theorem qz_of_eta_eq_zero (h : P.eta = 0) (j : ℤ) :
    P.qz j = (j : k) * (P.q : k) ^ (j + 1) := by
  have hq := P.sq_q_of_eta_eq_zero h
  have hi : (P.q : k)⁻¹ = P.q := (eq_inv_of_mul_eq_one_left hq).symm
  have key : ∀ n : ℕ, qInt P.q n = (n : k) * (P.q : k) ^ (n + 1) := fun n => by
    induction n with
    | zero => simp [qInt]
    | succ n ih =>
      rw [qInt, ih, hi, pow_succ, pow_succ (P.q : k) (n + 1)]
      push_cast
      linear_combination (-(P.q : k) ^ n) * hq
  rcases j with n | n
  · rw [qz, key, Int.ofNat_eq_natCast, Int.cast_natCast, ← zpow_natCast]
    push_cast
    rfl
  · rw [qz, key, Int.cast_negSucc, show Int.negSucc n + 1 = -(n : ℤ) by omega, zpow_neg,
      zpow_natCast, ← inv_pow, hi, pow_succ, pow_succ]
    push_cast
    linear_combination (-((n : k) + 1) * (P.q : k) ^ n) * hq

/-- The addition formula `[i + j] = q ^ i [j] + q ^ (-j) [i]`. -/
theorem qz_add (i j : ℤ) :
    P.qz (i + j) = (P.q : k) ^ i * P.qz j + (P.q : k) ^ (-j) * P.qz i := by
  have hq := P.q.ne_zero
  by_cases h : P.eta = 0
  · have hsq := P.sq_q_of_eta_eq_zero h
    have hneg : (P.q : k) ^ (-j) = (P.q : k) ^ j := by
      rw [zpow_neg, ← inv_zpow, (eq_inv_of_mul_eq_one_left hsq).symm]
    rw [P.qz_of_eta_eq_zero h, P.qz_of_eta_eq_zero h, P.qz_of_eta_eq_zero h, hneg,
      zpow_add₀ hq, zpow_add₀ hq, zpow_add₀ hq, zpow_add₀ hq]
    push_cast
    ring
  · apply mul_left_cancel₀ h
    rw [mul_add, mul_left_comm, P.eta_mul_qz, mul_left_comm P.eta, P.eta_mul_qz, P.eta_mul_qz,
      neg_add, zpow_add₀ hq, zpow_add₀ hq]
    ring

/-- The addition formula `[y + (i + j)] = q ^ j [y + i] + r⁻¹ q ^ (-i) [j]`. -/
theorem shifted_add (i j : ℤ) :
    P.shifted (i + j) = (P.q : k) ^ j * P.shifted i + (P.r : k)⁻¹ * (P.q : k) ^ (-i) * P.qz j := by
  have h := P.qz_add j i
  rw [add_comm j i] at h
  rw [shifted, shifted, h, zpow_add₀ P.q.ne_zero]
  ring

/-- The quantum integer `[0]` is zero. -/
@[simp]
theorem qz_zero : P.qz 0 = 0 := rfl

/-- The quantum integer `[1]` is one. -/
@[simp]
theorem qz_one : P.qz 1 = 1 := by
  change qInt P.q 1 = 1
  simp [qInt]

/-- At natural numbers `[j]` is the quantum integer of `q`. -/
theorem qz_natCast (n : ℕ) : P.qz (n : ℤ) = qInt P.q n := rfl

/-- The quantum integer `[2]` is `q + q⁻¹`. -/
theorem qz_two : P.qz 2 = (P.q : k) + (P.q : k)⁻¹ := by
  change qInt P.q 2 = _
  simp [qInt]

/-- The quantum integers are odd in their argument. -/
theorem qz_neg (j : ℤ) : P.qz (-j) = -P.qz j := by
  have h := P.qz_add j (-j)
  rw [add_neg_cancel, qz_zero, neg_neg, ← mul_add] at h
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ P.q.ne_zero))

/-- The number `[y]` is the loop value less one. -/
@[simp]
theorem shifted_zero : P.shifted 0 = P.d - 1 := by simp [shifted]

/-- If `[m] = 0`, then `[j + m] = q ^ m [j]`. -/
theorem qz_add_of_qz_eq_zero {m : ℤ} (h : P.qz m = 0) (j : ℤ) :
    P.qz (j + m) = (P.q : k) ^ m * P.qz j := by
  rw [add_comm, P.qz_add, h, mul_zero, add_zero]

/-- If `[m] = 0`, then `q ^ (2 m) = 1`. -/
theorem zpow_mul_zpow_of_qz_eq_zero {m : ℤ} (h : P.qz m = 0) :
    (P.q : k) ^ m * (P.q : k) ^ m = 1 := by
  have e := P.eta_mul_qz m
  rw [h, mul_zero, zpow_neg, eq_comm, sub_eq_zero] at e
  conv_lhs => arg 1; rw [e]
  exact inv_mul_cancel₀ (zpow_ne_zero _ P.q.ne_zero)

/-- If `[m] = 0`, then `[y + j]` has period `2 m`. -/
theorem shifted_add_two_mul {m : ℤ} (h : P.qz m = 0) (j : ℤ) :
    P.shifted (j + 2 * m) = P.shifted j := by
  rw [P.shifted_add, two_mul, P.qz_add_of_qz_eq_zero h, h, zpow_add₀ P.q.ne_zero,
    P.zpow_mul_zpow_of_qz_eq_zero h]
  simp

/-- If `[y + m] = 0`, then there is a sign `s` with `r = s q ^ (-m)` and `[y + j] = s [j - m]`
for all `j`. -/
theorem exists_sign_of_shifted_eq_zero {m : ℤ} (h : P.shifted m = 0) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ (P.r : k) = s * (P.q : k) ^ (-m) ∧
      ∀ j, P.shifted j = s * P.qz (j - m) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hzm : (P.q : k) ^ m ≠ 0 := zpow_ne_zero _ hq
  have hz : (P.r : k) * (P.q : k) ^ m * ((P.r : k) * (P.q : k) ^ m) = 1 := by
    by_cases h0 : P.eta = 0
    · have hsq : (P.q : k) ^ m * (P.q : k) ^ m = 1 := by
        rw [← mul_zpow, P.sq_q_of_eta_eq_zero h0, one_zpow]
      linear_combination (P.q : k) ^ m * (P.q : k) ^ m * P.sq_r_of_eta_eq_zero h0 + hsq
    · have e := P.eta_mul_shifted m
      rw [h, mul_zero, zpow_neg] at e
      field_simp at e
      linear_combination -e
  have hs : (P.r : k) * (P.q : k) ^ m = 1 ∨ (P.r : k) * (P.q : k) ^ m = -1 := by
    rcases mul_self_eq_one_iff.1 hz with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  refine ⟨(P.r : k) * (P.q : k) ^ m, hs, ?_, fun j => ?_⟩
  · rw [zpow_neg, mul_assoc, mul_inv_cancel₀ hzm, mul_one]
  · have e := P.shifted_add m (j - m)
    rw [add_sub_cancel] at e
    rw [e, h, mul_zero, zero_add, zpow_neg]
    have hinv : (P.r : k)⁻¹ * ((P.q : k) ^ m)⁻¹ = (P.r : k) * (P.q : k) ^ m := by
      rw [← mul_inv]
      exact inv_eq_of_mul_eq_one_right hz
    rw [hinv]

end Param

end TubaWenzl
