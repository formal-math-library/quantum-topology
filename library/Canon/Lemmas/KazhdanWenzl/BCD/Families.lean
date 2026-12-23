/-
The parameters of the orthogonal and the symplectic families.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Tower
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The parameters of the orthogonal and the symplectic families

The orthogonal group of `N × N` matrices gives the parameters `r = q ^ (N - 1)`,
`d = 1 + [N - 1]`, the symplectic group of `2N × 2N` matrices gives `r = -q ^ (2N + 1)`,
`d = 1 - [2N + 1]`, for the symmetric quantum integers `[n]`. Both make sense at `q = ±1`, where
`d` is the trace of the flip case, and their negatives give the remaining signs of `r`.

* `TubaWenzl.qInt q n`: the symmetric quantum integer `q ^ (n - 1) + q ^ (n - 3) + ⋯ + q ^ (1 - n)`.
* `TubaWenzl.Param.orth`, `TubaWenzl.Param.symp`: the families.
* `TubaWenzl.Param.neg`: the parameters `-q`, `-r`, `d`.
* `TubaWenzl.one_add_qInt_ne_zero`, `TubaWenzl.one_sub_qInt_ne_zero`: the loop values do not
  vanish if `q` is `1`, `-1` or not a root of unity.
-/

namespace TubaWenzl

universe u

variable {k : Type u} [Field k]

/-- The symmetric quantum integer `(q ^ n - q ^ (-n)) / (q - q⁻¹)`, read as a Laurent polynomial,
so that it makes sense at `q = ±1`. -/
def qInt (q : kˣ) : ℕ → k
  | 0 => 0
  | n + 1 => (q : k) ^ n + (q : k)⁻¹ * qInt q n

/-- The defining equation of the quantum integers. -/
theorem qInt_mul_sub {q : kˣ} (n : ℕ) :
    qInt q n * ((q : k) - (q : k)⁻¹) = (q : k) ^ n - (q : k)⁻¹ ^ n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih => rw [qInt, add_mul, mul_assoc, ih]; ring

namespace Param

/-- The parameters of the orthogonal group of `N × N` matrices at `q`. -/
def orth (N : ℕ) (q : kˣ) (h : 1 + qInt q (N - 1) ≠ 0) : Param k where
  q := q
  r := q ^ (N - 1)
  d := 1 + qInt q (N - 1)
  d_ne := h
  skein := by
    rw [Units.val_pow_eq_pow_val, add_sub_cancel_left, mul_comm, qInt_mul_sub, inv_pow]

/-- The parameters of the symplectic group of `2N × 2N` matrices at `q`. -/
def symp (N : ℕ) (q : kˣ) (h : 1 - qInt q (2 * N + 1) ≠ 0) : Param k where
  q := q
  r := -q ^ (2 * N + 1)
  d := 1 - qInt q (2 * N + 1)
  d_ne := h
  skein := by
    have e := qInt_mul_sub (q := q) (2 * N + 1)
    rw [Units.val_neg, Units.val_pow_eq_pow_val, inv_neg, ← inv_pow]
    linear_combination e

/-- The parameters with `q` and `r` negated and the same loop value. -/
def neg (P : Param k) : Param k where
  q := -P.q
  r := -P.r
  d := P.d
  d_ne := P.d_ne
  skein := by
    rw [Units.val_neg, Units.val_neg, inv_neg, inv_neg]
    linear_combination (-1 : k) * P.skein

/-- The negated parameters have `-q` for `q`. -/
@[simp] theorem neg_q (P : Param k) : P.neg.q = -P.q := rfl

/-- The negated parameters have `-r` for `r`. -/
@[simp] theorem neg_r (P : Param k) : P.neg.r = -P.r := rfl

/-- The negated parameters keep the loop value. -/
@[simp] theorem neg_d (P : Param k) : P.neg.d = P.d := rfl

/-- Negating the parameters negates `η`. -/
@[simp] theorem eta_neg (P : Param k) : P.neg.eta = -P.eta := by
  simp only [eta, neg_q, Units.val_neg, inv_neg]
  ring

end Param

/-- Parameters are determined by `q`, `r` and `d`. -/
theorem Param.eq_of_values {P Q : Param k} (hq : P.q = Q.q) (hr : P.r = Q.r) (hd : P.d = Q.d) :
    P = Q := by
  cases P
  cases Q
  congr

/-- The quantum integers at `-q`. -/
theorem qInt_neg (q : kˣ) (n : ℕ) : qInt (-q) n = -(-1) ^ n * qInt q n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    rw [qInt, qInt, ih, Units.val_neg, neg_pow, pow_succ, inv_neg]
    ring

/-- At `q = 1` the quantum integer is the integer. -/
theorem qInt_one_unit (n : ℕ) : qInt (1 : kˣ) n = n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih => rw [qInt, ih]; push_cast; simp only [one_pow, inv_one, one_mul]; ring

/-- At `q = -1` the quantum integer is the integer up to the sign `-(-1) ^ n`. -/
theorem qInt_neg_one (n : ℕ) : qInt (-1 : kˣ) n = -(-1) ^ n * n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih => rw [qInt, ih]; push_cast; simp only [inv_neg, inv_one, pow_succ]; ring

variable [CharZero k]

/-- The orthogonal loop value does not vanish for `q = ±1` or `q` not a root of unity. -/
theorem one_add_qInt_ne_zero {N : ℕ} (hN : 3 ≤ N) {q : kˣ}
    (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) : 1 + qInt q (N - 1) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases hq with rfl | rfl | hq
  · rw [qInt_one_unit, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_ne_zero]
    omega
  · rw [qInt_neg_one]
    intro h
    rcases neg_one_pow_eq_or k m with e | e <;> rw [e] at h
    · have : (m : k) = (1 : ℕ) := by push_cast; linear_combination -h
      have := Nat.cast_injective this
      omega
    · have : ((m + 1 : ℕ) : k) = 0 := by push_cast; linear_combination h
      rw [Nat.cast_eq_zero] at this
      omega
  · intro h
    have hq0 := q.ne_zero
    have e := qInt_mul_sub (q := q) m
    have hprod : ((q : k) ^ (m + 1) - 1) * ((q : k) + (q : k) ^ m) = 0 := by
      rw [inv_pow] at e
      have e' : qInt q m * ((q : k) - (q : k)⁻¹) * ((q : k) * (q : k) ^ m) =
          ((q : k) ^ m - ((q : k) ^ m)⁻¹) * ((q : k) * (q : k) ^ m) := by rw [e]
      field_simp at e'
      rw [pow_succ]
      linear_combination ((q : k) ^ m * ((q : k) ^ 2 - 1)) * h - e'
    refine hq (isOfFinOrder_iff_pow_eq_one.2 ?_)
    rcases mul_eq_zero.1 hprod with h1 | h1
    · exact ⟨m + 1, by omega, sub_eq_zero.1 h1⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine ⟨2 * j, by omega, ?_⟩
      have h2 : (q : k) * ((q : k) ^ j + 1) = 0 := by rw [← h1, pow_succ]; ring
      have h3 := (mul_eq_zero.1 h2).resolve_left hq0
      rw [mul_comm 2 j, pow_mul]
      linear_combination ((q : k) ^ j - 1) * h3

/-- The symplectic loop value does not vanish for `q = ±1` or `q` not a root of unity. -/
theorem one_sub_qInt_ne_zero {N : ℕ} (hN : 1 ≤ N) {q : kˣ}
    (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) : 1 - qInt q (2 * N + 1) ≠ 0 := by
  rcases hq with rfl | rfl | hq
  · rw [qInt_one_unit, sub_ne_zero, ← Nat.cast_one, ne_eq,
      Nat.cast_inj]
    omega
  · rw [qInt_neg_one, (odd_two_mul_add_one N).neg_one_pow, neg_neg, one_mul, sub_ne_zero,
      ← Nat.cast_one, ne_eq, Nat.cast_inj]
    omega
  · intro h
    have hq0 := q.ne_zero
    have e := qInt_mul_sub (q := q) (2 * N + 1)
    have hprod : ((q : k) ^ (2 * N) - 1) * ((q : k) * (q : k) ^ (2 * N + 1) + 1) = 0 := by
      rw [inv_pow] at e
      have e' : qInt q (2 * N + 1) * ((q : k) - (q : k)⁻¹) *
          ((q : k) * (q : k) ^ (2 * N + 1)) =
          ((q : k) ^ (2 * N + 1) - ((q : k) ^ (2 * N + 1))⁻¹) *
            ((q : k) * (q : k) ^ (2 * N + 1)) := by rw [e]
      field_simp at e'
      apply mul_left_cancel₀ hq0
      rw [mul_zero, pow_succ] at *
      linear_combination -((q : k) ^ (2 * N) * (q : k) * ((q : k) ^ 2 - 1)) * h - e'
    refine hq (isOfFinOrder_iff_pow_eq_one.2 ?_)
    rcases mul_eq_zero.1 hprod with h1 | h1
    · exact ⟨2 * N, by omega, sub_eq_zero.1 h1⟩
    · refine ⟨2 * (2 * N + 2), by omega, ?_⟩
      have h2 : (q : k) ^ (2 * N + 2) = -1 := by
        rw [pow_succ' (q : k) (2 * N + 1)]
        linear_combination h1
      rw [mul_comm 2 (2 * N + 2), pow_mul, h2, neg_one_sq]

end TubaWenzl
