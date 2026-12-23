/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Newton's identities from the switch of a crossing

Let `A m i`, `i < m`, be elements of a commutative ring with
`A m (i + 1) - A m i = z A (i+1) i · A (m-i-1) 0`, and let `S m` be their sum over `i`.  The
series `α` of the `A m (m - 1)` and `β` of the `A m 0` satisfy `α = β (1 + z α)` and
`S = θβ (1 + z α)`, where `θ` multiplies the coefficient of degree `m` by `m`.

## Main results

* `Homfly.Cables.natCast_mul_first`, `Homfly.Cables.natCast_mul_last`: the identities.
-/

noncomputable section

namespace Homfly.Cables

open Finset PowerSeries

variable {C : Type*} [CommRing C]

/-- The series of a sequence without its term of degree zero. -/
def positiveSeries (f : ℕ → C) : PowerSeries C :=
  PowerSeries.mk fun n => if n = 0 then 0 else f n

/-- The operator which multiplies the coefficient of degree `m` by `m`. -/
def degreeTimes (f : PowerSeries C) : PowerSeries C :=
  PowerSeries.X * derivative C f

/-- Its coefficients. -/
theorem coeff_degreeTimes (f : PowerSeries C) (n : ℕ) :
    coeff n (degreeTimes f) = (n : C) * coeff n f := by
  cases n with
  | zero => simp [degreeTimes]
  | succ n =>
    rw [degreeTimes, coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Products of series without terms of degree zero. -/
theorem coeff_mul_positive {f g : PowerSeries C} (hf : coeff 0 f = 0) (hg : coeff 0 g = 0) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ Ico 1 n, coeff k f * coeff (n - k) g := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g) n]
  refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · simp only [mem_Ico] at hk
    simp only [mem_range]
    omega
  · simp only [mem_range, mem_Ico, not_and, not_lt] at hk hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hf, zero_mul]
    · rw [show k = n from le_antisymm (by omega) (hk' hk0), Nat.sub_self, hg, mul_zero]

variable (z : C) (A : ℕ → ℕ → C)
  (h : ∀ m i, i + 1 < m → A m (i + 1) - A m i = z * (A (i + 1) i * A (m - (i + 1)) 0))

include h in
/-- All the elements through the first and last ones. -/
theorem switch_expansion {m i : ℕ} (hi : i < m) :
    A m i = A m 0 + z * ∑ k ∈ Ico 1 (i + 1), A k (k - 1) * A (m - k) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_Ico_succ_top (by omega), mul_add, ← add_assoc, ← ih (by omega), Nat.add_sub_cancel,
      ← h m i hi, add_sub_cancel]

include h in
/-- Their sums. -/
theorem switch_sum {m j : ℕ} (hj : j ≤ m) :
    ∑ i ∈ range j, A m i = (j : C) * A m 0 +
      z * ∑ k ∈ Ico 1 j, ((j - k : ℕ) : C) * (A k (k - 1) * A (m - k) 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : ∑ k ∈ Ico 1 (j + 1), ((j + 1 - k : ℕ) : C) * (A k (k - 1) * A (m - k) 0) =
        ∑ k ∈ Ico 1 (j + 1), A k (k - 1) * A (m - k) 0 +
          ∑ k ∈ Ico 1 j, ((j - k : ℕ) : C) * (A k (k - 1) * A (m - k) 0) := by
      have e0 : ∑ k ∈ Ico 1 j, ((j - k : ℕ) : C) * (A k (k - 1) * A (m - k) 0) =
          ∑ k ∈ Ico 1 (j + 1), ((j - k : ℕ) : C) * (A k (k - 1) * A (m - k) 0) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · rw [sum_Ico_succ_top hj0, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [e0, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [show j + 1 - k = j - k + 1 by simp only [mem_Ico] at hk; omega]
      push_cast
      ring
    rw [sum_range_succ, ih (by omega), switch_expansion z A h (show j < m by omega), e,
      Nat.cast_succ]
    ring

/-- The series of the sums. -/
def sumSeries : PowerSeries C :=
  PowerSeries.mk fun n => ∑ i ∈ range n, A n i

/-- The series of the first elements. -/
def firstSeries : PowerSeries C :=
  positiveSeries fun n => A n 0

/-- The series of the last elements. -/
def lastSeries : PowerSeries C :=
  positiveSeries fun n => A n (n - 1)

/-- The coefficients of positive degree. -/
theorem coeff_positiveSeries (f : ℕ → C) (n : ℕ) :
    coeff n (positiveSeries f) = if n = 0 then 0 else f n := by
  simp [positiveSeries]

include h in
/-- The first relation. -/
theorem lastSeries_eq :
    lastSeries A = firstSeries A * (1 + PowerSeries.C z * lastSeries A) := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_add, mul_one, mul_left_comm, map_add, PowerSeries.coeff_C_mul,
    mul_comm (firstSeries A), coeff_mul_positive (by simp [lastSeries, positiveSeries])
      (by simp [firstSeries, positiveSeries])]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lastSeries, firstSeries, positiveSeries]
  simp only [lastSeries, firstSeries, coeff_positiveSeries, if_neg hn.ne']
  rw [switch_expansion z A h (show n - 1 < n by omega), Nat.sub_add_cancel hn]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Ico] at hk
  rw [if_neg (by omega), if_neg (by omega)]

include h in
/-- The second relation. -/
theorem sumSeries_eq :
    sumSeries A = degreeTimes (firstSeries A) * (1 + PowerSeries.C z * lastSeries A) := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_add, mul_one, mul_left_comm, map_add, PowerSeries.coeff_C_mul, coeff_degreeTimes,
    mul_comm (degreeTimes _), coeff_mul_positive (by simp [lastSeries, positiveSeries])
      (by simp [coeff_degreeTimes])]
  simp only [sumSeries, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [switch_sum z A h le_rfl]
  congr 1
  · simp [firstSeries, coeff_positiveSeries, hn.ne']
  refine congrArg _ (sum_congr rfl fun k hk => ?_)
  simp only [mem_Ico] at hk
  rw [coeff_degreeTimes, lastSeries, firstSeries, coeff_positiveSeries, coeff_positiveSeries,
    if_neg (by omega), if_neg (by omega)]
  ring

include h in
/-- The first element by the sums and the first elements of lower degree. -/
theorem natCast_mul_first {m : ℕ} (hm : 0 < m) :
    (m : C) * A m 0 = ∑ i ∈ range m, A m i -
      z * ∑ k ∈ Ico 1 m, (∑ i ∈ range k, A k i) * A (m - k) 0 := by
  have key : degreeTimes (firstSeries A) =
      sumSeries A - PowerSeries.C z * (sumSeries A * firstSeries A) := by
    conv_rhs => rw [sumSeries_eq z A h, mul_assoc, mul_comm _ (firstSeries A),
      ← lastSeries_eq z A h]
    ring
  have hc := congrArg (coeff m) key
  rw [coeff_degreeTimes, map_sub, PowerSeries.coeff_C_mul,
    coeff_mul_positive (by simp [sumSeries]) (by simp [firstSeries, positiveSeries])] at hc
  simp only [firstSeries, coeff_positiveSeries, sumSeries, PowerSeries.coeff_mk,
    if_neg hm.ne'] at hc
  rw [hc]
  refine congrArg _ (congrArg _ (sum_congr rfl fun k hk => ?_))
  simp only [mem_Ico] at hk
  rw [if_neg (by omega)]

include h in
/-- The last element by the sums and the last elements of lower degree. -/
theorem natCast_mul_last {m : ℕ} (hm : 0 < m) :
    (m : C) * A m (m - 1) = ∑ i ∈ range m, A m i +
      z * ∑ k ∈ Ico 1 m, (∑ i ∈ range k, A k i) * A (m - k) (m - k - 1) := by
  have h1 := lastSeries_eq z A h
  have key : degreeTimes (lastSeries A) =
      sumSeries A * (1 + PowerSeries.C z * lastSeries A) := by
    have hd := congrArg degreeTimes h1
    simp only [degreeTimes, Derivation.leibniz, map_add, Derivation.map_one_eq_zero,
      PowerSeries.derivative_C, zero_add, smul_eq_mul, mul_zero, add_zero] at hd
    have hinv : (1 + PowerSeries.C z * lastSeries A) * (1 - PowerSeries.C z * firstSeries A) =
        1 := by
      linear_combination PowerSeries.C z * h1
    rw [sumSeries_eq z A h]
    simp only [degreeTimes]
    linear_combination (1 + PowerSeries.C z * lastSeries A) * hd -
      PowerSeries.X * derivative C (lastSeries A) * hinv
  have hc := congrArg (coeff m) key
  rw [coeff_degreeTimes, mul_add, mul_one, mul_left_comm, map_add, PowerSeries.coeff_C_mul,
    coeff_mul_positive (by simp [sumSeries]) (by simp [lastSeries, positiveSeries])] at hc
  simp only [lastSeries, coeff_positiveSeries, sumSeries, PowerSeries.coeff_mk,
    if_neg hm.ne'] at hc
  rw [hc]
  refine congrArg _ (congrArg _ (sum_congr rfl fun k hk => ?_))
  simp only [mem_Ico] at hk
  rw [if_neg (by omega)]

end Homfly.Cables
