/-
Quantum integers at integer arguments, over a commutative ring, for a unit parameter.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum integers with integer index

For a unit `t` of a commutative ring `R` and an integer `d`, the quantum integer
`HeckeAlgebraB.ContentRep.qnum t d` is `1 + t + ⋯ + t ^ (d - 1)` for `d ≥ 0` and
`-(t ^ d) (1 + t + ⋯ + t ^ (-d - 1))` for `d < 0`; in both cases `(t - 1) [d] = t ^ d - 1`.
The basic rule is `[d + e] = [d] + t ^ d [e]`.

The parameter `t` is *admissible* when `[k]` is a unit for every `k ≥ 1`; then `[d]` is a unit
for every `d ≠ 0`. Over a field this says that `t = 1` and the characteristic is zero, or that
`t` is not a root of unity.

The file also defines the two coefficients of the seminormal form of the Hecke algebra with
relation `(T - t) (T + 1) = 0`: `diagC t d = t ^ d / [d]` and `offC t d = 1 - 1 / [d]` for
`|d| ≥ 2` (and `0` otherwise), with the identities between them that give the quadratic and the
braid relation.
-/

namespace HeckeAlgebraB

namespace ContentRep

variable {R : Type*} [CommRing R]

/-- The integer power of a unit, as an element of the ring. -/
def zp (t : Rˣ) (d : ℤ) : R := ((t ^ d : Rˣ) : R)

theorem zp_zero (t : Rˣ) : zp t 0 = 1 := by simp [zp]

theorem zp_one (t : Rˣ) : zp t 1 = t := by simp [zp]

theorem zp_add (t : Rˣ) (d e : ℤ) : zp t (d + e) = zp t d * zp t e := by
  simp [zp, zpow_add]

theorem zp_neg_mul (t : Rˣ) (d : ℤ) : zp t (-d) * zp t d = 1 := by
  rw [← zp_add]; simp [zp_zero]

theorem zp_mul_neg (t : Rˣ) (d : ℤ) : zp t d * zp t (-d) = 1 := by
  rw [← zp_add]; simp [zp_zero]

theorem zp_natCast (t : Rˣ) (k : ℕ) : zp t k = (t : R) ^ k := by simp [zp]

theorem isUnit_zp (t : Rˣ) (d : ℤ) : IsUnit (zp t d) := (t ^ d).isUnit

/-- The quantum integer `[d]` at the unit `t`, for an integer `d`. -/
def qnum (t : Rˣ) (d : ℤ) : R :=
  if 0 ≤ d then ∑ i ∈ Finset.range d.toNat, (t : R) ^ i
  else -(zp t d * ∑ i ∈ Finset.range (-d).toNat, (t : R) ^ i)

theorem qnum_natCast (t : Rˣ) (k : ℕ) : qnum t k = ∑ i ∈ Finset.range k, (t : R) ^ i := by
  simp [qnum]

theorem qnum_neg_natCast (t : Rˣ) (k : ℕ) :
    qnum t (-(k : ℤ)) = -(zp t (-(k : ℤ)) * ∑ i ∈ Finset.range k, (t : R) ^ i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [qnum]
  · have h : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    rw [qnum, if_neg h]
    simp

@[simp]
theorem qnum_zero (t : Rˣ) : qnum t 0 = 0 := by simp [qnum]

@[simp]
theorem qnum_one (t : Rˣ) : qnum t 1 = 1 := by
  have := qnum_natCast t 1
  simpa using this

/-- `[d + 1] = [d] + t ^ d`. -/
theorem qnum_add_one (t : Rˣ) (d : ℤ) : qnum t (d + 1) = qnum t d + zp t d := by
  rcases le_or_gt 0 d with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have h1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, qnum_natCast, qnum_natCast, Finset.sum_range_succ, zp_natCast]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = -((j + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
    have h1 : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
    rw [h1, qnum_neg_natCast, qnum_neg_natCast]
    have h2 : zp t (-(j : ℤ)) = zp t (-((j + 1 : ℕ) : ℤ)) * t := by
      rw [← zp_one t, ← zp_add]; congr 1; push_cast; ring
    rw [h2, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero]
    rw [← Finset.sum_mul]
    ring

/-- `[d + e] = [d] + t ^ d [e]`. -/
theorem qnum_add (t : Rˣ) (d e : ℤ) : qnum t (d + e) = qnum t d + zp t d * qnum t e := by
  induction e using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, qnum_add_one, ih, qnum_add_one, zp_add]
    ring
  | pred k ih =>
    have h1 := qnum_add_one t (d + (-(k : ℤ) - 1))
    have h2 := qnum_add_one t (-(k : ℤ) - 1)
    have e1 : d + (-(k : ℤ) - 1) + 1 = d + -(k : ℤ) := by ring
    have e2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [e1, ih] at h1
    rw [e2] at h2
    rw [zp_add] at h1
    linear_combination -h1 + zp t d * h2

/-- `(t - 1) [d] = t ^ d - 1`. -/
theorem sub_one_mul_qnum (t : Rˣ) (d : ℤ) : ((t : R) - 1) * qnum t d = zp t d - 1 := by
  induction d using Int.induction_on with
  | zero => simp [zp_zero]
  | succ k ih =>
    rw [qnum_add_one, zp_add, zp_one]
    linear_combination ih
  | pred k ih =>
    have h2 := qnum_add_one t (-(k : ℤ) - 1)
    have e2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [e2] at h2
    have h3 : zp t (-(k : ℤ)) = zp t (-(k : ℤ) - 1) * t := by
      rw [← zp_one t, ← zp_add]; congr 1; ring
    linear_combination ih - ((t : R) - 1) * h2 + h3

/-- `[-d] = -(t ^ (-d)) [d]`. -/
theorem qnum_neg (t : Rˣ) (d : ℤ) : qnum t (-d) = -(zp t (-d) * qnum t d) := by
  have h := qnum_add t (-d) d
  rw [neg_add_cancel, qnum_zero] at h
  linear_combination -h

/-- `[x] - [y] = t ^ y [x - y]`. -/
theorem qnum_sub_qnum (t : Rˣ) (x y : ℤ) : qnum t x - qnum t y = zp t y * qnum t (x - y) := by
  have h := qnum_add t y (x - y)
  rw [add_sub_cancel] at h
  linear_combination h

/-- The unit `t` is admissible when the quantum integers `[1], [2], …` at `t` are units. -/
def Admissible (t : Rˣ) : Prop := ∀ k : ℕ, IsUnit (qnum t ((k : ℤ) + 1))

/-- At an admissible parameter, `[d]` is a unit for every `d ≠ 0`. -/
theorem Admissible.isUnit_qnum {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    IsUnit (qnum t d) := by
  rcases lt_or_gt_of_ne hd with h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -d = (k : ℤ) + 1 := ⟨(-d - 1).toNat, by omega⟩
    have h1 : qnum t d = -(zp t d * qnum t (-d)) := by
      have := qnum_neg t (-d)
      rwa [neg_neg] at this
    rw [h1, hk]
    exact ((isUnit_zp t d).mul (ht k)).neg
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = (k : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    rw [hk]
    exact ht k

/-- At an admissible parameter, different integers have quantum integers that differ by a
unit. -/
theorem Admissible.isUnit_qnum_sub {t : Rˣ} (ht : Admissible t) {x y : ℤ} (h : x ≠ y) :
    IsUnit (qnum t x - qnum t y) := by
  rw [qnum_sub_qnum]
  exact (isUnit_zp t y).mul (ht.isUnit_qnum (sub_ne_zero.2 h))

/-- The inverse of `[d]`, and `0` if `[d]` is not a unit. -/
noncomputable def qinv (t : Rˣ) (d : ℤ) : R := Ring.inverse (qnum t d)

theorem Admissible.qinv_mul {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    qinv t d * qnum t d = 1 :=
  Ring.inverse_mul_cancel _ (ht.isUnit_qnum hd)

theorem Admissible.qinv_neg {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    qinv t (-d) = -(zp t d * qinv t d) := by
  have h1 := ht.qinv_mul hd
  have h2 := ht.qinv_mul (neg_ne_zero.2 hd)
  have h3 := qnum_neg t d
  have h4 := zp_mul_neg t d
  -- qinv (-d) * qnum (-d) = 1 and qnum (-d) = - zp (-d) * qnum d
  rw [h3] at h2
  linear_combination (-(qinv t (-d))) * h1 + (-(qinv t (-d) * qinv t d * qnum t d)) * h4
    + (-(zp t d * qinv t d)) * h2

/-- The diagonal coefficient `t ^ d / [d]` of the seminormal form, for the difference `d` of the
contents of two consecutive entries. -/
noncomputable def diagC (t : Rˣ) (d : ℤ) : R := zp t d * qinv t d

/-- The off-diagonal coefficient `1 - 1 / [d]` of the seminormal form, put to `0` when
`|d| < 2`. -/
noncomputable def offC (t : Rˣ) (d : ℤ) : R := if 2 ≤ |d| then 1 - qinv t d else 0

theorem offC_of_not_le (t : Rˣ) {d : ℤ} (h : ¬ 2 ≤ |d|) : offC t d = 0 := by simp [offC, h]

theorem offC_of_le (t : Rˣ) {d : ℤ} (h : 2 ≤ |d|) : offC t d = 1 - qinv t d := by simp [offC, h]

theorem diagC_one (t : Rˣ) : diagC t 1 = t := by
  simp [diagC, qinv, zp_one]

theorem diagC_neg_one {t : Rˣ} (ht : Admissible t) : diagC t (-1) = -1 := by
  have h := ht.qinv_neg (d := 1) one_ne_zero
  have h4 := zp_neg_mul t 1
  rw [diagC, h]
  simp only [qinv, qnum_one, Ring.inverse_one, mul_one]
  linear_combination -h4

/-- `t ^ d / [d] + t ^ (-d) / [-d] = t - 1`. -/
theorem Admissible.diagC_add_neg {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    diagC t d + diagC t (-d) = (t : R) - 1 := by
  have h1 := ht.qinv_mul hd
  have h2 := ht.qinv_neg hd
  have h3 := sub_one_mul_qnum t d
  have h4 := zp_neg_mul t d
  rw [diagC, diagC, h2]
  linear_combination (-(qinv t d)) * h4 + (-(qinv t d)) * h3 + ((t : R) - 1) * h1

/-- The product of the two off-diagonal coefficients of a `2 × 2` block of the seminormal
form. -/
theorem Admissible.offC_mul_neg {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    offC t d * offC t (-d) = ((t : R) - diagC t d) * (diagC t d + 1) := by
  by_cases h : 2 ≤ |d|
  · have h' : 2 ≤ |(-d)| := by rwa [abs_neg]
    have h1 := ht.qinv_mul hd
    have h2 := ht.qinv_neg hd
    have h3 := sub_one_mul_qnum t d
    rw [offC_of_le t h, offC_of_le t h', h2, diagC]
    linear_combination (1 + zp t d * qinv t d) * (((t : R) - 1) * h1 - qinv t d * h3)
  · rw [offC_of_not_le t h, zero_mul]
    have hd' : d = 1 ∨ d = -1 := by
      rcases abs_cases d with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    rcases hd' with rfl | rfl
    · rw [diagC_one]; ring
    · rw [diagC_neg_one ht]; ring

/-- The identity between the diagonal coefficients for the differences `x`, `y` and `x + y`
that gives the braid relation. -/
theorem Admissible.diagC_braid {t : Rˣ} (ht : Admissible t) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) :
    diagC t x * diagC t y + diagC t (x + y) * ((t : R) - 1 - diagC t x - diagC t y) = 0 := by
  have hX := ht.qinv_mul hx
  have hY := ht.qinv_mul hy
  have hZ := ht.qinv_mul hxy
  have h3x := sub_one_mul_qnum t x
  have h3y := sub_one_mul_qnum t y
  have hadd := qnum_add t x y
  rw [diagC, diagC, diagC, zp_add]
  linear_combination (-(zp t x * zp t y * qinv t x * qinv t y)) * hZ
    + (zp t x * zp t y * qinv t y * qinv t (x + y)) * hX
    + (zp t x * zp t x * zp t y * qinv t x * qinv t (x + y)
        - zp t x * zp t y * qinv t (x + y) * ((t : R) - 1)) * hY
    + (zp t x * zp t y * qinv t x * qinv t y * qinv t (x + y)) * hadd
    + (zp t x * zp t y * qinv t y * qinv t (x + y)) * h3y

/-- The first identity behind the diagonal action of the Jucys–Murphy elements. -/
theorem Admissible.diagC_mul_qnum_add {t : Rˣ} (ht : Admissible t) {x y : ℤ} (hd : y - x ≠ 0) :
    diagC t (y - x) * qnum t x + diagC t (-(y - x)) * qnum t y + 1 = 0 := by
  have hu := ht.qinv_mul hd
  have hadd := qnum_add t (y - x) x
  rw [sub_add_cancel] at hadd
  have h4 := zp_neg_mul t (y - x)
  rw [diagC, diagC, ht.qinv_neg hd]
  linear_combination (-1 : R) * hu + (-(qinv t (y - x))) * hadd
    + (-(qinv t (y - x) * qnum t y)) * h4

/-- The second identity behind the diagonal action of the Jucys–Murphy elements. -/
theorem Admissible.diagC_sq_mul_qnum_add {t : Rˣ} (ht : Admissible t) {x y : ℤ}
    (hd : y - x ≠ 0) :
    diagC t (y - x) ^ 2 * qnum t x
        + ((t : R) - diagC t (y - x)) * (diagC t (y - x) + 1) * qnum t y + diagC t (y - x) =
      (t : R) * qnum t y := by
  have hu := ht.qinv_mul hd
  have hadd := qnum_add t (y - x) x
  rw [sub_add_cancel] at hadd
  have h3d := sub_one_mul_qnum t (y - x)
  have h3x := sub_one_mul_qnum t x
  have h3y := sub_one_mul_qnum t y
  have hzp := zp_add t (y - x) x
  rw [sub_add_cancel] at hzp
  rw [diagC]
  linear_combination (-((zp t (y - x) * qinv t (y - x)) ^ 2 * qnum t (y - x))) * h3x
    + ((zp t (y - x) * qinv t (y - x)) ^ 2 * qnum t x) * h3d
    + (-((zp t (y - x) * qinv t (y - x)) ^ 2)) * hadd
    + (-(zp t (y - x) ^ 2 * qinv t (y - x) * zp t x)) * hu
    + (zp t (y - x) * qinv t (y - x)) * h3y
    + (zp t (y - x) * qinv t (y - x)) * hzp

end ContentRep

end HeckeAlgebraB
