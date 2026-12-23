/-
Lowest coefficients of power series over a ring that need not be commutative.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Lowest coefficients of power series

Power series over a ring `B`, which need not be commutative, that start with `1`: the first
coefficients after it add in products, and those of a commutator are the commutator in `B`.  This is
the identity `x y x⁻¹ y⁻¹ - 1 = [x - 1, y - 1] x⁻¹ y⁻¹` in the lowest degree.

## Main results

* `FurtherTheory.PowerSeries.coeff_mul_eq_add`: the coefficients add.
* `FurtherTheory.PowerSeries.coeff_eq_commutator`: the coefficient of a commutator.
-/

open PowerSeries

namespace FurtherTheory.PowerSeries

variable {B : Type*} [Ring B] {p q r : B⟦X⟧} {i j : ℕ}

/-- The coefficient of a product in the lowest degree that can occur in it. -/
theorem coeff_mul_of_lt (hp : ∀ a < i, coeff a p = 0) (hq : ∀ b < j, coeff b q = 0) :
    coeff (i + j) (p * q) = coeff i p * coeff j q := by
  rw [coeff_mul, Finset.sum_eq_single (i, j)]
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = i + j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    rcases lt_or_ge a i with ha | ha
    · rw [hp a ha, zero_mul]
    · rw [hq b (lt_of_le_of_ne (by omega) fun hb => hne (Prod.ext (by omega) hb)), mul_zero]
  · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)).elim

/-- The first coefficients after the `1` of two power series add in their product. -/
theorem coeff_mul_eq_add (hi : 0 < i) (hp : ∀ a < i, coeff a (p - 1) = 0)
    (hq : ∀ a < i, coeff a (q - 1) = 0) : coeff i (p * q) = coeff i p + coeff i q := by
  have h := coeff_mul_of_lt (j := 0) hp (q := q - 1) (by simp)
  rw [hq 0 hi, mul_zero, add_zero] at h
  rw [show p * q = (p - 1) * (q - 1) + p + q - 1 by noncomm_ring, map_sub, map_add, map_add, h,
    coeff_one, if_neg hi.ne', zero_add, sub_zero]

/-- If `r q p` and `p q` agree in degree `i + j`, the first coefficient of `r` after the `1` is the
commutator of those of `p` and `q`. -/
theorem coeff_eq_commutator (hi : 0 < i) (hj : 0 < j) (hp : ∀ a < i, coeff a (p - 1) = 0)
    (hq : ∀ a < j, coeff a (q - 1) = 0) (hr : ∀ a < i + j, coeff a (r - 1) = 0)
    (h : coeff (i + j) (r * (q * p)) = coeff (i + j) (p * q)) :
    coeff (i + j) r = coeff i p * coeff j q - coeff j q * coeff i p := by
  have hone : ∀ {k : ℕ} {s : B⟦X⟧}, 0 < k → coeff k (s - 1) = coeff k s := fun hk => by
    rw [map_sub, coeff_one, if_neg hk.ne', sub_zero]
  have h0 : coeff 0 (q * p) = 1 := by
    have h1 := hp 0 hi
    have h2 := hq 0 hj
    rw [map_sub, coeff_zero_one, sub_eq_zero] at h1 h2
    rw [← add_zero 0, coeff_mul_of_lt (by simp) (by simp), h1, h2, one_mul]
  have h1 := coeff_mul_of_lt (j := 0) hr (q := q * p) (by simp)
  have h2 := coeff_mul_of_lt hp hq
  have h3 := coeff_mul_of_lt hq hp
  rw [h0, mul_one, add_zero, hone (by omega)] at h1
  rw [hone hi, hone hj] at h2 h3
  rw [← h1, ← h2, ← h3, add_comm j i, ← sub_eq_zero, ← map_sub, ← map_sub, ← sub_eq_zero.2 h,
    ← map_sub]
  congr 1
  noncomm_ring

end FurtherTheory.PowerSeries
