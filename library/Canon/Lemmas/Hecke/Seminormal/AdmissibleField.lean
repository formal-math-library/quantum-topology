import Canon.Lemmas.Hecke.Seminormal.QNum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.GeomSum

/-!
# Admissible parameters in a field

A unit `t` of a commutative ring is admissible (`HeckeAlgebraB.ContentRep.Admissible`) when all
the quantum integers `[k]_t = 1 + t + ⋯ + t ^ (k - 1)`, `k ≥ 1`, are units. In a field this holds

* for `t = 1` when the characteristic is zero (`admissible_one`);
* for every `t` none of whose positive powers is `1` (`admissible_of_pow_ne_one`); in particular
  for the square of a unit of infinite order (`admissible_sq_of_not_isOfFinOrder`).

Conversely a unit whose square is admissible has infinite order or square `1`
(`not_isOfFinOrder_or_sq_eq_one_of_admissible_sq`).

These are the two cases of the parameter `t = q ^ 2` of the Hecke algebras acting on the tensor
powers of the vector comodule of `O_q(SL_n)`: `q ^ 2 = 1`, and `q` not a root of unity.
-/

namespace HeckeAlgebraB

namespace ContentRep

variable {k : Type*} [Field k]

/-- In a field, a unit is admissible when no quantum integer `[j + 1]` vanishes. -/
theorem admissible_iff_forall_ne_zero (t : kˣ) :
    Admissible t ↔ ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (t : k) ^ i ≠ 0 := by
  refine forall_congr' fun j => ?_
  have h : qnum t ((j : ℤ) + 1) = ∑ i ∈ Finset.range (j + 1), (t : k) ^ i := by
    have := qnum_natCast t (j + 1)
    simpa using this
  rw [h, isUnit_iff_ne_zero]

/-- In a field of characteristic zero the parameter `1` is admissible: the quantum integers
are the positive integers. -/
theorem admissible_one [CharZero k] : Admissible (1 : kˣ) := by
  rw [admissible_iff_forall_ne_zero]
  intro j
  simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.succ_ne_zero j

/-- In a field, a unit none of whose positive powers is `1` is admissible. -/
theorem admissible_of_pow_ne_one (t : kˣ) (h : ∀ j : ℕ, 0 < j → (t : k) ^ j ≠ 1) :
    Admissible t := by
  rw [admissible_iff_forall_ne_zero]
  intro j h0
  have h1 : (t : k) ≠ 1 := by simpa using h 1 Nat.one_pos
  have hg := geom_sum_eq h1 (j + 1)
  rw [h0] at hg
  have h2 : (t : k) ^ (j + 1) - 1 = 0 := by
    have h3 : (t : k) - 1 ≠ 0 := sub_ne_zero.2 h1
    have := hg.symm
    rcases div_eq_zero_iff.1 this with h4 | h4
    · exact h4
    · exact absurd h4 h3
  exact h (j + 1) (Nat.succ_pos j) (sub_eq_zero.1 h2)

/-- The square of a unit of infinite order is admissible. -/
theorem admissible_sq_of_not_isOfFinOrder (q : kˣ) (hq : ¬ IsOfFinOrder q) :
    Admissible (q ^ 2) := by
  refine admissible_of_pow_ne_one _ fun j hj h => hq ?_
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨2 * j, by omega, ?_⟩
  apply Units.ext
  rw [pow_mul]
  simpa using h

/-- In characteristic zero the square of a unit `q` with `q ^ 2 = 1` is admissible. -/
theorem admissible_sq_of_sq_eq_one [CharZero k] (q : kˣ) (hq : q ^ 2 = 1) :
    Admissible (q ^ 2) := by
  rw [hq]
  exact admissible_one

/-- In a field, a unit whose square is admissible has infinite order, or its square is `1`. -/
theorem not_isOfFinOrder_or_sq_eq_one_of_admissible_sq (q : kˣ) (h : Admissible (q ^ 2)) :
    ¬ IsOfFinOrder q ∨ q ^ 2 = 1 := by
  by_contra hcon
  rw [not_or, not_not] at hcon
  obtain ⟨hfin, hne⟩ := hcon
  obtain ⟨j, hj, hqj⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [admissible_iff_forall_ne_zero] at h
  have h1 : ((q ^ 2 : kˣ) : k) ≠ 1 := fun h1 => hne (Units.ext h1)
  have h2 : ((q ^ 2 : kˣ) : k) ^ j = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hqj, one_pow, Units.val_one]
  have hg := geom_sum_eq h1 j
  rw [h2, sub_self, zero_div] at hg
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact h j' hg

end ContentRep

end HeckeAlgebraB
