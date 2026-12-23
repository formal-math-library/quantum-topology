/-
Values at `1` and `-1` of integral Laurent polynomials.
-/
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Values of integral Laurent polynomials at `1` and `-1`

The Fox–Milnor condition on an Alexander polynomial `Δ` concerns factorisations
`Δ = ± T ^ k * f * f(T⁻¹)` with `f(1) = ± 1`.  This file holds the elementary facts about the
values at `T = 1` and `T = -1` that the files on Alexander polynomials use:

* the values at `1` and at `-1` of an integral Laurent polynomial have the same parity, so the
  value at `-1` is odd as soon as the value at `1` is `± 1`;
* a unit `± T ^ n` has absolute value `1` at `-1`;
* the substitution `T ↦ T⁻¹` is an involution.
-/

open LaurentPolynomial

namespace LaurentPolynomial

section Int

/-- The values at `1` and at `-1` of an integral Laurent polynomial have the same parity. -/
theorem even_eval₂_one_sub_eval₂_neg_one (p : ℤ[T;T⁻¹]) :
    Even (eval₂ (RingHom.id ℤ) 1 p - eval₂ (RingHom.id ℤ) (-1) p) := by
  have h := (even_eval₂_neg_one_sub_eval₂_one p).neg
  rwa [neg_sub] at h

/-- If the value at `1` of an integral Laurent polynomial is `1` or `-1`, then its value at `-1`
is odd. -/
theorem odd_eval₂_neg_one_of_eval₂_one {f : ℤ[T;T⁻¹]}
    (h : eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) :
    Odd (eval₂ (RingHom.id ℤ) (-1) f) := by
  have hodd : Odd (eval₂ (RingHom.id ℤ) 1 f) := by
    rcases h with h | h <;> rw [h]
    · exact odd_one
    · exact odd_neg_one
  have heven := even_eval₂_one_sub_eval₂_neg_one f
  have : eval₂ (RingHom.id ℤ) (-1) f =
      eval₂ (RingHom.id ℤ) 1 f - (eval₂ (RingHom.id ℤ) 1 f - eval₂ (RingHom.id ℤ) (-1) f) := by
    ring
  rw [this]
  exact hodd.sub_even heven

/-- The value at `-1` of a unit of `ℤ[T;T⁻¹]` has absolute value `1`. -/
theorem abs_eval₂_neg_one_of_isUnit {u : ℤ[T;T⁻¹]} (hu : IsUnit u) :
    |eval₂ (RingHom.id ℤ) (-1) u| = 1 :=
  Int.isUnit_iff_abs_eq.mp (hu.map (eval₂ (RingHom.id ℤ) (-1)))

/-- The substitution `T ↦ T⁻¹` applied twice is the identity. -/
theorem invert_invert {R : Type*} [CommSemiring R] (p : R[T;T⁻¹]) : invert (invert p) = p := by
  have h := (invert (R := R)).symm_apply_apply p
  rwa [invert_symm] at h

end Int

end LaurentPolynomial
