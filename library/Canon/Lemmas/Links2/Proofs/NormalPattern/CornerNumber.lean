import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector
import Canon.Published2.NormalSurface.CornerNumber
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor

/-!
# Corner numbers of a triangle

The proofs on normal patterns compute the number of arcs at a corner of a triangle in the natural
numbers. This is the integral part of the official corner number, which is rational, and the two are
equal for the numbers of points of a normal curve.

## Main results

* `Published2.Links.NormalPattern.cornerArcs_eq_floor`,
  `Published2.Links.NormalPattern.cornerArcs_eq_cornerNumber_iff`
-/

open Finset

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] (w : Finset V → ℕ) {p q r : V}

/-- The official corner number in terms of the three sides. -/
theorem cornerNumber_eq (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    NormalSurface.cornerNumber (fun e => (w e : ℚ)) {p, q, r} p =
      ((w {p, q} + w {p, r} : ℕ) - (w {q, r} : ℕ)) / 2 := by
  have h : ({p, q, r} : Finset V).erase p = {q, r} := erase_insert (by simp [hpq, hpr])
  rw [NormalSurface.cornerNumber, h, sum_pair hqr, Nat.cast_add]

/-- **Corner numbers agree.** For all numbers of points on the sides of a triangle, the number of
the proofs is the integral part of the corner number, and zero if that is negative. -/
theorem cornerArcs_eq_floor (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Canon.TetraComplex.cornerArcs w p q r =
      ⌊NormalSurface.cornerNumber (fun e => (w e : ℚ)) {p, q, r} p⌋₊ := by
  rw [cornerNumber_eq w hpq hpr hqr, Nat.floor_div_ofNat, Nat.floor_sub_natCast, Nat.floor_natCast]
  rfl

/-- The number of the proofs is the corner number itself exactly when the numbers of points on the
three sides satisfy the triangle inequality for this corner and have an even sum. -/
theorem cornerArcs_eq_cornerNumber_iff (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (Canon.TetraComplex.cornerArcs w p q r : ℚ) =
        NormalSurface.cornerNumber (fun e => (w e : ℚ)) {p, q, r} p ↔
      w {q, r} ≤ w {p, q} + w {p, r} ∧ Even (w {p, q} + w {p, r} + w {q, r}) := by
  rw [cornerNumber_eq w hpq hpr hqr, eq_div_iff two_ne_zero, eq_sub_iff_add_eq]
  norm_cast
  rw [Canon.TetraComplex.cornerArcs, Nat.even_iff]
  omega

end Published2.Links.NormalPattern
