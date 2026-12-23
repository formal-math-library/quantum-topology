import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Canon.Published2.KauffmanBracket.UnknotValue

/-!
# The value of a circle in the Kauffman bracket

`Canon.circleValue` is the Laurent polynomial `-A ^ 2 - A ^ (-2)`, the official
`Published2.KauffmanBracket.unknotValue` the same expression for a unit `A` of any commutative ring.

## Main results

* `Published3.Links.circleValue_eq_unknotValue`: they agree for the variable `A`.
* `Published3.Links.eval₂_circleValue`: the value of the polynomial at a unit is official.
-/

open LaurentPolynomial Published2.KauffmanBracket

namespace Published3.Links

/-- The value of a circle is the official loop value of the variable of the Laurent polynomials. -/
theorem circleValue_eq_unknotValue :
    Canon.circleValue = unknotValue (isUnit_T (R := ℤ) 1).unit := by
  have h : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; rfl)
  rw [unknotValue, h, IsUnit.unit_spec, T_pow, T_pow]
  rfl

/-- The value of a circle at a unit `A` of a commutative ring is the official loop value of `A`. -/
theorem eval₂_circleValue {R : Type*} [CommRing R] (A : Rˣ) :
    eval₂ (Int.castRingHom R) A Canon.circleValue = unknotValue A := by
  rw [Canon.circleValue, map_sub, map_neg, eval₂_T, eval₂_T, unknotValue]
  norm_cast

end Published3.Links
