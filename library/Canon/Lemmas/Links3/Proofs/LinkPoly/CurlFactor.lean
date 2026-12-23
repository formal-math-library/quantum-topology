import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketModel
import Canon.Published2.KauffmanBracket.Diagram

/-!
# The curl factor of the Kauffman bracket

`Canon.UnorientedDiagram.curlFactor`, by which a positive curl multiplies the bracket of a diagram,
is the official curl factor `Published2.KauffmanBracket.curlFactor A` at the variable `A` of the
Laurent polynomials.
-/

namespace Published3.Links.CurlFactor

open LaurentPolynomial

/-- **The curl factor.** The unit `-A ^ 3` of the ring of Laurent polynomials is the official curl
factor at the variable `A`. -/
theorem curlFactor_eq : Canon.UnorientedDiagram.curlFactor =
    Published2.KauffmanBracket.curlFactor (isUnit_T (R := ℤ) 1).unit := by
  ext1
  rw [Published2.KauffmanBracket.curlFactor, Units.val_neg, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, T_pow]
  rfl

end Published3.Links.CurlFactor
