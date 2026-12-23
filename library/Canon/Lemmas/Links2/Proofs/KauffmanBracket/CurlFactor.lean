import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Published2.KauffmanBracket.Diagram

/-!
# The factor of a curl

The proofs compute Kauffman brackets as Laurent polynomials in one variable and call the factor of
a curl `Canon.UnorientedDiagram.kinkUnit`.  Officially the factor is
`Published2.KauffmanBracket.curlFactor A` for a unit `A` of any commutative ring.  The first is the
second at the variable.

## Main result

* `Published2.Links.KauffmanBracket.kinkUnit_eq_curlFactor`.
-/

namespace Published2.Links.KauffmanBracket

open LaurentPolynomial

/-- **Curl factors agree**: the factor of a curl in the proofs is the official one at the variable
of the Laurent polynomials. -/
theorem kinkUnit_eq_curlFactor : Canon.UnorientedDiagram.kinkUnit =
    Published2.KauffmanBracket.curlFactor (isUnit_T (R := ℤ) 1).unit :=
  congrArg (fun u : ℤ[T;T⁻¹]ˣ => -u ^ 3) (Units.ext rfl)

end Published2.Links.KauffmanBracket
