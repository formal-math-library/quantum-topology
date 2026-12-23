/-
Change of coefficients in the Hecke algebras of the framed Homfly skein.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Coefficients
import Canon.Published2.HomflyCoefficients.Hecke

/-!
# Change of coefficients in the Hecke algebras of the skein

`Homfly.heckeMap φ z n` changes the coefficients of the Hecke algebra with the relation
`T² = z T + 1` along a ring homomorphism `φ`.

## Main results

* `Published2.Links.Homfly.heckeMap_eq`: it is the official change of coefficients, for this
  relation.
-/

namespace Published2.Links.Homfly

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')

/-- **The change of coefficients of the proofs is the official one** for the quadratic relation
`T² = z T + 1`, for every homomorphism of commutative rings, every `z` and every number of
strands. -/
theorem heckeMap_eq (z : R) (n : ℕ) :
    _root_.Homfly.heckeMap φ z n = Published2.HomflyCoefficients.heckeMap φ rfl (map_one φ) n :=
  rfl

end Published2.Links.Homfly
