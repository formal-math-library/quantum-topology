import Canon.Lemmas.LMOV.Configuration.BaseChange
import Canon.Published2.HomflyCoefficients.Hecke

/-!
# Change of coefficients in the Hecke algebras of single crossings

The map `LMOV.Configuration.mapHk` of the proofs goes from the Hecke algebra with the coefficients
`s ^ 2 - 1` and `s ^ 2` to the one with the same expressions in the image of `s`.  It is the
official change of coefficients.

## Main result

* `mapHk_eq`: the two maps are equal.
-/

open HeckeAlgebraB LMOV LMOV.Configuration Published2.HomflyCoefficients

namespace Published2.Links.HeckeAlgebra

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Changing the coefficients and then replacing them by equal ones. -/
private theorem congrParam_mapRingHom (f : R →+* R') {a b : R} {a' b' : R'} (N : ℕ) (ha : f a = a')
    (hb : f b = b') (x : HeckeAlgebraB R a b N) :
    congrParam N ha hb (mapRingHom f a b N x) = heckeMap f ha hb N x := by
  subst ha hb
  rfl

/-- **The map of the proofs is the official change of coefficients**, for every ring homomorphism
and every invertible `s`. -/
theorem mapHk_eq (f : R →+* R') (s : Rˣ) (N : ℕ) :
    mapHk f s N = heckeMap f (by simp) (by simp) N :=
  RingHom.ext fun _ => congrParam_mapRingHom f N _ _ _

end Published2.Links.HeckeAlgebra
