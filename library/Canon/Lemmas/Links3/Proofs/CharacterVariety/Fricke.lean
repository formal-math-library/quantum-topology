import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Pair
import Canon.Published3.CharacterVariety.FrickePolynomial

/-!
# The Fricke polynomial

Some proofs use the expression `a² + b² + c² - a b c - 2` in three elements of a commutative ring,
`Canon.CharacterVariety.HandlebodyDensity.fricke a b c`. It is the value of the official Fricke
polynomial at these elements.
-/

namespace Published3.Links

/-- **The Fricke polynomial.** Its value at three elements `a`, `b`, `c` of a commutative ring is
`Canon.CharacterVariety.HandlebodyDensity.fricke a b c`. -/
theorem eval_frickePolynomial {R : Type*} [CommRing R] (a b c : R) :
    MvPolynomial.eval ![a, b, c] (frickePolynomial R) =
      Canon.CharacterVariety.HandlebodyDensity.fricke a b c := by
  simp [frickePolynomial, Canon.CharacterVariety.HandlebodyDensity.fricke]

/-- The Fricke polynomial is the value of `Canon.CharacterVariety.HandlebodyDensity.fricke` at the
three variables. -/
theorem frickePolynomial_eq_fricke (R : Type*) [CommRing R] :
    frickePolynomial R = Canon.CharacterVariety.HandlebodyDensity.fricke (.X 0) (.X 1) (.X 2) :=
  rfl

end Published3.Links
