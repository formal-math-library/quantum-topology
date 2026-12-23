import Canon.Lemmas.GroupTheory.MilnorCongruence.Subword
import Canon.Published2.MagnusCoefficient

/-!
# Coefficients of the Magnus expansion

The proofs use the coefficients of the Magnus expansion over the integers, and the official notion
has coefficients in any commutative ring.
-/

namespace Published2.Links.MagnusCoefficient

/-- **Magnus coefficients.**  The coefficient of the proofs is the official one with integer
coefficients, for all monomials and all elements of a free group. -/
theorem magnusSubwordCoeff_eq {X : Type*} (v : List X) (w : FreeGroup X) :
    FreeGroup.magnusSubwordCoeff v w = magnusCoefficient ℤ w v :=
  rfl

end Published2.Links.MagnusCoefficient
