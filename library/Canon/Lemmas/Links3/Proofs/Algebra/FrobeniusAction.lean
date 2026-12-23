import Canon.Lemmas.RingTheory.SkewPolynomialOre
import Canon.Published3.Algebra.EndomorphismAction

/-!
# The action by powers of the Frobenius endomorphism

`SkewPolynomial.frobeniusAction` lets the natural numbers act on the rational functions over the
field with two elements.  It is the official action `Published3.endomorphismAction` by the powers of
an endomorphism, for the Frobenius endomorphism.
-/

namespace Published3.Links.FrobeniusAction

/-- **The Frobenius action** is the action by the powers of the Frobenius endomorphism `a ↦ a ^ 2`
of the rational functions over the field with two elements. -/
theorem frobeniusAction_eq :
    SkewPolynomial.frobeniusAction = endomorphismAction (frobenius (RatFunc (ZMod 2)) 2) :=
  rfl

end Published3.Links.FrobeniusAction
