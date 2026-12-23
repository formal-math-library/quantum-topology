import Canon.Lemmas.SUnitEquation.Roth.Norm
import Canon.Published.Heights.PolynomialLength

/-!
# The length of a polynomial

The length, or `ℓ¹`-norm, of a polynomial in one variable is the sum of the seminorms of its
coefficients. It is written `Polynomial.lOneNorm N p` for a seminorm `N` that is given apart from
the ring, and `Published.Heights.length p` for a ring that carries its seminorm. Here the two are
identified.

## Main results

* `Published.Links.PolynomialLength.lOneNorm_eq_length`: the two lengths for any seminorm on a ring.
* `Published.Links.PolynomialLength.length_eq_lOneNorm`: the two lengths for a seminormed ring.
-/

namespace Published.Links.PolynomialLength

open Polynomial Published.Heights

/-- **The lengths of a polynomial agree.** For every seminorm `N` on a ring `R`, the norm
`Polynomial.lOneNorm N` is the length `Published.Heights.length` over the seminormed ring `R`. -/
theorem lOneNorm_eq_length {R : Type*} [Ring R] (N : RingSeminorm R) (p : R[X]) :
    letI := N.toSeminormedRing
    p.lOneNorm N = length p :=
  rfl

/-- The length over a seminormed ring is the norm for the seminorm of this ring. -/
theorem length_eq_lOneNorm {A : Type*} [SeminormedRing A] (p : A[X]) :
    length p = p.lOneNorm (SeminormedRing.toRingSeminorm A) :=
  rfl

end Published.Links.PolynomialLength
