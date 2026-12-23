import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Published3.Knot.MilnorMap

/-!
# The equation of a torus knot

A torus knot is the set of zeros in a 3-sphere of a polynomial in two complex variables.  Officially
this is `Published3.torusKnotPolynomial p q`, for natural numbers `p` and `q`.  The function
`Canon.torusKnotEquation p q` on the unit sphere of `ℝ⁴`, for which `q` is an integer, is the value
of this polynomial in rescaled coordinates.

## Main results

* `Published3.Links.TorusKnotPolynomial.torusKnotEquation_eq`: the two equations agree.
-/

open Canon ComplexConjugate

namespace Published3.Links.TorusKnotPolynomial

/-- **The equations of the torus knots agree**: the function whose zeros on the unit sphere form the
torus knot of type `(p, q)` is the official polynomial of `p` and `|q|` in the rescaled coordinates
of the point, the second of which is conjugated when `q` is negative. -/
theorem torusKnotEquation_eq (p : ℕ) (q : ℤ) (x : SphereThree) :
    torusKnotEquation p q x = MvPolynomial.eval ![(2 : ℝ) * x.secondCoord,
      if 0 ≤ q then (2 / √3 : ℝ) * x.firstCoord else conj ((2 / √3 : ℝ) * x.firstCoord)]
        (torusKnotPolynomial p q.natAbs) := by
  simp only [torusKnotEquation, torusKnotPolynomial, conjPow]
  split_ifs with h
  · simp [show q.natAbs = q.toNat by omega]
  · simp [show q.natAbs = (-q).toNat by omega]

end Published3.Links.TorusKnotPolynomial
