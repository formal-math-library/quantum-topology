import Canon.Lemmas.Khovanov.Basepoint.Equiv

/-!
# The matrix of Khovanov's differential

The proofs about marked arcs write Khovanov's differential as the matrix
`KhovanovB.khovanovMatrix R D` on the generators of an abstract cube of circles, acting on row
vectors.  Its entries are the official coefficients `KhovanovB.differentialCoeff D`.

## Main results

* `Published3.Links.khovanovMatrix_equivSigma`
-/

open Diagram KhovanovB

namespace Published3.Links

/-- **The matrix of Khovanov's differential.** Over every commutative ring, the entry at two
enhanced states is the coefficient with which the second one occurs in the differential of the
first one. -/
theorem khovanovMatrix_equivSigma (R : Type*) [CommRing R] (D : PD) (x y : EnhancedState D) :
    khovanovMatrix R D (EnhancedState.equivSigma D y) (EnhancedState.equivSigma D x) =
      (differentialCoeff D x y : R) := by
  rw [differentialCoeff, incidence_eq_planarCube D.isPlanar]
  rfl

end Published3.Links
