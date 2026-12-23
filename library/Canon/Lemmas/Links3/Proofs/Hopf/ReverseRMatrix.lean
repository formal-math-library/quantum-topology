import Canon.Other.Proofs.HopfAlgebra.Quasitriangular.Reverse
import Canon.Published3.Hopf.ReverseRMatrix

/-!
# The two forms of the reverse R-matrix

`Canon.IsUniversalRMatrix.reverseElement` is the flip of the inverse of a universal R-matrix and
`Published3.reverseRMatrix` the inverse of its flip.

## Main results

* `Published3.Links.ReverseRMatrix.reverseElement_eq`: they are equal.
-/

open scoped TensorProduct

namespace Published3.Links.ReverseRMatrix

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-- **The flip of the inverse of a universal R-matrix is the inverse of its flip**, for every
universal R-matrix of a Hopf algebra. -/
theorem reverseElement_eq (hR : Canon.IsUniversalRMatrix R) :
    hR.reverseElement = reverseRMatrix k R :=
  (Ring.inverse_unit (Units.map (Canon.tensorFlip k (H := H) : H ⊗[k] H →* H ⊗[k] H)
    hR.isUnit.unit)).symm

end Published3.Links.ReverseRMatrix
