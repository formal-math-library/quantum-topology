import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Clauses
import Canon.Lemmas.Links3.Proofs.Hyperbolic.UnipotentTranslation

/-!
# Exact translations of Minkowski space

The proofs on cusps compute the unipotent maps of Minkowski space on vectors with coordinates in a
number field, which are given by lists of integers.  The values are those of the official Siegel
transformation of the Lorentz product.
-/

open LowDimensionalTopology.Exact Hyperbolic.HyperboloidCoord

namespace Published3.Links

/-- **The exact unipotent map** computes the Siegel transformation: `θ` is the generator of the
number field and `vecVal θ` the value of a vector. -/
theorem vecVal_translateVec_eq_siegelTransformation (θ : ℝ) (n b z : Vec) :
    vecVal θ (translateVec n b z) =
      siegelTransformation lorentzProd (vecVal θ n) (vecVal θ b) (vecVal θ z) :=
  (vecVal_translateVec θ n b z).trans
    (congrFun (translate_eq_siegelTransformation (vecVal θ n) (vecVal θ b)) _)

end Published3.Links
