import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Translations
import Canon.Published3.LinearAlgebra.SiegelTransformation

/-!
# Unipotent translations of Minkowski space

The unipotent map at a null vector, which some proofs use for the translations of a cusp, is the
official Siegel transformation of the Lorentz product.
-/

open Hyperbolic.HyperboloidCoord

namespace Published3.Links

/-- **The unipotent map** at `n` along `b` is the Siegel transformation of `n` and `b`. -/
theorem translate_eq_siegelTransformation {d : ℕ} (n b : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    LowDimensionalTopology.translate n b = siegelTransformation lorentzProd n b :=
  rfl

end Published3.Links
