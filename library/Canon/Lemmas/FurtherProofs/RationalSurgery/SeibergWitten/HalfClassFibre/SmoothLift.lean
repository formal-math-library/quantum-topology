/-
Smooth lifts, smooth extensions of maps to the circle and smooth logarithms near closed sets.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Smoothing near a closed set

On a compact manifold a continuous lift to spinors of a smooth map to the sphere over a closed
set is replaced by a smooth lift of length one on an open set around it: extend, approximate and
project.  A map of a closed set to the circle agrees up to a logarithm with a smooth function of
modulus one near the set, and such a function with a continuous logarithm on the set has a
smooth one near the set.

## Main definitions

* `SeibergWitten.coordPair`: a vector of three-space as a real and a complex number.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Matrix

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

/-- A vector of three-space as a real and a complex number. -/
def coordPair (v : Fin 3 → ℝ) : ℝ × ℂ :=
  (v 0, ⟨v 1, v 2⟩)

end FurtherProofs.RationalSurgery.SeibergWitten
