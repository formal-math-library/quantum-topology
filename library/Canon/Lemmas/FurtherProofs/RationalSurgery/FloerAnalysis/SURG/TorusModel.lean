/-
The domains of the three curves of the surgery triangle in the punctured torus.
-/
import Mathlib.Analysis.Convex.PathConnected

/-!
# The punctured torus of the surgery triangle

In coordinates `(u, v)` modulo one the punctured torus is the union of the bands
`|u| < 1/2 - η` and `|v| < 1/2 - η`, and the three curves are `v = 0`, `u = 0` and `u + v = c`
with `2 η < c`.  A multiplicity function that vanishes on the cell with the basepoint is given by
two integers, on the cells `T₁` and `T₂`.  So the triply periodic domains are the multiples of
`T₁ - T₂`, and the non-negative domains of triangles are exactly `T₁` and `T₂`.
-/

open Set

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TorusModel

/-- The union of the two bands, periodic in both coordinates. -/
def bands (η : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ m : ℤ, |p.1 - m| < 1 / 2 - η} ∪ {p | ∃ m : ℤ, |p.2 - m| < 1 / 2 - η}

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TorusModel
