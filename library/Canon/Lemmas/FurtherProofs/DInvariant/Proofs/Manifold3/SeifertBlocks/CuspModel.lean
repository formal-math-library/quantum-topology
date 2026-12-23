import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The invariant geometry on the base of Seifert blocks

The base of Seifert blocks is the plane without `0` and `1`, with the cusps at `∞`, `0` and `1`.
Near the `i`-th cusp the connection form is `α i / β i` times the angular form and the density of
the metric is that of a cone of angle `2π / β i`; a cut-off joins them to the form `0` and to the
flat metric.  With these values both extend smoothly over the solid tori.
-/

open Set Filter Topology

open scoped ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3.SeifertBlocks

/-- The point with the coordinate `ξ` at the `i`-th of the cusps `∞`, `0`, `1`. -/
def cusp : Fin 3 → ℂ → ℂ :=
  ![fun ξ => 4 / ξ, fun ξ => ξ / 4, fun ξ => 1 + ξ / 4]

end FurtherProofs.DInvariant.Manifold3.SeifertBlocks
