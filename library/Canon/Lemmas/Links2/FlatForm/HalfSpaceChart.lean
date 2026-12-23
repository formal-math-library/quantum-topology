/-
Hyperbolic 3-space as a manifold with the coordinates of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# The chart of the upper half-space
-/

namespace Published2.FlatForm

open Hyperbolic

/-- Hyperbolic 3-space as a manifold modelled on `ℂ × ℝ`: its only chart is given by the coordinates
`(z, t)` of the upper half-space. -/
@[reducible] noncomputable def halfSpaceChart : ChartedSpace (ℂ × ℝ) UpperHalfSpace :=
  have : Nonempty UpperHalfSpace := ⟨.mk 0 1 one_pos⟩
  UpperHalfSpace.isOpenEmbedding_coords.singletonChartedSpace

end Published2.FlatForm
