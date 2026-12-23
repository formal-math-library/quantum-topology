/-
Doubly pointed diagrams of knots in the three-sphere with their analytic data.
-/
import Canon.Manifold3.KnotDiagram
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The data of τ for knots in the three-sphere

Every knot in a simply connected manifold is null-homologous.  So a flow of positive genus on the
three-sphere which carries a knot gives the data that τ is read from: an admissible doubly pointed
diagram of the knot, which is one for the knot-filtered complex, with analytic data.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

/-- A knot in a simply connected manifold is null-homologous. -/
theorem isNullHomologous_of_simplyConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    (K : Knot.Link I M 1) : K.IsNullHomologous := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop) = 1 :=
    Subsingleton.elim _ _
  rw [Knot.Link.IsNullHomologous, h, map_one]

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag

end
