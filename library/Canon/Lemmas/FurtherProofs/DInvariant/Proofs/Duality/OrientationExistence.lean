import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Covering.IntegralCover
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Existence of orientations

Let `M` be a Hausdorff manifold of dimension `n ≠ 0`: every point lies in the source of a chart
with values in `ℝⁿ`.  Each chart `e` gives at the points `x` of its source a local orientation,
the class of the chains which represent at `x` the orientation pulled back along `e`
(`AlgebraicTopology.IsOrientationCycleAt`).  Two charts `e` and `e'` differ at a common point
`x` by a sign `u = ± 1`: a chain `w` represents the local orientation of `e` exactly when `u • w`
represents that of `e'`.  The sign is locally constant in `x`, and the signs of three charts
satisfy the cocycle condition, so they are the transition functions of a covering of `M` with
two sheets, the *orientation covering* (Hatcher, Section 3.3), and a continuous section of it is
an orientation of `M` on chains (`AlgebraicTopology.IsOrientation`).

A covering with two sheets of a path connected space whose fundamental group has no non-trivial
homomorphism to the group with two elements has a section; so such a manifold has an
orientation, for instance when its first integral homology vanishes.  More generally the
orientation covering is trivial over the source of every chart, so it has a section as soon as
the first integral homology of the manifold comes from loops inside the source of one chart.

## Main definitions

* `AlgebraicTopology.chartOrientationSign e e' x`: the sign of the change of charts.
-/

open CategoryTheory Simplicial Opposite Module

open scoped Topology

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-! ### The sign of a change of charts -/

/-! ### The orientation covering -/

section Covering

variable [T2Space M]

variable {e : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [T2Space M] in
/-- A space in which every point lies in the source of a chart with values in `ℝⁿ` is locally
path connected. -/
theorem locallyPathConnectedSpace_of_forall_exists_chart
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    LocallyPathConnectedSpace M :=
  letI := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin n)) M hM
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M

end Covering

end FurtherProofs.DInvariant.AlgebraicTopology
