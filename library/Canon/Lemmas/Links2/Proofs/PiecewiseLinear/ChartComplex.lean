/-
Combinatorial manifolds have piecewise-linear charts.
-/
import Canon.Lemmas.Links2.PiecewiseLinear.Chart
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold

/-!
# Piecewise-linear charts of combinatorial manifolds

The polyhedron of a finite simplicial complex has piecewise-linear charts in the half-space exactly
when the complex is a combinatorial manifold with boundary, a condition on the links of its faces.

## Main results

* `Published2.Links.PLChart.isManifold_space_iff_isCombinatorialManifoldWithBoundary`
* `Published2.Links.PLChart.isManifold_standardRealization`: triangulated manifolds.
-/

open Published2.PiecewiseLinear

namespace Published2.Links.PLChart

variable {n : ℕ}

/-- The polyhedron of a finite complex is a manifold if and only if the complex is a combinatorial
manifold with boundary. -/
theorem isManifold_space_iff_isCombinatorialManifoldWithBoundary {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq V]
    {K : Geometry.SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    IsManifold n K.space ↔ K.IsCombinatorialManifoldWithBoundary n := by
  rw [PLTopology.isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK]
  exact forall₂_congr fun _ hx => exists_chart_iff hx

/-- A triangulated piecewise linear manifold of the library is homeomorphic to a manifold, the
standard realisation of its complex. -/
theorem isManifold_standardRealization {M : Type*} [TopologicalSpace M]
    (X : PiecewiseLinearManifold n M) :
    IsManifold n (Geometry.SimplicialComplex.standardRealization
      X.complex.toPreAbstractSimplicialComplex).space :=
  (isManifold_space_iff_isCombinatorialManifoldWithBoundary
    X.isCombinatorialManifoldWithBoundary.1).2 X.isCombinatorialManifoldWithBoundary

end Published2.Links.PLChart
