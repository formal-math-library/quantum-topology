import Canon.Geometry.Manifold.SmoothGraph

/-!
# The laws of a graph in a smooth manifold

The conditions under which a subset of a smooth manifold, with a set of internal vertices,
represents a graph, stated one by one for a given representative.
-/

open Set Topology
open scoped Manifold ContDiff

namespace SmoothManifoldGraph.Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (Γ : Rep I M)

/-- The graph is compact. -/
theorem isCompact_carrier : IsCompact Γ.carrier :=
  Γ.2.1

/-- The internal vertices are points of the graph off the boundary of the manifold. -/
theorem intVertices_subset : Γ.intVertices ⊆ Γ.carrier \ I.boundary M :=
  Γ.2.2.1

/-- Near each of its points off the boundary of the manifold, the graph without its internal
vertices is an open smooth arc through the point. -/
theorem isCurveAt_of_notMem_boundary : ∀ x ∈ Γ.carrier \ Γ.intVertices, x ∉ I.boundary M →
    Manifold.IsCurveAt I (Γ.carrier \ Γ.intVertices) x (Ioo (-1) 1) :=
  Γ.2.2.2.1

/-- Near each of its points on the boundary of the manifold, the graph without its internal
vertices is a smooth arc ending at the point. -/
theorem isCurveAt_of_mem_boundary : ∀ x ∈ Γ.carrier \ Γ.intVertices, x ∈ I.boundary M →
    Manifold.IsCurveAt I (Γ.carrier \ Γ.intVertices) x (Ico 0 1) :=
  Γ.2.2.2.2.1

/-- The internal vertices form a closed subset of the manifold. -/
theorem isClosed_intVertices : IsClosed Γ.intVertices :=
  Γ.2.2.2.2.2.1

/-- The internal vertices form a discrete subset of the manifold. -/
theorem isDiscrete_intVertices : IsDiscrete Γ.intVertices :=
  Γ.2.2.2.2.2.2.1

/-- The graph has a star of finitely many arcs at each internal vertex. -/
theorem exists_hasStarAt :
    ∀ v ∈ Γ.intVertices, ∃ n, Manifold.HasStarAt I Γ.carrier Γ.intVertices v n :=
  Γ.2.2.2.2.2.2.2.1

/-- No internal vertex is 2-valent. -/
theorem not_hasStarAt_two :
    ∀ v ∈ Γ.intVertices, ¬ Manifold.HasStarAt I Γ.carrier Γ.intVertices v 2 :=
  Γ.2.2.2.2.2.2.2.2

end SmoothManifoldGraph.Rep
