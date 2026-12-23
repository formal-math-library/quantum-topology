import Canon.Geometry.Manifold.LabeledGraph

/-!
# Edges and loops of a graph in a manifold, and their labels

The edges and loops of a graph are nonempty connected subsets of the graph without its vertices,
any two of them are equal or disjoint, and together they cover the graph without its vertices.
When the graph without its vertices is connected and not empty it is the only edge or loop, and
when nothing is left of the graph there is none. The map of the labels of a labeled graph is an
involution, which exchanges the labels of opposite orientations.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Γ : SmoothManifoldGraph.Rep I M} {C C' : Set M}

namespace SmoothManifoldGraph.Rep

/-- An edge or loop of a graph lies in the graph and contains no vertex. -/
theorem IsComponent.subset (h : Γ.IsComponent C) : C ⊆ Γ.carrier \ Γ.vertexSet := by
  obtain ⟨x, -, rfl⟩ := h
  exact connectedComponentIn_subset _ _

/-- An edge or loop of a graph is connected. -/
theorem IsComponent.isConnected (h : Γ.IsComponent C) : IsConnected C := by
  obtain ⟨x, hx, rfl⟩ := h
  exact isConnected_connectedComponentIn_iff.2 hx

/-- Two edges or loops of a graph with a common point are equal. -/
theorem IsComponent.eq_of_mem (h : Γ.IsComponent C) (h' : Γ.IsComponent C') {z : M} (hz : z ∈ C)
    (hz' : z ∈ C') : C = C' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨x', -, rfl⟩ := h'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- Every point of a graph which is not a vertex lies on an edge or loop. -/
theorem exists_isComponent_mem {x : M} (hx : x ∈ Γ.carrier \ Γ.vertexSet) :
    ∃ C, Γ.IsComponent C ∧ x ∈ C :=
  ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- When the graph without its vertices is connected, it is the only edge or loop. -/
theorem isComponent_iff_of_isConnected (h : IsConnected (Γ.carrier \ Γ.vertexSet)) :
    Γ.IsComponent C ↔ C = Γ.carrier \ Γ.vertexSet := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨x, hx, (h.isPreconnected.connectedComponentIn hx).symm⟩

/-- A graph all of whose points are vertices has no edge or loop. -/
theorem not_isComponent_of_subset_vertices (h : Γ.carrier ⊆ Γ.vertexSet) : ¬ Γ.IsComponent C := by
  rintro ⟨x, hx, -⟩
  exact hx.2 (h hx.1)

end SmoothManifoldGraph.Rep

namespace LabeledSmoothGraph

variable {Λ : Type*} {τ : Λ → Λ}

/-- The map of the labels of a labeled graph is an involution. -/
theorem involutive (Γ : LabeledSmoothGraph I M Λ τ) : Function.Involutive τ :=
  Γ.2.2.1

/-- The labels of the two opposite orientations of an edge or loop of a labeled graph are
exchanged by the involution. -/
theorem label_reverse (Γ : LabeledSmoothGraph I M Λ τ) (hC : Γ.graph.IsComponent C)
    (o : Manifold.CurveOrientation I C) : Γ.label C hC o.reverse = τ (Γ.label C hC o) :=
  Γ.2.2.2 C hC o

end LabeledSmoothGraph

/-- In a partially oriented graph the signs of the two opposite orientations of an edge or loop
are opposite. -/
theorem PartiallyOrientedSmoothGraph.label_reverse (Γ : PartiallyOrientedSmoothGraph I M)
    (hC : Γ.graph.IsComponent C) (o : Manifold.CurveOrientation I C) :
    Γ.label C hC o.reverse = -Γ.label C hC o :=
  Γ.2.2.2 C hC o
