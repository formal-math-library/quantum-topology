/-
Polygonal arcs and polygonal graphs in the plane.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Polygonal arcs and graphs

A polygonal arc is given by its number of edges and its vertices.  A polygonal graph is a union of
finitely many segments.

## Main definitions

* `FloerLinks.SameLink.polyline`: the points of a polygonal arc.
* `FloerLinks.SameLink.IsSimplePolyline`: the arc has no double point.
* `FloerLinks.SameLink.IsSegmentUnion`: a union of finitely many segments.

## Main results

* `FloerLinks.SameLink.IsSegmentUnion.union`: unions of two graphs are graphs.
* `FloerLinks.SameLink.isSegmentUnion_polyline`: an arc is a graph.
* `FloerLinks.SameLink.IsSegmentUnion.isCompact`: graphs are compact.
-/

open Set

namespace FloerLinks.SameLink

/-- The polygonal arc with `n` edges through the vertices `v 0, …, v n`. -/
def polyline (v : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i < n, segment ℝ (v i) (v (i + 1))

/-- No edge is a point, neighbouring edges meet in their common vertex alone and other edges do not
meet. -/
def IsSimplePolyline (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  (∀ i < n, v i ≠ v (i + 1)) ∧ ∀ i j, i < j → j < n →
    segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v j) (v (j + 1)) ⊆
      {x | j = i + 1 ∧ x = v j}

/-- The union of finitely many segments. -/
def IsSegmentUnion (X : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset ((ℝ × ℝ) × (ℝ × ℝ)), X = ⋃ p ∈ s, segment ℝ p.1 p.2

/-- The union of two polygonal graphs is one. -/
theorem IsSegmentUnion.union {X Y : Set (ℝ × ℝ)} (hX : IsSegmentUnion X) (hY : IsSegmentUnion Y) :
    IsSegmentUnion (X ∪ Y) := by
  classical
  obtain ⟨s, rfl⟩ := hX
  obtain ⟨t, rfl⟩ := hY
  exact ⟨s ∪ t, by rw [Finset.set_biUnion_union]⟩

/-- A polygonal arc is a polygonal graph. -/
theorem isSegmentUnion_polyline (v : ℕ → ℝ × ℝ) (n : ℕ) : IsSegmentUnion (polyline v n) := by
  classical
  refine ⟨(Finset.range n).image fun i => (v i, v (i + 1)), ?_⟩
  simp [polyline]

/-- A polygonal graph is compact. -/
theorem IsSegmentUnion.isCompact {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X) : IsCompact X := by
  obtain ⟨s, rfl⟩ := hX
  refine s.finite_toSet.isCompact_biUnion fun p _ => ?_
  rw [← convexHull_pair]
  exact (Set.toFinite _).isCompact_convexHull ℝ

end FloerLinks.SameLink
