import Canon.Geometry.Manifold.SmoothGraph
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Line

/-!
# Graphs in the real line

The graph with one vertex and no edge, the graph formed by a segment with its two ends as
vertices, and the graphs formed by a segment and a point off it. The real line has no boundary, so
the ends of a segment are internal vertices and none of these graphs has an external vertex.
-/

open Set Topology
open scoped Manifold ContDiff

namespace SmoothManifoldGraph.Rep

open Manifold Manifold.RealLine

/-- A point of the real line, declared a vertex, is a graph. -/
theorem isRep_point (a : ℝ) : IsRep 𝓘(ℝ, ℝ) ({a} : Set ℝ) {a} := by
  refine ⟨isCompact_singleton, ?_, ?_, ?_, isClosed_singleton, subsingleton_singleton.isDiscrete,
    ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
  · intro x hx
    simp at hx
  · intro x hx
    simp at hx
  · rintro v rfl
    exact ⟨0, hasStarAt_zero self_mem_nhdsWithin⟩
  · rintro v rfl h2
    have := (hasStarAt_zero (I := 𝓘(ℝ, ℝ)) (V := {v}) (self_mem_nhdsWithin (a := v)
      (s := {v}))).unique h2
    omega

/-- The graph in the real line with the single vertex `a` and no edge. -/
noncomputable def point (a : ℝ) : Rep 𝓘(ℝ, ℝ) ℝ :=
  ⟨({a}, {a}), isRep_point a⟩

/-- A segment of the real line, with its two ends declared vertices, is a graph. -/
theorem isRep_segment {a b : ℝ} (hab : a < b) : IsRep 𝓘(ℝ, ℝ) (Icc a b) {a, b} := by
  refine ⟨isCompact_Icc, ?_, fun _ hx _ => isCurveAt_segment hx, ?_, (Set.toFinite {a, b}).isClosed,
    (Set.toFinite {a, b}).isDiscrete, ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    rintro x (rfl | rfl)
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  · intro x _ hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · rintro v (rfl | rfl)
    · exact ⟨1, hasStarAt_segment_left hab⟩
    · exact ⟨1, hasStarAt_segment_right hab⟩
  · rintro v (rfl | rfl) h2
    · have := (hasStarAt_segment_left hab).unique h2
      omega
    · have := (hasStarAt_segment_right hab).unique h2
      omega

/-- The graph in the real line formed by the segment from `a` to `b`, whose two ends are its
internal vertices. -/
noncomputable def segment (a b : ℝ) (hab : a < b) : Rep 𝓘(ℝ, ℝ) ℝ :=
  ⟨(Icc a b, {a, b}), isRep_segment hab⟩

/-- The vertices of a segment are its two ends. -/
theorem vertexSet_segment {a b : ℝ} (hab : a < b) : (segment a b hab).vertexSet = {a, b} := by
  unfold vertexSet externalVertices
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty]
  rfl

/-- A segment of the real line together with a point off it, with the two ends of the segment and
the point declared vertices, is a graph. -/
theorem isRep_segment_union_point {a b c : ℝ} (hab : a < b) (hc : c ∉ Icc a b) :
    IsRep 𝓘(ℝ, ℝ) (Icc a b ∪ {c}) ({a, b} ∪ {c}) := by
  have hac : a ≠ c := fun h => hc (h ▸ ⟨le_rfl, hab.le⟩)
  have hbc : b ≠ c := fun h => hc (h ▸ ⟨hab.le, le_rfl⟩)
  refine ⟨isCompact_Icc.union isCompact_singleton, ?_, fun x hx _ => ?_, ?_,
    (Set.toFinite _).isClosed, (Set.toFinite _).isDiscrete, ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    rintro x ((rfl | rfl) | rfl)
    · exact Or.inl ⟨le_rfl, hab.le⟩
    · exact Or.inl ⟨hab.le, le_rfl⟩
    · exact Or.inr rfl
  · rw [union_singleton_sdiff_union_singleton _ hc] at hx ⊢
    exact isCurveAt_segment hx
  · intro x _ hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · rintro v ((rfl | rfl) | rfl)
    · exact ⟨1, (hasStarAt_segment_left hab).union_singleton hc hac⟩
    · exact ⟨1, (hasStarAt_segment_right hab).union_singleton hc hbc⟩
    · exact ⟨0, hasStarAt_zero_union_singleton isClosed_Icc hc⟩
  · rintro v ((rfl | rfl) | rfl) h2
    · have := ((hasStarAt_segment_left hab).union_singleton hc hac).unique h2
      omega
    · have := ((hasStarAt_segment_right hab).union_singleton hc hbc).unique h2
      omega
    · have := (hasStarAt_zero_union_singleton (I := 𝓘(ℝ, ℝ)) isClosed_Icc hc).unique h2
      omega

/-- The graph in the real line formed by the point `0` and, on its right, the segment from `1`
to `2`: three vertices and one edge. -/
noncomputable def pointSegment : Rep 𝓘(ℝ, ℝ) ℝ :=
  ⟨(Icc 1 2 ∪ {0}, {1, 2} ∪ {0}), isRep_segment_union_point one_lt_two (by simp)⟩

/-- The graph in the real line formed by the segment from `-2` to `-1` and, on its right, the
point `0`: the mirror image of `pointSegment` under `x ↦ -x`. -/
noncomputable def segmentPoint : Rep 𝓘(ℝ, ℝ) ℝ :=
  ⟨(Icc (-2) (-1) ∪ {0}, {-2, -1} ∪ {0}), isRep_segment_union_point (by norm_num) (by simp)⟩

end SmoothManifoldGraph.Rep
