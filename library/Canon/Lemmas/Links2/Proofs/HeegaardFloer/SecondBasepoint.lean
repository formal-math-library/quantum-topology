/-
The diagram of a knot with its second basepoints, in the proofs and in the definition.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ColumnRowRank
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Published2.SecondBasepoint

/-!
# A Heegaard diagram with its second basepoints

The second basepoints of a Heegaard diagram of a knot are basepoints for both families of circles.
So the diagram with these basepoints in place of the first ones is defined, and it is the diagram
that the proof about the rows of the knot complex uses.

## Main results

* `Published2.Links.SecondBasepoint.isPointedSet`: the second basepoints are basepoints.
* `Published2.Links.SecondBasepoint.secondPointed_eq_diagram`: the two diagrams are equal.
-/

open Set FloerAnalysis Published2.AttachingCircles
open scoped Manifold ContDiff

namespace Published2.Links.SecondBasepoint

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {z : Fin D.k → D.Surface}
  {K : Knot.Link (𝓡 3) M 1}

/-- The second basepoints of a diagram of a knot are basepoints for both families of circles. -/
theorem isPointedSet (h : D.IsKnotDiagramOf o z K) :
    IsPointedSet z D.lower ∧ IsPointedSet z D.upper := by
  obtain ⟨-, hz, hl, hu⟩ := Surgery.secondPointed_fields h
  have hD : ∃ g, Surface.IsOfType D.Surface g 0 0 ∧ D.d + 1 = g + D.k :=
    ⟨D.genus, D.isOfType, D.d_add_one⟩
  refine ⟨isPointedSet_iff.2 ⟨hD, ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun i =>
    disjoint_left.2 ?_⟩, hl⟩, isPointedSet_iff.2 ⟨hD, ⟨D.upper_isSmoothEmbedding, D.upper_disjoint,
    fun i => disjoint_left.2 ?_⟩, hu⟩⟩
  · rintro _ hp ⟨m, rfl⟩
    exact hz m (.inl (mem_iUnion.2 ⟨i, hp⟩))
  · rintro _ hp ⟨m, rfl⟩
    exact hz m (.inr (mem_iUnion.2 ⟨i, hp⟩))

/-- **The diagram with the second basepoints** that the proofs use is the one of the definition. -/
theorem secondPointed_eq_diagram (h : D.IsKnotDiagramOf o z K) :
    Surgery.secondPointed h =
      Published2.SecondBasepoint.diagram D z (isPointedSet h).1 (isPointedSet h).2 :=
  rfl

end Published2.Links.SecondBasepoint
