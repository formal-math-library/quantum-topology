import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.Links2.AttachingCircles.Criteria

/-!
# Families of circles of pointed diagrams

The proofs isotope one family of circles of a pointed Heegaard diagram and keep the property that
every component of the complement contains exactly one basepoint. On a closed surface of genus `g`
such a family of `g + k - 1` circles is a set of attaching circles of a diagram with these `k`
basepoints.

## Main results

* `Published2.Links.AttachingCircles.isPointedFamily_iff`: the families on a closed surface.
* `Published2.Links.AttachingCircles.isDiagramFamily_iff`: the families on the surface of a diagram.
-/

open Set
open FloerAnalysis Published2.AttachingCircles

namespace Published2.Links.AttachingCircles

/-- On a closed surface of genus `g` the pointed families of `g + k - 1` circles for `k` basepoints
are the sets of attaching circles of a diagram with these basepoints. -/
theorem isPointedFamily_iff {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {g n k : ℕ} (hS : Surface.IsOfType S g 0 0) (hn : n + 1 = g + k) {w : Fin k → S}
    {γ : Fin n → Circle → S} : INV.IsPointedFamily w γ ↔ IsPointedSet w γ := by
  refine ⟨fun h => isPointedSet_iff.2 ⟨⟨g, hS, hn⟩, ⟨h.isSmoothEmbedding, h.disjoint, fun i => ?_⟩,
    h.component⟩, fun h => ⟨h.isCircleSystem.1, h.isCircleSystem.2.1, fun m hm => ?_,
    h.existsUnique_mem⟩⟩
  · rw [disjoint_right]
    rintro _ ⟨m, rfl⟩ hm
    exact h.notMem m (mem_iUnion.2 ⟨i, hm⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (h.isCircleSystem.2.2 i) hi (mem_range_self m)

/-- On the surface of a pointed Heegaard diagram the families of circles which may stand in the
diagram are the sets of attaching circles for its basepoints. -/
theorem isDiagramFamily_iff {D : PointedDiagram} {c : Fin D.d → Circle → D.Surface} :
    Isotopy.IsDiagramFamily D c ↔ IsPointedSet D.w c := by
  rw [← isPointedFamily_iff D.isOfType D.d_add_one]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Published2.Links.AttachingCircles
