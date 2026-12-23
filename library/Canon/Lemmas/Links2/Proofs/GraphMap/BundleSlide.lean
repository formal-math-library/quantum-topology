/-
The slide of a bundle of strands in the proofs and the official slide of the image of a vertex.
-/
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Slide
import Canon.Published2.GraphMap.VertexHomotopy

/-!
# The slide of a bundle of strands

When a map of fat graphs is not tight, the proofs on mapping classes choose a vertex of the
subdivided source at which all strands run over one dart, and slide the image of this vertex across
that dart. They read the new map after another map into the source.  On the graphs without the
cyclic orders this is the official slide of the image of the vertex, applied to the map that takes
each strand to the edge under it.

## Main statement

* `Published2.Links.FatGraphMap.graphMap_slide`: the slides agree.
-/

namespace Published2.Links.FatGraphMap

open Surface.FatGraph

variable {G H K : Surface.FatGraph} {g : FatMap G H} {h : H.Dart} {s₀ : g.Strands}

/-- At the vertex of a bundle all strands run over the dart of the bundle. -/
theorem slideVertex_condition (hB : g.IsBundle h s₀) :
    (graph H).source h = (graphMap g.toWalkMap).strandMap.onVertex
        ((graphMap g.toWalkMap).subdivision.source (strandEquiv _ s₀)) ∧
      ∀ s, (graphMap g.toWalkMap).subdivision.source s =
          (graphMap g.toWalkMap).subdivision.source (strandEquiv _ s₀) →
        ((graphMap g.toWalkMap).strandMap.onEdge s).head? = some h := by
  refine ⟨?_, fun s hs => ?_⟩
  · refine Eq.trans ?_ ((graphMap g.toWalkMap).strandMapVertex_source (strandEquiv _ s₀)).symm
    exact congrArg _ (hB.over_eq s₀ (g.strandSameVertex_refl s₀)).symm
  · obtain ⟨t, rfl⟩ := (strandEquiv g.toWalkMap).surjective s
    exact congrArg some (hB.over_eq t (source_strandEquiv_eq_iff.1 hs.symm))

open Classical in
/-- After the slide of the vertex of a bundle the strands that start or end there are left out. -/
theorem onEdge_slideVertex_strandEquiv (hB : g.IsBundle h s₀) (s : g.Strands) :
    (GraphMap.slideVertex _ _ h (slideVertex_condition hB)).onEdge (strandEquiv _ s) =
      if g.Touches s₀ s then [] else [s.over] := by
  have h1 : (graphMap g.toWalkMap).subdivision.source (strandEquiv _ s) =
      (graphMap g.toWalkMap).subdivision.source (strandEquiv _ s₀) ↔ s₀.SameVertex s := by
    rw [eq_comm, source_strandEquiv_eq_iff]
  have h2 : (graphMap g.toWalkMap).subdivision.target (strandEquiv _ s) =
      (graphMap g.toWalkMap).subdivision.source (strandEquiv _ s₀) ↔
        s₀.SameVertex (g.strandRev s) := by
    rw [← Graph.source_reverse, reverse_strandEquiv_eq_iff.2 ((g.isRev_iff s _).2 rfl), eq_comm,
      source_strandEquiv_eq_iff]
  simp only [GraphMap.slideVertex, h1, h2, FatMap.Touches]
  by_cases h3 : s₀.SameVertex s <;> by_cases h4 : s₀.SameVertex (g.strandRev s) <;>
    simp [h3, h4, GraphMap.strandMap, over_strandEquiv]

/-- **Slides agree.**  The slide of the proofs for a bundle of `g`, read after a map `q` into the
source of `g`, is composed of three maps: of `q`, of the map that cuts the edges into the strands of
`g`, and of the map that takes each strand to the dart under it, in which the image of the vertex of
the bundle has been slid along `h` in the official sense. -/
theorem graphMap_slide (hB : g.IsBundle h s₀) (q : FatMap K G)
    (hq : ∀ z, ∃ d ∈ q.word z, g.keptImage s₀ d ≠ []) :
    graphMap (hB.slide q hq).toWalkMap =
      ((GraphMap.slideVertex _ _ h (slideVertex_condition hB)).comp
        ((graphMap g.toWalkMap).cutMap g.word_ne_nil)).comp (graphMap q.toWalkMap) := by
  classical
  set f := ((GraphMap.slideVertex _ _ h (slideVertex_condition hB)).comp
    ((graphMap g.toWalkMap).cutMap g.word_ne_nil)).comp (graphMap q.toWalkMap)
  have h1 : ∀ z, (hB.slide q hq).word z = f.onEdge z := fun z => by
    rw [hB.slide_word]
    refine List.flatMap_congr fun d _ => ?_
    have h2 : (graphMap g.toWalkMap).strands d = (g.splitWord d).map (strandEquiv g.toWalkMap) := by
      rw [FatMap.splitWord, List.map_ofFn]
      rfl
    change _ = ((graphMap g.toWalkMap).strands d).flatMap _
    rw [h2, List.flatMap_map, FatMap.keptImage, show g.split.word d = g.splitWord d from rfl]
    induction g.splitWord d with
    | nil => rfl
    | cons s l ih =>
      rw [List.flatMap_cons, onEdge_slideVertex_strandEquiv hB, ← ih]
      by_cases hs : g.Touches s₀ s <;> simp [hs]
  refine GraphMap.ext (funext fun v => ?_) (funext h1)
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
  have h3 := List.length_pos_iff.2 ((hB.slide q hq).word_ne_nil d)
  have h4 := (graphMap (hB.slide q hq).toWalkMap).isEdgePath_onEdge d
  have h5 := f.isEdgePath_onEdge d
  rw [← h1] at h5
  rw [← source_graph]
  exact (h4.source_getElem_zero h3).symm.trans (h5.source_getElem_zero h3)

end Published2.Links.FatGraphMap
