/-
Nice pairs of curve families of the Floer proofs and the official nice diagrams.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Nice pairs of curve families

The proofs about Heegaard Floer homology work with two crossing families of curves on an abstract
surface, `FloerAnalysis.Cells.CurvePair`, and call such a pair nice for a set of points when every
region without one of them is a bigon or a square.  The official notion
`Manifold3.IsNiceDiagram` speaks of a surface in a space.  The two agree for every pair, also when
the surface is embedded in a space.

## Main statements

* `Published2.Links.NicePair.isNice_iff`: the pair on its own surface.
* `Published2.Links.NicePair.isNice_iff_of_isEmbedding`: the pair on an embedded surface.
-/

open Set Topology Function HeegaardFloer Manifold3

namespace Published2.Links.NicePair

section Embedding

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M}

/-- The chart of a surface that corresponds to a chart of its image under an embedding. -/
noncomputable def preimageChart (hf : IsEmbedding f) {S : Set X}
    (c : OpenPartialHomeomorph (f '' S) ℂ) : OpenPartialHomeomorph S ℂ :=
  (hf.homeomorphImage S).transOpenPartialHomeomorph c

/-- The embedding carries the inverse of the corresponding chart to the inverse of the chart. -/
theorem apply_preimageChart_symm (hf : IsEmbedding f) {S : Set X}
    (c : OpenPartialHomeomorph (f '' S) ℂ) (z : ℂ) :
    f ((preimageChart hf c).symm z : S) = (c.symm z : ↥(f '' S)) :=
  congrArg Subtype.val ((hf.homeomorphImage S).apply_symm_apply (c.symm z))

/-- The embedding carries the quarters of the corresponding chart to those of the chart. -/
theorem image_cornerSet_preimageChart (hf : IsEmbedding f) {S : Set X}
    (c : OpenPartialHomeomorph (f '' S) ℂ) (j : ZMod 4) :
    f '' cornerSet (preimageChart hf c) j = cornerSet c j := by
  unfold cornerSet
  rw [image_image]
  exact image_congr fun z _ => apply_preimageChart_symm hf c z

/-- A region of the surface is a polygon with `n` corners exactly when its image under an embedding
is one of the image surface. -/
theorem isPolygonRegion_image_iff (hf : IsEmbedding f) {S A B R : Set X} {n : ℕ} :
    IsPolygonRegion (f '' S) (f '' A) (f '' B) n (f '' R) ↔ IsPolygonRegion S A B n R := by
  refine ⟨?_, fun h => h.image hf⟩
  rintro ⟨⟨y', hy', hR⟩, ⟨e⟩, c, hc, hn⟩
  rw [← image_sdiff_union hf.injective] at hy' hR
  obtain ⟨y, hy, rfl⟩ := hy'
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl,
    hf.injective.image_injective.eq_iff] at hR
  let P : ↥(A ∩ B) ≃ ↥(f '' A ∩ f '' B) :=
    (Equiv.Set.image f (A ∩ B) hf.injective).trans
      (Equiv.setCongr (image_inter hf.injective))
  refine ⟨⟨y, hy, hR⟩, ⟨(hf.homeomorphImage R).trans e⟩, fun p => preimageChart hf (c (P p)),
    fun p => ⟨(hc (P p)).1, hf.injective ?_, fun z hz => ?_⟩, ?_⟩
  · exact (apply_preimageChart_symm hf _ 0).trans (hc (P p)).2.1
  · rw [← hf.injective.mem_set_image, ← hf.injective.mem_set_image (s := B),
      apply_preimageChart_symm hf]
    exact (hc (P p)).2.2 z hz
  · rw [← hn, ← encard_preimage_of_bijective (P.prodCongr (Equiv.refl (ZMod 4))).bijective]
    congr 1
    ext d
    rw [mem_ofPred_eq, ← image_subset_image_iff hf.injective, image_cornerSet_preimageChart]
    rfl

/-- Two families of circles on a surface form a nice diagram exactly when their images under an
embedding do so on the image surface. -/
theorem isNiceDiagram_image_iff (hf : IsEmbedding f) {n : ℕ} {S b : Set X}
    {α β : Fin n → Circle → X} :
    IsNiceDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) ↔
      IsNiceDiagram S α β b := by
  refine ⟨fun h y hy hd => ?_, fun h => h.image hf⟩
  have h' := h (f y)
  rw [circleSet_comp, circleSet_comp, ← image_sdiff_union hf.injective,
    ← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl] at h'
  exact (h' (mem_image_of_mem f hy) ((disjoint_image_iff hf.injective).2 hd)).imp
    (isPolygonRegion_image_iff hf).1 (isPolygonRegion_image_iff hf).1

end Embedding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A pair of curve families is nice for a set `W` of points exactly when its curves form an
official nice diagram on the surface of the pair, with the basepoints `W`. -/
theorem isNice_iff (P : _root_.FloerAnalysis.Cells.CurvePair S d) (W : Set S) :
    P.IsNice W ↔ IsNiceDiagram univ (P.curve false) (P.curve true) W :=
  Iff.rfl

/-- **Nice pairs are nice diagrams.**  Let the surface of a pair of curve families be embedded in a
space by `ι`, as a Heegaard surface is in its three-manifold.  The pair is nice for a set `W` of
points exactly when its curves form an official nice diagram on the embedded surface, with the
basepoints `ι '' W`. -/
theorem isNice_iff_of_isEmbedding {M : Type*} [TopologicalSpace M] {ι : S → M} (hι : IsEmbedding ι)
    (P : _root_.FloerAnalysis.Cells.CurvePair S d) (W : Set S) :
    P.IsNice W ↔ IsNiceDiagram (range ι) (fun i => ι ∘ P.curve false i)
      (fun i => ι ∘ P.curve true i) (ι '' W) := by
  rw [isNice_iff, ← isNiceDiagram_image_iff hι, image_univ]

end Published2.Links.NicePair
