/-
Cell codes of pointed Heegaard diagrams carried along an embedding.
-/
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Cell codes carried along an embedding

A cell code is read off two families of circles on a surface with a basepoint.  An embedding `f`
of the ambient space into another space carries the surface `S` to `f '' S`, the circles to their
composites with `f` and the basepoint `w` to `f w`; the image diagram has the same crossing
points, arcs, corners and regions, so it has the same codes.

## Main results

* `HeegaardFloer.region_image`: the region of the image of a point is the image of its region.
* `HeegaardFloer.IsCellCode.image`: a code of a diagram is a code of its image.
-/

open Set Topology

namespace HeegaardFloer

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M} {m g : ℕ}

/-- An embedding carries the region of a point onto the region of the image point in the image
surface without the image circles. -/
theorem region_image (hf : IsEmbedding f) (S C : Set X) (y : X) :
    region (f '' S) (f '' C) (f y) = f '' region S C y := by
  unfold region
  rw [← image_sdiff hf.injective]
  exact (BordismB.image_connectedComponentIn_of_isEmbedding hf rfl y).symm

/-- A code read off a pointed diagram is a code of the image of the diagram under an embedding
of the ambient space, with the image charts. -/
theorem IsCellCode.image (hf : IsEmbedding f) {S : Set X} {a b : Fin g × Circle → X} {w : X}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (h : IsCellCode S a b w edge circ P) :
    IsCellCode (f '' S) (f ∘ a) (f ∘ b) (f w) edge circ P := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, hcirc, hchart, hcoh, hedge, ⟨hw, hP⟩, hdisc, hcorner⟩ := h
  have hra : range (f ∘ a) = f '' range a := range_comp f a
  have hrb : range (f ∘ b) = f '' range b := range_comp f b
  have hsd : f '' S \ (range (f ∘ a) ∪ range (f ∘ b)) = f '' (S \ (range a ∪ range b)) := by
    rw [hra, hrb, ← image_union, image_sdiff hf.injective]
  have hreg : ∀ y, region (f '' S) (range (f ∘ a) ∪ range (f ∘ b)) (f y) =
      f '' region S (range a ∪ range b) y := by
    intro y
    rw [hra, hrb, ← image_union]
    exact region_image hf S _ y
  refine ⟨f ∘ pt, fun p => Manifold3.imageChart hf (c p), ⟨hf.injective.comp hinj, fun y => ?_⟩,
    fun p => ?_, fun p => ?_, fun p q => ?_, fun d => ?_, ⟨?_, fun d => ?_⟩, fun d hd => ?_,
    fun y hy hwy => ?_⟩
  · rw [range_comp, hra, hrb]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem f ((hpt x).1 hx).1, mem_image_of_mem f ((hpt x).1 hx).2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      rw [hf.injective.mem_set_image] at hb
      exact mem_image_of_mem f ((hpt x).2 ⟨hx, hb⟩)
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hcirc p
    exact ⟨⟨u, congrArg f hu⟩, ⟨v, congrArg f hv⟩⟩
  · obtain ⟨ht, h0, hz⟩ := hchart p
    refine ⟨ht, ?_, fun z hz' => ?_⟩
    · rw [Manifold3.imageChart_symm_apply]
      exact congrArg f h0
    · rw [Manifold3.imageChart_symm_apply, hra, hrb, hf.injective.mem_set_image,
        hf.injective.mem_set_image]
      exact hz z hz'
  · obtain ⟨k, hk, hmem, hends⟩ := hcoh p q
    refine ⟨fun t z => f (k t z), hf.continuous.comp_continuousOn hk,
      fun t ht => ⟨hf.injective.comp_injOn (hmem t ht).1,
        fun z hz => mem_image_of_mem f ((hmem t ht).2 hz)⟩, fun z hz => ?_⟩
    rw [Manifold3.imageChart_symm_apply, Manifold3.imageChart_symm_apply]
    exact ⟨congrArg f (hends z hz).1, congrArg f (hends z hz).2⟩
  · obtain ⟨he1, he2, k, hcont, h00, h10, harc, ⟨ε, hε, hstart⟩, ⟨δ, hδ, hend⟩, hside⟩ := hedge d
    refine ⟨he1, he2, fun t s => f (k t s), hf.continuous.comp_continuousOn hcont,
      congrArg f h00, congrArg f h10, fun t ht => ⟨?_, ?_⟩, ⟨ε, hε, fun t ht => ?_⟩,
      ⟨δ, hδ, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · rw [hra, hrb, ← image_union]
      exact mem_image_of_mem f (harc t ht).1
    · rw [range_comp, hf.injective.mem_set_image]
      exact (harc t ht).2
    · obtain ⟨r, hr, e⟩ := hstart t ht
      exact ⟨r, hr, by rw [Manifold3.imageChart_symm_apply]; exact congrArg f e⟩
    · obtain ⟨r, hr, e⟩ := hend t ht
      exact ⟨r, hr, by rw [Manifold3.imageChart_symm_apply]; exact congrArg f e⟩
    · rw [Manifold3.cornerSet_imageChart]
      exact mem_image_of_mem f (hside s hs).1
    · rw [Manifold3.cornerSet_imageChart]
      exact mem_image_of_mem f (hside s hs).2.1
    · rw [hsd]
      exact mem_image_of_mem f ((hside s hs).2.2 t ht)
  · rw [hsd]
    exact mem_image_of_mem f hw
  · rw [Manifold3.cornerSet_imageChart, hreg, image_subset_image_iff hf.injective]
    exact hP d
  · obtain ⟨y, hy, ⟨e⟩⟩ := hdisc d hd
    refine ⟨f y, ?_, ⟨?_⟩⟩
    · rw [Manifold3.cornerSet_imageChart, hreg, image_subset_image_iff hf.injective]
      exact hy
    · rw [hreg]
      exact (hf.homeomorphImage _).symm.trans e
  · rw [hsd] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hreg, hf.injective.mem_set_image] at hwy
    obtain ⟨d, hd⟩ := hcorner x hx hwy
    refine ⟨d, ?_⟩
    rw [Manifold3.cornerSet_imageChart, hreg, image_subset_image_iff hf.injective]
    exact hd

end HeegaardFloer
