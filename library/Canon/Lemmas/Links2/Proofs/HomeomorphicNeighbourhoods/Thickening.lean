/-
Thickenings of gluings as homeomorphic neighbourhoods.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingThickening
import Canon.Published2.HomeomorphicNeighbourhoods

/-!
# Thickenings of gluings as homeomorphic neighbourhoods

The proofs say that a gluing of tetrahedra thickens a spine of a complex when a compact
neighbourhood of its dual spine is embedded in the complex as a neighbourhood of the spine.  For
finitely many tetrahedra this says that the dual spine and the spine have homeomorphic
neighbourhoods in the glued space and in the complex.

## Main results

* `Published2.Links.HomeomorphicNeighbourhoods.isThickening_iff`: a map and a compact set are a
  thickening exactly when the map embeds the set in the complex and is, near the dual spine, a
  homeomorphism between neighbourhoods of the two spines.
* `Published2.Links.HomeomorphicNeighbourhoods.exists_isThickening_iff`: a thickening exists exactly
  when the two spines have homeomorphic neighbourhoods.
-/

namespace Published2.Links.HomeomorphicNeighbourhoods

open Canon.GluingSpines Geometry Published2.HomeomorphicNeighbourhoods Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Type}
  {K : TetrahedralGluing σ} {M : SimplicialComplex ℝ E} {Q : Set E}

/-- The map of a thickening is, near the dual spine, a homeomorphism between neighbourhoods of the
dual spine and the spine. -/
theorem exists_openPartialHomeomorph [Nonempty σ] {f : K.space → E} {N : Set K.space}
    (h : IsThickening M Q f N) :
    ∃ e : OpenPartialHomeomorph K.space M.space, (K.spineSet ⊆ e.source ∧
      e '' K.spineSet = (↑) ⁻¹' Q) ∧ e.source ⊆ N ∧ ∀ x ∈ e.source, (e x : E) = f x := by
  have := isCompact_iff_compactSpace.1 h.isCompact
  -- the embedding of the compact neighbourhood
  let g : N → M.space := fun x => ⟨f x, h.mapsTo x.2⟩
  have hgc : Continuous g := h.continuousOn.domRestrict.subtype_mk _
  have hg : IsClosedEmbedding g := .of_continuous_injective_isClosedMap hgc
    (fun x y hxy => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val hxy))) hgc.isClosedMap
  -- the open part of it that goes into the interior of the image
  let S := interior (range g)
  let O : TopologicalSpace.Opens K.space := ⟨interior ((↑) '' (g ⁻¹' S)), isOpen_interior⟩
  have hON : (O : Set K.space) ⊆ N := fun x hx => by
    obtain ⟨y, -, rfl⟩ := interior_subset hx
    exact y.2
  have hO : K.spineSet ⊆ O := fun d hd => by
    have hdN := h.spineSet_subset hd
    have hQ : f d ∈ Q := h.image_spineSet ▸ mem_image_of_mem f hd
    refine mem_interior_iff_mem_nhds.2 ?_
    rw [← map_nhds_subtype_coe_eq_nhds (interior_subset hdN) (mem_interior_iff_mem_nhds.1 hdN)]
    refine Filter.image_mem_map (hgc.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 ?_)))
    rw [mem_nhds_subtype_iff_nhdsWithin]
    refine Filter.mem_of_superset (h.image_mem_nhdsWithin _ hQ) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g ⟨x, hx⟩, mem_range_self _, rfl⟩
  obtain ⟨d, hd⟩ := nonempty_spineSet K
  have : Nonempty O := ⟨⟨d, hO hd⟩⟩
  have hgO : IsOpenEmbedding (g ∘ inclusion hON) := by
    refine ⟨hg.isEmbedding.comp (.inclusion hON), ?_⟩
    obtain ⟨W, hW, hWO⟩ := hg.isInducing.isOpen_iff.1 (O.isOpen.preimage continuous_subtype_val)
    have h1 : range (g ∘ inclusion hON) = S ∩ W := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨z, hz, hzx⟩ := interior_subset x.2
        obtain rfl : z = inclusion hON x := Subtype.ext hzx
        exact ⟨hz, hWO.ge x.2⟩
      · rintro ⟨hy, hyW⟩
        obtain ⟨x, rfl⟩ := interior_subset hy
        exact ⟨⟨x, hWO.le hyW⟩, rfl⟩
    exact h1 ▸ isOpen_interior.inter hW
  let c := O.openPartialHomeomorphSubtypeCoe ‹_›
  have hs : (c.symm.trans (hgO.toOpenPartialHomeomorph _)).source = O := by simp [c]
  have h2 (x : K.space) (hx : x ∈ O) :
      ((c.symm.trans (hgO.toOpenPartialHomeomorph _) x : M.space) : E) = f x := by
    have h3 : c.symm x = ⟨x, hx⟩ := c.left_inv (x := ⟨x, hx⟩) (by simp [c])
    simp [h3, g]
  refine ⟨c.symm.trans (hgO.toOpenPartialHomeomorph _), ⟨hO.trans hs.ge, ?_⟩, hs.le.trans hON,
    fun x hx => h2 x (hs.le hx)⟩
  ext y
  rw [mem_preimage, ← h.image_spineSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h2 x (hO hx)).symm⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Subtype.ext ((h2 x (hO hx)).trans hxy)⟩

/-- A thickening gives homeomorphic neighbourhoods of the dual spine and the spine. -/
theorem haveHomeomorphicNhds_of_isThickening [Nonempty σ] {f : K.space → E} {N : Set K.space}
    (h : IsThickening M Q f N) :
    HaveHomeomorphicNhds K.spineSet ((↑) ⁻¹' Q : Set M.space) :=
  let ⟨e, he, _⟩ := exists_openPartialHomeomorph h
  ⟨e, he⟩

/-- **A map `f` and a set `N` are a thickening** of the subset `Q` of a complex exactly when `N` is
compact, `f` embeds `N` in the complex, and `f` is on an open part of `N` a homeomorphism `e`
between neighbourhoods of the dual spine and of `Q`, as the official notion has it. -/
theorem isThickening_iff [Nonempty σ] {f : K.space → E} {N : Set K.space} :
    IsThickening M Q f N ↔ IsCompact N ∧ IsEmbedding (N.domRestrict f) ∧ MapsTo f N M.space ∧
      Q ⊆ M.space ∧ ∃ e : OpenPartialHomeomorph K.space M.space, (K.spineSet ⊆ e.source ∧
        e '' K.spineSet = (↑) ⁻¹' Q) ∧ e.source ⊆ N ∧ ∀ x ∈ e.source, (e x : E) = f x := by
  constructor
  · intro h
    have := isCompact_iff_compactSpace.1 h.isCompact
    exact ⟨h.isCompact, (IsClosedEmbedding.of_continuous_injective_isClosedMap
      h.continuousOn.domRestrict h.injOn.injective
      h.continuousOn.domRestrict.isClosedMap).isEmbedding, h.mapsTo,
      h.image_spineSet ▸ (h.mapsTo.mono_left
        (h.spineSet_subset.trans interior_subset)).image_subset, exists_openPartialHomeomorph h⟩
  rintro ⟨hN, hf, hM, hQ, e, ⟨hs, hes⟩, heN, hef⟩
  have h1 : f '' K.spineSet = Q := by
    rw [← inter_eq_right.2 hQ, ← Subtype.image_preimage_coe, ← hes, image_image]
    exact image_congr fun x hx => (hef x (hs hx)).symm
  refine ⟨hN, hs.trans (interior_maximal heN e.open_source), continuousOn_iff_continuous_domRestrict.2
    hf.continuous, injOn_iff_injective.2 hf.injective, hM, h1, fun y hy => ?_⟩
  obtain ⟨d, hd, rfl⟩ := h1.superset hy
  rw [← hef d (hs hd), ← map_nhds_subtype_val]
  refine Filter.mem_of_superset
    (Filter.image_mem_map (e.open_target.mem_nhds (e.map_source (hs hd)))) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨e.symm z, heN (e.map_target hz), by rw [← hef _ (e.map_target hz), e.right_inv hz]⟩

/-- **Thickenings**: a gluing of finitely many tetrahedra has a thickening about a set in a complex
exactly when the dual spine of the gluing and the set have homeomorphic neighbourhoods in the glued
space and in the complex. -/
theorem exists_isThickening_iff [Finite σ] [Nonempty σ] :
    (∃ f N, IsThickening M Q f (N : Set K.space)) ↔
      Q ⊆ M.space ∧ HaveHomeomorphicNhds K.spineSet ((↑) ⁻¹' Q : Set M.space) := by
  refine ⟨fun ⟨f, N, h⟩ => ⟨?_, haveHomeomorphicNhds_of_isThickening h⟩, ?_⟩
  · exact h.image_spineSet ▸
      (h.mapsTo.mono_left (h.spineSet_subset.trans interior_subset)).image_subset
  rintro ⟨hQ, e, he, heQ⟩
  have := K.t2Space_space
  have := K.compactSpace_space
  have := K.compactSpace_spineSet
  obtain ⟨N, hN, hKN, hNe⟩ := exists_compact_between (isCompact_iff_compactSpace.2 ‹_›)
    e.open_source he
  have h1 : (fun x => (e x : E)) '' K.spineSet = Q := by
    rw [← image_image Subtype.val e, heQ, Subtype.image_preimage_coe, inter_eq_right.2 hQ]
  refine ⟨fun x => e x, N, hN, hKN, continuous_subtype_val.comp_continuousOn
    (e.continuousOn.mono hNe), fun x hx y hy h => e.injOn (hNe hx) (hNe hy) (Subtype.ext h),
    fun x _ => (e x).2, h1, fun y hy => ?_⟩
  obtain ⟨d, hd, rfl⟩ := h1.superset hy
  have h2 : e '' N ∈ 𝓝 (e d) := e.image_mem_nhds (he hd) (mem_interior_iff_mem_nhds.1 (hKN hd))
  rw [← image_image Subtype.val e, ← map_nhds_subtype_val]
  exact Filter.image_mem_map h2

end Published2.Links.HomeomorphicNeighbourhoods
