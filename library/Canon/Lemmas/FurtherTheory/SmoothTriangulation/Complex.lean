/-
Triangulations from homeomorphisms of polyhedra.
-/
import Canon.Lemmas.Triangulation.SimplicialComplexLink

/-!
# Triangulations from homeomorphisms of polyhedra

A homeomorphism of the polyhedron of a finite geometric simplicial complex with a space gives a
triangulation of the space whose homeomorphism is the given one after the map that takes
barycentric coordinates to points.

## Main results

* `FurtherTheory.SmoothTriangulation.exists_triangulation_of_complex`: the triangulation, with its
  simplices.
* `FurtherTheory.SmoothTriangulation.exists_triangulation_of_space`: the triangulation alone.
-/

open Set AbstractSimplicialComplex

namespace FurtherTheory.SmoothTriangulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- A homeomorphism `e` of the polyhedron of a finite complex `C` with a space `X` triangulates
`X`: there are points `p i`, the vertices of `C`, such that the homeomorphism of the triangulation
takes barycentric coordinates to the image under `e` of the combination of the points, and the
vertices of each simplex form a face of `C`. -/
theorem exists_triangulation_of_complex (C : Geometry.SimplicialComplex ℝ E) (hC : C.faces.Finite)
    {X : Type*} [TopologicalSpace X] (e : C.space ≃ₜ X) :
    ∃ (T : TriangulationB X) (p : Fin T.numVertices → E),
      (∀ s ∈ T.faces, AffineIndependent ℝ fun i : s => p i) ∧
      (∀ s ∈ T.faces, ∃ t ∈ C.faces, p '' s = (t : Set E)) ∧
      ∀ y : T.complex.stdRealization,
        ∃ hy : Fintype.linearCombination ℝ p (y : Fin T.numVertices → ℝ) ∈ C.space,
          T.toHomeomorph y = e ⟨_, hy⟩ := by
  classical
  let V : Finset E := hC.toFinset.biUnion (id : Finset E → Finset E)
  have hV : ∀ s ∈ C.faces, s ⊆ V := fun s hs =>
    Finset.subset_biUnion_of_mem (id : Finset E → Finset E) (hC.mem_toFinset.2 hs)
  let emb : Fin V.card ↪ E := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hvert : ∀ i, {emb i} ∈ C.faces := fun i => by
    obtain ⟨s, hs, hi⟩ := Finset.mem_biUnion.1 (V.equivFin.symm i).2
    exact C.down_closed (hC.mem_toFinset.1 hs) (Finset.singleton_subset_iff.2 hi)
      (Finset.singleton_nonempty _)
  let K : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map emb ∈ C.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (C.nonempty_of_mem_faces hs), fun t hts ht =>
          C.down_closed hs (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
      singleton_mem := fun i => by
        change ({i} : Finset (Fin V.card)).map emb ∈ C.faces
        rw [Finset.map_singleton]
        exact hvert i }
  have hcoe : ∀ s : Finset (Fin V.card),
      emb '' (s : Set (Fin V.card)) = ((s.map emb : Finset E) : Set E) := fun s => by
    rw [Finset.coe_map]
  have hind : ∀ s ∈ K.faces, AffineIndependent ℝ fun i : s => emb i := fun s hs =>
    (C.indep hs).comp_embedding
      ⟨fun i : s => (⟨emb i, Finset.mem_map_of_mem emb i.2⟩ : ↥(s.map emb)),
        fun a b hab => Subtype.ext (emb.injective (congrArg (fun z : ↥(s.map emb) => (z : E)) hab))⟩
  have hmem : ∀ {s : Finset (Fin V.card)} {y : Fin V.card → ℝ}, y ∈ closedFace s →
      Fintype.linearCombination ℝ emb y ∈ convexHull ℝ ((s.map emb : Finset E) : Set E) :=
    fun {s y} hy => by
      rw [← hcoe, ← TriangulationB.linearCombination_image_closedFace]
      exact mem_image_of_mem _ hy
  have hinj : InjOn (Fintype.linearCombination ℝ emb) K.stdRealization := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hz := C.inter_subset_convexHull hs ht ⟨hmem hxs, hxy ▸ hmem hyt⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, ← hcoe,
      ← TriangulationB.linearCombination_image_closedFace] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hxw : x = w := TriangulationB.injOn_linearCombination_closedFace _ s (hind s hs) hxs
      (closedFace_mono Finset.inter_subset_left hw) hwz.symm
    have hyw : y = w := TriangulationB.injOn_linearCombination_closedFace _ t (hind t ht) hyt
      (closedFace_mono Finset.inter_subset_right hw) (hxy ▸ hwz.symm)
    rw [hxw, hyw]
  have hmaps : ∀ y : K.stdRealization, Fintype.linearCombination ℝ emb (y : _ → ℝ) ∈ C.space :=
    fun y => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
      exact C.convexHull_subset_space hs (hmem hys)
  have hsurj : ∀ x ∈ C.space, ∃ y : K.stdRealization,
      Fintype.linearCombination ℝ emb (y : _ → ℝ) = x := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    let s : Finset (Fin V.card) := Finset.univ.filter fun i => emb i ∈ t
    have hs : s.map emb = t := by
      ext z
      simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨V.equivFin ⟨z, hV t ht hz⟩, ?_⟩⟩
      simp [emb, hz]
    rw [← hs, ← hcoe, ← TriangulationB.linearCombination_image_closedFace] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    exact ⟨⟨y, mem_iUnion₂.2 ⟨s, show s.map emb ∈ C.faces from hs.symm ▸ ht, hy⟩⟩, hyx⟩
  let f : K.stdRealization ≃ C.space := Equiv.ofBijective (fun y => ⟨_, hmaps y⟩)
    ⟨fun y y' h => Subtype.ext (hinj y.2 y'.2 (congrArg Subtype.val h)), fun x =>
      (hsurj x x.2).imp fun y hy => Subtype.ext hy⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have : CompactSpace K.stdRealization := isCompact_iff_compactSpace.1 (isCompact_realization K)
  exact ⟨TriangulationB.ofHomeomorph K ((hf.homeoOfEquivCompactToT2).trans e), emb, hind,
    fun s hs => ⟨_, hs, hcoe s⟩, fun y => ⟨hmaps y, rfl⟩⟩

/-- A homeomorphism `e` of the polyhedron of a finite complex `C` with a space `X` triangulates
`X`: there are points `p i`, the vertices of `C`, such that the homeomorphism of the triangulation
takes barycentric coordinates to the image under `e` of the combination of the points. -/
theorem exists_triangulation_of_space (C : Geometry.SimplicialComplex ℝ E) (hC : C.faces.Finite)
    {X : Type*} [TopologicalSpace X] (e : C.space ≃ₜ X) :
    ∃ (T : TriangulationB X) (p : Fin T.numVertices → E),
      (∀ s ∈ T.faces, AffineIndependent ℝ fun i : s => p i) ∧
      ∀ y : T.complex.stdRealization,
        ∃ hy : Fintype.linearCombination ℝ p (y : Fin T.numVertices → ℝ) ∈ C.space,
          T.toHomeomorph y = e ⟨_, hy⟩ :=
  have ⟨T, p, hp, _, hT⟩ := exists_triangulation_of_complex C hC e
  ⟨T, p, hp, hT⟩

end FurtherTheory.SmoothTriangulation
