/-
The boundary of an ideal polyhedron outside two of its shaded faces.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Edges
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Medial

/-!
# The boundary outside two shaded faces

Two shaded faces and the ideal vertices are taken out of the boundary of an ideal polyhedron.  Every
point of the rest is joined to a white face.  The two white faces at an ideal vertex of a third
shaded face are joined through this third face.

## Main definitions

* `FurtherNotions.SpanningDiscs.outside`: the rest of the boundary.

## Main results

* `FurtherNotions.SpanningDiscs.exists_openFace_subset`: its points are joined to white faces.
* `FurtherNotions.SpanningDiscs.exists_union_subset`: white faces are joined through shaded ones.
-/

open FurtherTheory FurtherTheory.MapSurface Set

namespace FurtherNotions.SpanningDiscs

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace)

/-- The boundary of the polyhedron outside two shaded faces, without the ideal vertices. -/
def outside (F G : ShadedFace) : Set (Surface (medialMap Q)) :=
  (range (vertex (medialMap Q)) ∪
    (openFace (medialMap Q) (.inr F) ∪ openFace (medialMap Q) (.inr G)))ᶜ

variable {Q} {F G : ShadedFace}

/-- The other open faces are outside. -/
theorem openFace_subset_outside {A : WhiteFace ⊕ ShadedFace} (hF : A ≠ .inr F) (hG : A ≠ .inr G) :
    openFace (medialMap Q) A ⊆ outside Q F G := by
  rintro b hb (⟨v, rfl⟩ | h | h)
  exacts [vertex_notMem_openFace _ _ _ hb, disjoint_left.1 (disjoint_openFace _ hF) hb h,
    disjoint_left.1 (disjoint_openFace _ hG) hb h]

/-- An open face stays connected with a point of its closure. -/
theorem isPreconnected_insert {A : WhiteFace ⊕ ShadedFace} {b : Surface (medialMap Q)}
    (hb : b ∈ closure (openFace (medialMap Q) A)) :
    IsPreconnected (insert b (openFace (medialMap Q) A)) :=
  (isConnected_openFace _ A).isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset hb subset_closure)

/-- A third shaded face is joined to the white faces beside it. -/
theorem exists_inr_union_inl_subset {d : IdealEdge} (hF : Q.vert d ≠ F) (hG : Q.vert d ≠ G) :
    ∃ T ⊆ outside Q F G, IsPreconnected T ∧ openFace (medialMap Q) (.inr (Q.vert d)) ⊆ T ∧
      openFace (medialMap Q) (.inl (Q.face d)) ⊆ T := by
  -- a point inside the ideal edge between them
  obtain ⟨x, h0, h1, h2⟩ : ∃ x : stdSimplex ℝ (Fin 3), x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ x 2 = 0 :=
    ⟨⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> simp,
      by rw [Fin.sum_univ_three]; exact (add_zero _).trans (add_halves 1)⟩, rfl, rfl, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, point (medialMap Q) (d, false) x = b := ⟨_, rfl⟩
  have hE : b ∈ closedEdge (medialMap Q) (d, false) := ⟨x, h2, hb⟩
  have hout : b ∈ outside Q F G := by
    rintro (⟨v, rfl⟩ | h | h)
    · rcases point_eq_vertex_iff.1 hb with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    exacts [disjoint_left.1 (disjoint_closedEdge _ _ _) hE h,
      disjoint_left.1 (disjoint_closedEdge _ _ _) hE h]
  have h₁ : b ∈ closure (openFace (medialMap Q) (.inr (Q.vert d))) :=
    closedEdge_subset_closure _ _ hE
  have h₂ : b ∈ closure (openFace (medialMap Q) (.inl (Q.face d))) := by
    rw [← closedEdge_flip] at hE
    exact closedEdge_subset_closure _ _ hE
  exact ⟨_, union_subset
    (insert_subset hout (openFace_subset_outside (Sum.inr_injective.ne hF)
      (Sum.inr_injective.ne hG)))
    (insert_subset hout (openFace_subset_outside Sum.inl_ne_inr Sum.inl_ne_inr)),
    (isPreconnected_insert h₁).union b (mem_insert _ _) (mem_insert _ _) (isPreconnected_insert h₂),
    (subset_insert _ _).trans subset_union_left, (subset_insert _ _).trans subset_union_right⟩

/-- **Every point outside is joined to a white face.** -/
theorem exists_openFace_subset {b : Surface (medialMap Q)} (hb : b ∈ outside Q F G) :
    ∃ W, ∃ T ⊆ outside Q F G, IsPreconnected T ∧ b ∈ T ∧
      openFace (medialMap Q) (.inl W) ⊆ T := by
  by_cases h : b ∈ ⋃ X, openFace (medialMap Q) (.inr X)
  · -- in a third shaded face
    obtain ⟨X, hX⟩ := mem_iUnion.1 h
    obtain ⟨d, rfl⟩ := Q.vert_surjective X
    obtain ⟨T, hT, hTc, hd, hd'⟩ := exists_inr_union_inl_subset (F := F) (G := G)
      (fun h => hb (Or.inr (Or.inl (h ▸ hX)))) fun h => hb (Or.inr (Or.inr (h ▸ hX)))
    exact ⟨_, T, hT, hTc, hd hX, hd'⟩
  · have : Finite WhiteFace := .of_surjective _ Q.face_surjective
    have hW := mem_closure_whitePart h
    rw [whitePart, closure_iUnion_of_finite] at hW
    obtain ⟨W, hW⟩ := mem_iUnion.1 hW
    exact ⟨W, _, insert_subset hb (openFace_subset_outside Sum.inl_ne_inr Sum.inl_ne_inr),
      isPreconnected_insert hW, mem_insert _ _, subset_insert _ _⟩

/-- **The two white faces at an ideal vertex** of a third shaded face are joined. -/
theorem exists_union_subset {d : IdealEdge} (hF : Q.vert d ≠ F) (hG : Q.vert d ≠ G) :
    ∃ T ⊆ outside Q F G, IsPreconnected T ∧ openFace (medialMap Q) (.inl (Q.face d)) ⊆ T ∧
      openFace (medialMap Q) (.inl (Q.face (Q.flip d))) ⊆ T := by
  have hv : Q.vert (Q.rot⁻¹ d) = Q.vert d := (Q.vert_eq_iff _ _).2 ⟨1, by simp⟩
  have hf : Q.face (Q.rot⁻¹ d) = Q.face (Q.flip d) :=
    ((Q.face_eq_iff _ _).2 ⟨1, by simp [Q.flip_flip]⟩).symm
  obtain ⟨T, hT, hTc, hd, hd'⟩ := exists_inr_union_inl_subset hF hG
  obtain ⟨T', hT', hTc', he, he'⟩ := exists_inr_union_inl_subset (hv.trans_ne hF) (hv.trans_ne hG)
  rw [hv] at he
  rw [hf] at he'
  obtain ⟨b, hb⟩ := (isConnected_openFace (medialMap Q) (.inr (Q.vert d))).nonempty
  exact ⟨T ∪ T', union_subset hT hT', hTc.union b (hd hb) (he hb) hTc',
    hd'.trans subset_union_left, he'.trans subset_union_right⟩

end FurtherNotions.SpanningDiscs
