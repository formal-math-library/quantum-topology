/-
Triangulations of a double: the proofs and the official double of a complex.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.DoubleTorsion
import Canon.Published2.SpaceDouble

/-!
# Triangulations of a double

In the proofs two numberings of the vertices make a triangulation of the double of a space along a
subspace from a triangulation of the space. This means that the triangulation of the double has the
official double of the complex as its complex, along the vertices in the subspace, and that the
subspace contains the simplices between these vertices.

## Main results

* `Published2.Links.SpaceDouble.doubleHomeomorph`: the doubles of the spaces agree.
* `Published2.Links.SpaceDouble.isDoubleTriangulation_iff`: the doubles of the complexes agree, for
  all triangulations of a space and of its double and all numberings.
-/

open Set SpineCalculus

noncomputable section

namespace Published2.Links.SpaceDouble

variable {X : Type*} [TopologicalSpace X]

/-- **The double of a space.**  The double of the proofs is the official double. -/
def doubleHomeomorph (B : Set X) : SpaceDouble B ≃ₜ Double B where
  toFun := Quot.lift (fun p => Quotient.mk _ p) fun _ _ ⟨_, hx, hp, hq⟩ =>
    Quotient.sound (.inr (by rw [hp, hq]; exact ⟨rfl, hx⟩))
  invFun := Quotient.lift (fun p => Quot.mk _ p) (by
    rintro (x | x) (y | y) (h | ⟨h : x = y, hx⟩)
    · exact congrArg _ h
    · exact congrArg _ (congrArg _ h)
    · exact congrArg _ h
    · exact Quot.sound ⟨x, hx, rfl, congrArg _ h.symm⟩
    · exact congrArg _ h
    · exact (Quot.sound ⟨x, hx, congrArg _ h.symm, rfl⟩).symm
    · exact congrArg _ h
    · exact congrArg _ (congrArg _ h))
  left_inv := by rintro ⟨p⟩; rfl
  right_inv := by rintro ⟨p⟩; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
  continuous_invFun := Continuous.quotient_lift continuous_quot_mk _

/-- The first copies of the space agree. -/
theorem doubleHomeomorph_inl (B : Set X) (x : X) :
    doubleHomeomorph B (SpaceDouble.inl B x) = Double.incl₁ B x := rfl

/-- The second copies of the space agree. -/
theorem doubleHomeomorph_inr (B : Set X) (x : X) :
    doubleHomeomorph B (SpaceDouble.inr B x) = Double.incl₂ B x := rfl

/-- The two copies of a point are equal exactly for the points of the subspace. -/
private theorem inl_eq_inr {B : Set X} {x y : X} :
    SpaceDouble.inl B x = SpaceDouble.inr B y ↔ x = y ∧ x ∈ B :=
  (doubleHomeomorph B).injective.eq_iff.symm.trans (Double.incl₁_eq_incl₂_iff B)

variable {B : Set X} {T : TriangulationB X} {D : TriangulationB (Double B)}
  {ι₁ ι₂ : Fin T.numVertices ↪o Fin D.numVertices}

open Classical in
/-- The images of the simplices of the double complex are those of the simplices of two copies. -/
private theorem map_complex_faces {V V' : Type*} [DecidableEq V']
    (K : PreAbstractSimplicialComplex V) (W : Set V) (e : SpaceDouble W → V') :
    ((SpaceDouble.complex K W).map e).faces =
      (fun s => s.image (e ∘ SpaceDouble.inl W)) '' K.faces ∪
        (fun s => s.image (e ∘ SpaceDouble.inr W)) '' K.faces := by
  have h (i : V → SpaceDouble W) : (fun s => s.image e) '' (K.map i).faces =
      (fun s => s.image (e ∘ i)) '' K.faces := by
    refine (image_image _ _ _).trans (image_congr fun s _ => ?_)
    exact Finset.image_image
  exact (image_union _ _ _).trans (congrArg₂ _ (h _) (h _))

/-- **Triangulations of a double.**  Two numberings of the vertices make a triangulation of the
double of a space from one of the space if and only if they are the two copies of the vertices in
the official double of the complex along the vertices in the subspace, which is the complex of the
triangulation of the double, and every simplex with its vertices in the subspace lies in it. -/
theorem isDoubleTriangulation_iff : IsDoubleTriangulation T D ι₁ ι₂ ↔
    (∃ e : SpaceDouble {v | T.vertex v ∈ B} ≃ Fin D.numVertices,
      e ∘ SpaceDouble.inl _ = ι₁ ∧ e ∘ SpaceDouble.inr _ = ι₂ ∧
        (SpaceDouble.complex T.complex.toPreAbstractSimplicialComplex _).map e =
          D.complex.toPreAbstractSimplicialComplex) ∧
      ∀ s ∈ T.faces, (∀ v ∈ s, T.vertex v ∈ B) → T.carrier s ⊆ B := by
  have hmap (ι : Fin T.numVertices ↪o Fin D.numVertices) :
      (fun s : Finset (Fin T.numVertices) => s.image ι) = fun s => s.map ι.toEmbedding :=
    funext fun s => (Finset.map_eq_image _ _).symm
  constructor
  · intro h
    refine ⟨⟨.ofBijective (Quot.lift (Sum.elim ι₁ ι₂) fun _ _ ⟨v, hv, hp, hq⟩ => by
      rw [hp, hq]; exact (h.eq_iff v v).2 ⟨rfl, hv⟩) ⟨?_, ?_⟩, rfl, rfl, ?_⟩, h.full⟩
    · rintro ⟨v | v⟩ ⟨w | w⟩ (hvw : _ = _)
      · exact congrArg (SpaceDouble.inl _) (ι₁.injective hvw)
      · exact inl_eq_inr.2 ((h.eq_iff v w).1 hvw)
      · exact (inl_eq_inr.2 ((h.eq_iff w v).1 hvw.symm)).symm
      · exact congrArg (SpaceDouble.inr _) (ι₂.injective hvw)
    · intro v
      have hv := D.singleton_mem v
      rw [h.faces_eq] at hv
      rcases hv with ⟨s, -, hs⟩ | ⟨s, -, hs⟩
      · obtain ⟨w, -, hw⟩ := Finset.mem_map.1 (hs ▸ Finset.mem_singleton_self v)
        exact ⟨SpaceDouble.inl _ w, hw⟩
      · obtain ⟨w, -, hw⟩ := Finset.mem_map.1 (hs ▸ Finset.mem_singleton_self v)
        exact ⟨SpaceDouble.inr _ w, hw⟩
    · refine PreAbstractSimplicialComplex.ext ((map_complex_faces _ _ _).trans ?_)
      exact (congrArg₂ (fun f g => f '' T.faces ∪ g '' T.faces) (hmap ι₁) (hmap ι₂)).trans
        h.faces_eq.symm
  · rintro ⟨⟨e, h₁, h₂, he⟩, hf⟩
    refine ⟨fun v w => ?_, ?_, hf⟩
    · rw [← h₁, ← h₂]
      exact e.injective.eq_iff.trans inl_eq_inr
    · rw [← hmap, ← hmap, ← h₁, ← h₂]
      exact (congrArg PreAbstractSimplicialComplex.faces he).symm.trans (map_complex_faces _ _ _)

end Published2.Links.SpaceDouble
