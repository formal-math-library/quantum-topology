import Canon.Lemmas.StateSum.Graded.Glue
import Canon.Published2.SimplicialGluing

/-!
# Gluing ordered simplicial complexes

The gluing rule for state sums is about a complex with ordered simplices that is the union of two
complexes along a third one of dimension at most two, `PreAbstractSimplicialComplex.IsGluing`.
Officially `Published2.SimplicialGluing.IsGluing` says that a complex is glued from two complexes
along a common subcomplex.  The gluing of the proofs is the official one together with the
conditions that the embeddings preserve the order and that the common subcomplex has no tetrahedra.
-/

open PreAbstractSimplicialComplex

namespace Published2.Links.StateSum

variable {U V₁ V₂ W : Type*} [LT U] [LT V₁] [LT V₂] [LT W] [DecidableEq U] [DecidableEq V₁]
  [DecidableEq V₂] [DecidableEq W] {L : PreAbstractSimplicialComplex U}
  {K₁ : PreAbstractSimplicialComplex V₁} {K₂ : PreAbstractSimplicialComplex V₂}
  {M : PreAbstractSimplicialComplex W} {i₁ : U → V₁} {i₂ : U → V₂} {f₁ : V₁ ↪ W} {f₂ : V₂ ↪ W}

/-- **Gluing.**  Let `i₁` and `i₂` embed a complex `L` without tetrahedra in `K₁` and `K₂`, and let
`f₁` and `f₂` be injective maps of the vertices of `K₁` and `K₂` that agree on those of `L` and
preserve the order of every edge.  Then `M` is glued from `K₁` and `K₂` along `L` in the sense of
the proofs exactly when it is glued from them along the image of `L`. -/
theorem isGluing_iff (hi₁ : IsOrdEmbedding i₁ L K₁) (hi₂ : IsOrdEmbedding i₂ L K₂)
    (hL : ∀ s ∈ L.faces, s.card ≤ 3) (hf : ∀ u, f₁ (i₁ u) = f₂ (i₂ u))
    (hf₁ : ∀ x y, x < y → {x, y} ∈ K₁.faces → f₁ x < f₁ y)
    (hf₂ : ∀ x y, x < y → {x, y} ∈ K₂.faces → f₂ x < f₂ y) :
    IsGluing L K₁ K₂ M i₁ i₂ f₁ f₂ ↔
      SimplicialGluing.IsGluing f₁ f₂ K₁ K₂ (L.map (f₁ ∘ i₁)) M := by
  have hcomp : f₁ ∘ i₁ = f₂ ∘ i₂ := funext hf
  constructor
  · intro h
    constructor
    · refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, h.exists_mem s⟩)
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [h.left.mem t ht, h.right.mem t ht]
    · refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
      · rintro ⟨⟨t₁, ht₁, rfl⟩, t₂, ht₂, h₂⟩
        obtain ⟨s, hs, rfl⟩ := h.inter t₁ ht₁ t₂ ht₂ h₂.symm
        exact ⟨s, hs, Finset.image_image.symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨_, hi₁.mem s hs, Finset.image_image⟩, _, hi₂.mem s hs,
          Finset.image_image.trans (by rw [hcomp])⟩
  · rintro ⟨h, h'⟩
    refine ⟨hi₁, hi₂, ⟨f₁.injective, hf₁, fun s hs => ?_⟩, ⟨f₂.injective, hf₂, fun s hs => ?_⟩, hf,
      fun s hs => ?_, fun t₁ ht₁ t₂ ht₂ ht => ?_, hL⟩
    · exact h ▸ Or.inl ⟨s, hs, rfl⟩
    · exact h ▸ Or.inr ⟨s, hs, rfl⟩
    · rw [← h] at hs
      exact hs
    · have ht' : t₁.image f₁ ∈ (K₁.map f₁ ⊓ K₂.map f₂).faces := ⟨⟨t₁, ht₁, rfl⟩, t₂, ht₂, ht.symm⟩
      rw [h'] at ht'
      obtain ⟨s, hs, hst⟩ := ht'
      exact ⟨s, hs, Finset.image_injective f₁.injective (Finset.image_image.trans hst)⟩

end Published2.Links.StateSum
