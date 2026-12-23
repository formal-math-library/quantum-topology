import Canon.Lemmas.Links2.Arrangement.Cells
import Canon.Lemmas.Links3.Proofs.Convex.SignFaces
import Canon.Published2.Arrangement.Derived

/-!
# The simplices of the derived subdivision

For finitely many affine functions, the proofs collect the simplices on the chosen points of the
chains of cells in the finite set `LowDimensionalTopology.Tower.chainSimplices`. These are the faces of the
official derived subdivision.
-/

namespace Published3.Links.ChainSimplices

open LowDimensionalTopology Published2.Arrangement

/-- **The simplices of the derived subdivision** are those of the proofs. -/
theorem chainSimplices_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ι → E →ᵃ[ℝ] ℝ) (X : Set E) (p : (ι → SignType) → E)
    (hp : ∀ x ∈ X, signVector φ (p (signVector φ x)) = signVector φ x) :
    (Tower.chainSimplices φ X p : Set (Finset E)) = (derivedSubdivision φ X p hp).faces := by
  classical
  ext s
  change _ ↔ s.Nonempty ∧ IsCellChain φ X p s
  rw [isCellChain_iff_exists_image hp]
  have h (c : Finset (ι → SignType)) :
      (∀ σ ∈ c, ∀ τ ∈ c, Tower.IsSignFace σ τ ∨ Tower.IsSignFace τ σ) ↔
        IsChain IsFace (c : Set (ι → SignType)) := by
    simp only [SignFaces.isSignFace_iff]
    refine ⟨fun h σ hσ τ hτ _ => (h σ hσ τ hτ).symm, fun h σ hσ τ hτ => ?_⟩
    rcases eq_or_ne σ τ with rfl | hne
    · exact .inl (.refl σ)
    · exact (h hσ hτ hne).symm
  simp only [Tower.chainSimplices, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ, true_and, h]
  constructor
  · rintro ⟨c, ⟨hc, hne, hch⟩, rfl⟩
    exact ⟨hne.image p, c, fun σ hσ => hc hσ, hch, rfl⟩
  · rintro ⟨hne, c, hc, hch, rfl⟩
    exact ⟨c, ⟨fun σ hσ => hc σ hσ, Finset.image_nonempty.1 hne, hch⟩, rfl⟩

end Published3.Links.ChainSimplices
