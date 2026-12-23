import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding

/-!
# Full embeddings reflect invertible edges

A homotopy with invertible components is natural on homotopy categories.  So an edge whose image
under an equivalence of quasicategories, or under a full embedding, is invertible is invertible.

## Main results

* `InfinityCat.IsFullEmbedding.isInvertibleEdge_of_app`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation

namespace InfinityCat

variable {A X : SSet.{u}}

/-- An equivalence of quasicategories reflects invertible edges. -/
theorem IsEquivalence.isInvertibleEdge_of_app {f : A ⟶ X} (hf : IsEquivalence f) {e : A _⦋1⦌}
    (he : X.IsInvertibleEdge (f.app _ e)) : A.IsInvertibleEdge e := by
  obtain ⟨hA, hX, G, ⟨H, H₀, H₁, hH⟩, -⟩ := hf
  let Q : SSet.QCat.{u} := ⟨A, hA⟩
  let i' : Q ⟶ Q := ObjectProperty.homMk (𝟙 A)
  let g' : Q ⟶ Q := ObjectProperty.homMk (f ≫ G)
  let E : SSet.Edge (X := A) (A.δ 1 e) (A.δ 0 e) := Edge.mk' e
  have hiso : ∀ k, IsIso (HoCat.component (f := i') (g := g') H H₀ H₁ k) := fun k => by
    refine (isInvertibleEdge_iff_isIso_homMk _).1 ?_
    obtain ⟨I⟩ := (hH k).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  have hg : IsIso (Truncated.HomotopyCategory.homMk (E.map g'.hom).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 (LocalizationExistence.isInvertibleEdge_app G he)
  have key := HoCat.component_natural (f := i') (g := g') H H₀ H₁ E
  have h : IsIso (Truncated.HomotopyCategory.homMk (E.map i'.hom).toTruncated ≫
      HoCat.component (f := i') (g := g') H H₀ H₁ (A.δ 0 e)) := by
    rw [key]
    exact IsIso.comp_isIso' (hiso _) hg
  have := hiso (A.δ 0 e)
  have h' : IsIso (Truncated.HomotopyCategory.homMk (E.map i'.hom).toTruncated) :=
    IsIso.of_isIso_comp_right _ (HoCat.component (f := i') (g := g') H H₀ H₁ (A.δ 0 e))
  exact (isInvertibleEdge_iff_isIso_homMk (E.map i'.hom)).2 h'

/-- A full embedding reflects invertible edges. -/
theorem IsFullEmbedding.isInvertibleEdge_of_app [Quasicategory X] {f : A ⟶ X}
    (hf : IsFullEmbedding f) {e : A _⦋1⦌} (he : X.IsInvertibleEdge (f.app _ e)) :
    A.IsInvertibleEdge e := by
  refine IsEquivalence.isInvertibleEdge_of_app hf ?_
  obtain ⟨I⟩ := (isInvertibleEdge_fullSubcomplex ((toImageClosure f).app _ e)
    (isInvertibleEdge_mk' he)).nonempty_invStruct
  exact ⟨I.ofEq rfl⟩

end InfinityCat
