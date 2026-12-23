import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexPresentation
import Canon.Lemmas.Supplements.CatC.Biequivalence

/-!
# The symmetric monoidal 2-category `Cat_ℂ` exists and has the expected cells

There is a symmetric monoidal complete 2-fold Segal space whose cells are labelled by finitely
cocomplete linear categories, right exact functors and natural transformations, and the homotopy
2-category of each is the bicategory of these.

## Main results

* `HigherFusion.exists_isDeligneKellyMonoidal_and_isBiequivalence`
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace HigherFusion

/-- **The 2-category `Cat_ℂ` exists, and its cells are determined.**  Some symmetric monoidal
complete 2-fold Segal space `K` is labelled as `Cat_ℂ` with the Deligne–Kelly product.  For every
such `K` the homotopy 2-category of `K⟨1⟩` is biequivalent to the bicategory of finitely cocomplete
linear categories, right exact linear functors and natural transformations, by a homomorphism that
sends a category to the object that it labels. -/
theorem exists_isDeligneKellyMonoidal_and_isBiequivalence :
    (∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (obj : CatCObj → (catCCells K).Obj)
      (one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj)
      (two : ∀ {A B : CatCObj} {F G : A ⟶ B},
        (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj),
      IsDeligneKellyMonoidal K obj one two) ∧
    ∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {obj : CatCObj → (catCCells K).Obj}
      {one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj}
      {two : ∀ {A B : CatCObj} {F G : A ⟶ B},
        (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj},
      IsDeligneKellyMonoidal K obj one two →
        ∃ (hK : IsNFoldSegal (catCCells K)) (L : CatCObj ⥤ᵖ HomotopyBicategory (catCCells K) hK),
          L.IsBiequivalence ∧ ∀ A, (L.obj A).obj = obj A := by
  obtain ⟨K, _, _, _, _, ⟨P⟩⟩ := FurtherProofs.CatC.exists_catCPresentation
  exact ⟨⟨K, P.obj, P.one, P.two, P.isCatC⟩, fun {K obj one two} h =>
    ⟨_, Supplements.CatC.labelPseudofunctor ⟨obj, one, two, h⟩,
      Supplements.CatC.isBiequivalence_labelPseudofunctor _, fun _ => rfl⟩⟩

end HigherFusion
