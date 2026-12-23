/-
Categories with universal morphisms to a category that contracts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Contractions along universal morphisms

## Main results

* `FurtherProofs.MultifusionClassification.contracts_of_universal`: a category whose objects all
  have a universal morphism to a functor from a category that contracts, contracts too.
-/

open CategoryTheory Limits

namespace FurtherProofs.MultifusionClassification

/-- If every object of a category has a universal morphism to a functor from a category that is
contractible by natural transformations, then the category is contractible by them too. -/
theorem contracts_of_universal {A C : Type*} [Category* A] [Category* C] (S : A ⥤ C)
    (h : ∀ c : C, ∃ (a : A) (u : c ⟶ S.obj a), ∀ (b : A) (f : c ⟶ S.obj b),
      ∃! m : a ⟶ b, u ≫ S.map m = f)
    (hA : Contracts A) : Contracts C := by
  have (c : C) : HasInitial (StructuredArrow c S) := by
    obtain ⟨a, u, hu⟩ := h c
    choose m hm hm' using fun X : StructuredArrow c S => hu X.right X.hom
    exact (IsInitial.ofUniqueHom (X := StructuredArrow.mk u)
      (fun X => StructuredArrow.homMk (m X) (hm X)) fun X f =>
        StructuredArrow.ext _ _ (hm' X f.right (StructuredArrow.w f))).hasInitial
  have := isRightAdjointOfStructuredArrowInitials S
  obtain ⟨r, hr⟩ := hA
  have h' := zigzag_obj_of_zigzag ((Functor.whiskeringRight C A C).obj S)
    (zigzag_obj_of_zigzag ((Functor.whiskeringLeft C A A).obj S.leftAdjoint) hr)
  exact ⟨S.obj r, .trans (.of_hom (Adjunction.ofIsRightAdjoint S).unit)
    (h'.trans (.of_hom { app := fun _ => 𝟙 _ }))⟩

end FurtherProofs.MultifusionClassification
