import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.PresentableBase
import Canon.Lemmas.LanglandsStatement.Proofs.SurjectionBaseShape
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Cartesian sections of families over surjections

The base of the families over surjections is the nerve of a category with small sets of morphisms
that is equivalent to a small one, so the Cartesian sections of a family of presentable
infinity-categories with colimit preserving transport over it form a presentable infinity-category
whose values are right adjoints (Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `LanglandsStatement.exists_isPresentable_cartesianSections_surjectionBase`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsStatement

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- Two non-empty finite sets have finitely many surjections between them. -/
instance locallySmall_surjectionIndex_op : LocallySmall.{0} SurjectionIndex.{u}ᵒᵖ where
  hom_small a b :=
    have : Finite (ULift.down b.unop ⟶ ULift.down a.unop) :=
      Finite.of_injective (fun g : FiniteSurjections.Hom _ _ => g.toFun)
        fun _ _ h => FiniteSurjections.Hom.ext h
    small_of_injective (f := fun g : a ⟶ b => (ULift.down g.unop :
      ULift.down b.unop ⟶ ULift.down a.unop))
      fun _ _ h => Quiver.Hom.unop_inj (ULift.ext _ _ h)

/-- The surjections between standard finite sets form finite sets. -/
instance locallySmall_standardSurjections_op : LocallySmall.{0} StandardSurjections.{u}ᵒᵖ :=
  locallySmall_of_faithful.{0} (inducedFunctor standardSet.{u}).op

/-- A category with small sets of morphisms has the nerve of the category with shrunk ones. -/
def nerveShrinkHomsIso (C : Type (u + 1)) [Category.{u + 1} C] [LocallySmall.{0} C] :
    nerve C ≅ nerve (ShrinkHoms.{u + 1} C) where
  hom := { app := fun _ => ↾fun x => x ⋙ (ShrinkHoms.equivalence.{0} C).functor
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => ↾fun x => x ⋙ (ShrinkHoms.equivalence.{0} C).inverse
           naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext n x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((equivShrink _).symm_apply_apply _)
  inv_hom_id := by
    ext n x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((equivShrink _).apply_symm_apply _)

/-- **Cartesian sections over the base of the families over surjections.** -/
theorem exists_isPresentable_cartesianSections_surjectionBase {X : SSet.{u + 1}}
    {q : X ⟶ surjectionBase.{u}} (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u + 1}).Quasicategory,
      InfinityCat.IsPresentable.{u} (fibre q s : SSet.{u + 1}))
    (hF : ∀ (s t : surjectionBase.{u} _⦋0⦌) (f : SSet.Edge s t)
      (T : (fibre q s : SSet.{u + 1}) ⟶ fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{u} T) [InnerFibration q] :
    InfinityCat.IsPresentable.{u} (cartesianSectionsQCat q).obj ∧
      ∀ s, ∃ (hD : Quasicategory (fibre q s : SSet.{u + 1}))
        (L : (⟨_, hD⟩ : SSet.QCat.{u + 1}) ⟶ cartesianSectionsQCat q),
        Nonempty (InfinityCat.Adjunction L
          (ObjectProperty.homMk (cartesianSectionsValue q s))) := by
  have : Small.{u} (ShrinkHoms StandardSurjections.{u}ᵒᵖ) :=
    small_of_injective (f := fun a : ShrinkHoms StandardSurjections.{u}ᵒᵖ =>
      ((ShrinkHoms.fromShrinkHoms a).unop : ULift.{u + 1} ℕ).down)
      fun _ _ h => Opposite.unop_injective (ULift.ext _ _ h)
  exact exists_isPresentable_cartesianSections_of_iso
    ((SSet.nerveOppositeIso SurjectionIndex.{u}).symm ≪≫
      nerveShrinkHomsIso SurjectionIndex.{u}ᵒᵖ)
    ((ShrinkHoms.equivalence.{0} StandardSurjections.{u}ᵒᵖ).symm.trans
      ((inducedFunctor standardSet.{u}).op.asEquivalence.trans
        (ShrinkHoms.equivalence.{0} SurjectionIndex.{u}ᵒᵖ)))
    hq hfib hF

end LanglandsStatement
