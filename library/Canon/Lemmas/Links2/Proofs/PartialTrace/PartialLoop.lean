/-
The partial loop of a monoidal category, as a bicategory with one object, is the partial trace.
-/
import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.Lemmas.Bicategory.PlanarCrossing
import Canon.ModifiedTrace
import Canon.TensorCat.PartialTrace
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Partial loops and partial traces

In a bicategory the partial loop of a 2-morphism `p ≫ g ⟶ p ≫ g'` closes the 1-morphism `p` on
the left, with the help of 2-morphisms `𝟙 ⟶ q ≫ p` and `q ≫ p ⟶ 𝟙`. A monoidal category is a
bicategory with one object. There the partial loop of a morphism `X ⊗ Y ⟶ X ⊗ Y'`, with the
coevaluation and the evaluation on the left of `X`, is the official partial trace over `X`.

## Main results

* `Published2.Links.PartialTrace.loop_eq_partialTraceMinus`: for a choice of isomorphisms from the
  objects to their double duals.
* `Published2.Links.PartialTrace.loop_eq_partialTraceMinus_of_natIso`: for a natural isomorphism to
  the double dual functor.
* `Published2.Links.PartialTrace.loop_eq_leftPartialTrace`: for a twist of a braided category.
-/

universe v u

open CategoryTheory MonoidalCategory Bicategory

namespace Published2.Links.PartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The partial loop of a morphism of a monoidal category `C`, taken in `C` as a bicategory with
one object: the object `X` is closed by an object `Z` with morphisms `η : 𝟙_ C ⟶ Z ⊗ X` and
`ε : Z ⊗ X ⟶ 𝟙_ C`. -/
abbrev loop {X Z : C} (η : 𝟙_ C ⟶ Z ⊗ X) (ε : Z ⊗ X ⟶ 𝟙_ C) {Y Y' : C} (f : X ⊗ Y ⟶ X ⊗ Y') :
    Y ⟶ Y' :=
  partialLoop (B := MonoidalSingleObj C) (a := .star C) (b := .star C) (c := .star C)
    (p := X) (q := Z) η ε (g := Y) (g' := Y') f

/-- The partial loop in a monoidal category, with its associators and unitors. -/
theorem loop_eq {X Z : C} (η : 𝟙_ C ⟶ Z ⊗ X) (ε : Z ⊗ X ⟶ 𝟙_ C) {Y Y' : C}
    (f : X ⊗ Y ⟶ X ⊗ Y') :
    loop η ε f = (λ_ Y).inv ≫ η ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ f ≫ (α_ Z X Y').inv ≫ ε ▷ Y' ≫
      (λ_ Y').hom := by
  unfold loop partialLoop
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.refl_trans, Iso.symm_hom,
    Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp,
    Bicategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id, Iso.trans_refl]
  rfl

variable [RightRigidCategory C]

/-- **The partial loop is the partial trace** `Tr₋ ⊗ id`, for every endomorphism `f` of a tensor
product `X ⊗ Y` in a monoidal category with duals and isomorphisms `ψ` to the double duals: in the
bicategory with one object that the category is, `X` is closed by its dual with the official
twisted coevaluation and the evaluation. -/
theorem loop_eq_partialTraceMinus (ψ : DoubleDualIso C) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    loop (ψ.twistedCoev X) (ε_ X Xᘁ) f = ψ.partialTraceMinus f := by
  rw [loop_eq, DoubleDualIso.twistedCoev, DoubleDualIso.partialTraceMinus]
  simp

/-- The partial loop is the partial trace for a natural isomorphism to the double dual functor. -/
theorem loop_eq_partialTraceMinus_of_natIso (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C}
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    loop (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv.app X) (ε_ X Xᘁ) f =
      TensorCat.partialTraceMinus ψ f := by
  rw [loop_eq, TensorCat.partialTraceMinus, MonoidalCategory.comp_whiskerRight, Category.assoc]
  exact congrArg (fun t => (λ_ Y).inv ≫ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ Y ≫ t)
    (associator_naturality_middle_assoc _ (ψ.inv.app X) _ _)

/-- The partial loop of a morphism `X ⊗ Y ⟶ X ⊗ Y'` of a braided category with duals and a twist
is the official left partial trace over `X`. -/
theorem loop_eq_leftPartialTrace [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X Y Y' : C}
    (f : X ⊗ Y ⟶ X ⊗ Y') :
    loop (ModifiedTrace.twistedCoevaluation θ X) (ε_ X Xᘁ) f =
      ModifiedTrace.leftPartialTrace θ X f :=
  loop_eq _ _ f

end Published2.Links.PartialTrace
