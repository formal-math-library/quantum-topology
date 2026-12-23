/-
The endomorphisms of the unit of the delooping of a braided category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided

/-!
# The delooping of a braided category gives the category back

The endomorphisms of the unit of a monoidal bicategory are a braided monoidal category. For the
delooping of a braided monoidal category `B` this is `B` again.

## Main results

* `HigherFusion.exists_braided_endUnit_braidedDelooping`: the equivalence of braided monoidal
  categories, which is the identity on objects.
-/

universe v u

open CategoryTheory MonoidalCategory Bicategory

namespace HigherFusion

/-- The braiding of the endomorphisms of the unit of the delooping is that of `B`. -/
theorem endUnitBraided_braidedDelooping_braiding {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (X Y : EndMonoidal (braidedDelooping B).tensorUnit.unit) :
    (((Supplements.endUnitBraided (braidedDelooping B)).braiding X Y).hom :
      (X : B) ⊗ Y ⟶ (Y : B) ⊗ X) = (β_ (X : B) (Y : B)).hom :=
  letI := reverseBraiding B
  congrArg Iso.inv (Iso.ext (endSwap_deloop (B := B) _ Y X))

/-- **The delooping gives the braided category back.** The endomorphisms of the unit of
`braidedDelooping B`, with composition as tensor product and with the interchange of the bicategory
as braiding, are `B` as a braided monoidal category: some equivalence of braided monoidal categories
takes each object of `B` to itself. -/
theorem exists_braided_endUnit_braidedDelooping (B : Type u) [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] :
    ∃ (F : @Functor B _ (EndMonoidal (braidedDelooping B).tensorUnit.unit)
        (instCategoryEndMonoidal _))
      (_ : @Functor.Braided B _ _ _ (EndMonoidal (braidedDelooping B).tensorUnit.unit)
        (instCategoryEndMonoidal _) (instMonoidalCategoryHom _)
        (Supplements.endUnitBraided (braidedDelooping B)) F),
      F.IsEquivalence ∧ ∀ X, F.obj X = X := by
  let _ : BraidedCategory (@DeloopingPoints.Pts B _ _ (reverseBraiding B)) :=
    Supplements.endUnitBraided (braidedDelooping B)
  let F := @DeloopingPoints.ofBase B _ _ (reverseBraiding B)
  let _ : F.Monoidal := @DeloopingPoints.ofBaseMonoidal B _ _ (reverseBraiding B)
  have h : F.IsEquivalence :=
    (@DeloopingPoints.baseEquiv B _ _ (reverseBraiding B)).isEquivalence_inverse
  let e : F.Braided :=
    { braided := fun X Y => (Category.id_comp _).trans
        ((endUnitBraided_braidedDelooping_braiding X Y).symm.trans (Category.comp_id _).symm) }
  exact ⟨F, e, h, fun _ => rfl⟩

end HigherFusion
