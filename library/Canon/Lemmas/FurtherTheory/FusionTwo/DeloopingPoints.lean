/-
The endomorphisms of the unit of the delooping of a braided linear category.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap

/-!
# The point particles of a delooping

The endomorphisms of the unit of the delooping of a braided linear category `B`, braided by
interchange, are braided equivalent to `B`.

The interchange is the braiding of one braided category only.

## Main results

* `FurtherTheory.eq_endSwapBraided`
* `FurtherTheory.isBraidedEquivalent_deloopingPoints`
* `FurtherTheory.isTannakian_mugerCenter_deloopingPoints`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat HigherFusion

namespace FurtherTheory

/-- Endomorphisms of the unit of a monoidal 2-category form one braided category only whose
braiding is the interchange, whatever the identification of the two unitors. -/
theorem eq_endSwapBraided {M : Type u} [Bicategory.{w, v} M] {S : Bicategory.TensorAssociator M}
    (U : CategoryTheory.TensorUnit S) (θ θ' : U.lApp U.unit ≅ U.rApp U.unit)
    (b : BraidedCategory (EndMonoidal U.unit))
    (hb : ∀ f g : EndMonoidal U.unit, b.braiding f g = U.endSwap θ f g) :
    b = UnitBraiding.endSwapBraided U θ' := by
  have key : ∀ b b' : BraidedCategory (EndMonoidal U.unit), b.braiding = b'.braiding → b = b'
    | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl
  exact key _ _ (funext fun f => funext fun g => (hb f g).trans
    (UnitBraiding.endSwap_eq_endSwap U θ' θ f g))

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B]

/-- The endomorphisms of the unit of the delooping of `B` are braided equivalent to `B`. -/
theorem isBraidedEquivalent_deloopingPoints
    (θ : (interchangeDelooping B).tensorUnit.lApp (interchangeDelooping B).tensorUnit.unit ≅
      (interchangeDelooping B).tensorUnit.rApp (interchangeDelooping B).tensorUnit.unit) :
    letI : BraidedCategory (DeloopingPoints.Pts B) :=
      UnitBraiding.endSwapBraided (interchangeDelooping B).tensorUnit θ
    IsBraidedEquivalent k (DeloopingPoints.Pts B) B := by
  let _ : BraidedCategory (DeloopingPoints.Pts B) :=
    UnitBraiding.endSwapBraided (interchangeDelooping B).tensorUnit θ
  let F : DeloopingPoints.Pts B ⥤ B := DeloopingPoints.toBase
  let _ : F.Monoidal := DeloopingPoints.toBaseMonoidal
  let _ : F.Braided :=
    { braided := fun X Y => (Category.id_comp _).trans
        ((endSwap_deloop θ X Y).trans (Category.comp_id _).symm) }
  have : F.IsEquivalence :=
    inferInstanceAs (DeloopingPoints.baseEquiv (B := B)).functor.IsEquivalence
  have : F.Additive := { map_add := rfl }
  have : F.Linear k := { map_smul := fun _ _ => rfl }
  exact ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- For a symmetric Tannakian category the Müger centre of the endomorphisms of the unit of the
delooping is Tannakian. -/
theorem isTannakian_mugerCenter_deloopingPoints (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [SymmetricCategory C] (hC : IsTannakian k C)
    (θ : (interchangeDelooping C).tensorUnit.lApp (interchangeDelooping C).tensorUnit.unit ≅
      (interchangeDelooping C).tensorUnit.rApp (interchangeDelooping C).tensorUnit.unit) :
    letI : BraidedCategory (DeloopingPoints.Pts C) :=
      UnitBraiding.endSwapBraided (interchangeDelooping C).tensorUnit θ
    IsTannakian k (mugerCenter (DeloopingPoints.Pts C)).FullSubcategory := by
  let _ : BraidedCategory (DeloopingPoints.Pts C) :=
    UnitBraiding.endSwapBraided (interchangeDelooping C).tensorUnit θ
  exact (isTannakian_mugerCenter_congr k (isBraidedEquivalent_deloopingPoints k C θ)).2
    ((isTannakian_mugerCenter_iff k fun X Y _ => SymmetricCategory.symmetry X Y).2 hC)

end FurtherTheory
