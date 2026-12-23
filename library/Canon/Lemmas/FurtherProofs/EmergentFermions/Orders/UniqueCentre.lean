/-
The Drinfeld centre of a fusion 2-category exists and is unique.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.BraidedSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Unique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.DoubleCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.BraidedTrans

/-!
# The Drinfeld centre of a fusion 2-category

A fusion 2-category is equivalent to the endofunctors of a module 2-category over its endofunctors,
and endofunctors obey the laws of the Drinfeld centre. So every fusion 2-category does, and its
half-braided objects are its Drinfeld centre, which is unique up to braided equivalence.

* `FurtherProofs.EmergentFermions.centreLaws_of_isFusionTwoCategory`: the laws.
* `FurtherProofs.EmergentFermions.areBraidedEquivalent_of_isLinearDrinfeldCentre`: two Drinfeld
  centres are braided equivalent.
* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_areBraidedEquivalent`: what is braided
  equivalent to a Drinfeld centre is one.
-/

universe w₀ w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {k : Type w₀} [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]

/-- The regular module is a retract of itself, with equivalences as comparisons. -/
theorem nonempty_freeRetraction_regular :
    Nonempty (FreeRetraction k (ModuleTwoCategory.regular MC)) := by
  let r : (ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)).comp (ModuleTwoFunctor.id _) ⟶
      ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) :=
    ModuleTwoFunctor.leftUnitTransformation _
  obtain ⟨s, -, ⟨ε⟩⟩ : Bicategory.IsEquivalence r :=
    ModuleTwoFunctor.isEquivalence_of_app _ fun c => Bicategory.isEquivalence_id c
  exact ⟨ModuleTwoFunctor.id _, ModuleTwoFunctor.id _, HigherFusion.isLinear_id k,
    HigherFusion.isLinear_id k, s, r, ε.inv, ε.hom, ε.inv_hom_id⟩

variable (hC : IsFusionTwoCategory k MC)
include hC

/-- **Every fusion 2-category obeys the laws of the Drinfeld centre.** -/
theorem centreLaws_of_isFusionTwoCategory : CentreLaws MC := by
  have := hC.isLinear.toLocallyLinear
  have := isLinear_regular k hC.isLinear
  obtain ⟨R⟩ := nonempty_freeRetraction_regular (MC := MC) (k := k)
  have hM (x y : C) : IsIdempotentComplete (x ⟶ y) :=
    have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
    inferInstance
  have := hC.simple_unit
  have := isLinear_evalModule k (ModuleTwoCategory.regular MC)
  exact centreLaws_of_areMonoidallyEquivalent k (areMonoidallyEquivalent_commutant hC hM R
    (m := MC.tensorUnit.unit) (Simple.not_isZero _)) (centreLaws_oppEnd k _)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {Z' : Type u₂} [Bicategory.{w₂, v₂} Z'] {MZ' : MonoidalBicategory Z'}
  {Br' : BraidedMonoidalBicategory MZ'.toTensorAssociator MZ'.pentagonator MZ'.associahedron
    MZ'.tensorUnit MZ'.twoUnitors}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, CategoryTheory.Linear k (a ⟶ b)]
  [∀ a b : Z', Preadditive (a ⟶ b)] [∀ a b : Z', CategoryTheory.Linear k (a ⟶ b)]

/-- **The Drinfeld centre of a fusion 2-category is unique.** -/
theorem areBraidedEquivalent_of_isLinearDrinfeldCentre (h : IsLinearDrinfeldCentre Br k MC)
    (h' : IsLinearDrinfeldCentre Br' k MC) : AreBraidedEquivalent k Br Br' := by
  have L := centreLaws_of_isFusionTwoCategory hC
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := locallyLinear_halfBraided hC.isLinear
  exact areBraidedEquivalent_of_common k (L.areBraidedEquivalent k hC.isLinear h)
    (L.areBraidedEquivalent k hC.isLinear h')

/-- **What is braided equivalent to a Drinfeld centre is one.** -/
theorem isLinearDrinfeldCentre_of_areBraidedEquivalent (h : IsLinearDrinfeldCentre Br' k MC)
    (h' : AreBraidedEquivalent k Br Br') : IsLinearDrinfeldCentre Br k MC := by
  have L := centreLaws_of_isFusionTwoCategory hC
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  exact L.isLinearDrinfeldCentre_of_areBraidedEquivalent k hC.isLinear
    (areBraidedEquivalent_trans h' (L.areBraidedEquivalent k hC.isLinear h))

end FurtherProofs.EmergentFermions
