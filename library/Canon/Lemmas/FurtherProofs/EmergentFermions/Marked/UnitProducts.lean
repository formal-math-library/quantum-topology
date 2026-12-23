/-
Units of the centre are equivalent with their products.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# Units of the centre with their products

A unit of the centre has a product with itself, the left unitor. Any two units of the centre are
equivalent as half-braided objects, by a 1-morphism that commutes with these products.

* `FurtherProofs.EmergentFermions.CentreLaws.unitAct`: left unitors of half-braided objects.
* `FurtherProofs.EmergentFermions.CentreLaws.exists_unitHom`: the equivalence.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.CentreLaws

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (L : CentreLaws MC)

/-- The left unitor of a half-braided object, for a unit of the centre. -/
def unitAct (U : CentreUnit MC) (X : HalfBraided MC) : L.tensor.obj (unitBraided U, X) ⟶ X :=
  ⟨MC.tensorUnit.lApp X.obj, U.left X.braiding, U.left_natural _, U.left_monoidal _⟩

theorem isEquivalence_unitAct (U : CentreUnit MC) (X : HalfBraided MC) :
    Bicategory.IsEquivalence (L.unitAct U X) :=
  isEquivalence_of_below _ (FurtherNotions.UnitUnique.isEquivalence_lApp MC.tensorUnit X.obj)

/-- A unit of the centre is equivalent to the chosen one, with its product. -/
theorem exists_unitHom_centreUnit (U : CentreUnit MC) :
    ∃ f : unitBraided U ⟶ L.unitObj, Bicategory.IsEquivalence f ∧
      Nonempty (L.unitAct U (unitBraided U) ≫ f ≅
        L.tensor.map (f ×ₘ f) ≫ L.unitAct L.centreUnit L.unitObj) := by
  let X := unitBraided U
  let I := L.unitObj
  obtain ⟨θ⟩ := nonempty_unitorsIso L.monoidal
  obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ := FurtherNotions.UnitUnique.isEquivalence_rApp L.tensorUnit X
  let f : X ⟶ I := s ≫ L.unitAct U I
  refine ⟨f, .comp ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩ (L.isEquivalence_unitAct U I), ⟨?_⟩⟩
  let i : L.tensorUnit.rApp X ≫ f ≅ L.unitAct U I :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ λ_ _
  let n : L.tensorAssociator.tensorHom (𝟙 X) f ≫ L.unitAct U I ≅ L.unitAct U X ≫ f :=
    HalfBraided.isoMk (MC.tensorUnit.lNat (TwoHalfBraiding.Hom.hom f)) (U.left_square f)
  exact n.symm ≪≫ whiskerLeftIso _ (i.symm ≪≫ (L.tensorUnit.rNat f).symm ≪≫
    whiskerLeftIso _ θ.symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator L.tensor _ _ _ _ ≪≫
      L.tensorAssociator.tensorHomIso (λ_ f) (ρ_ f)) _

/-- **Two units of the centre are equivalent, with their products.** -/
theorem exists_unitHom (U V : CentreUnit MC) :
    ∃ f : unitBraided U ⟶ unitBraided V, Bicategory.IsEquivalence f ∧
      Nonempty (L.unitAct U (unitBraided U) ≫ f ≅
        L.tensor.map (f ×ₘ f) ≫ L.unitAct V (unitBraided V)) := by
  obtain ⟨f, hf, ⟨i⟩⟩ := L.exists_unitHom_centreUnit U
  obtain ⟨g, ⟨h, ⟨η⟩, ⟨ε⟩⟩, ⟨j⟩⟩ := L.exists_unitHom_centreUnit V
  refine ⟨f ≫ h, hf.comp ⟨g, ⟨ε.symm⟩, ⟨η.symm⟩⟩, ⟨?_⟩⟩
  let S := L.tensorAssociator
  let k : S.tensorHom f f ≅ S.tensorHom (f ≫ h) (f ≫ h) ≫ S.tensorHom g g :=
    S.tensorHomIso ((ρ_ f).symm ≪≫ whiskerLeftIso f ε.symm ≪≫ (α_ _ _ _).symm)
      ((ρ_ f).symm ≪≫ whiskerLeftIso f ε.symm ≪≫ (α_ _ _ _).symm) ≪≫
        (tensorator S.tensor _ _ _ _).symm
  exact (α_ _ _ _).symm ≪≫ whiskerRightIso (i ≪≫ whiskerRightIso k _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ j.symm) h ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ η.symm ≪≫ ρ_ _)

end FurtherProofs.EmergentFermions.CentreLaws
end
