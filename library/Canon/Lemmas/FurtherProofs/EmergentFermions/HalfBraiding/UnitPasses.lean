/-
The unit of the centre passes every object by the unit constraints.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.UnitTwist
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws

/-!
# The unit of the centre at an object

The unit object with the half-braiding with which it is the unit of the Drinfeld centre passes every
object by the unit constraints: the left unitor of the unit is a 1-morphism of the centre, so the
half-braiding agrees with its square.

## Main result

* `FurtherProofs.EmergentFermions.CentreUnit.nonempty_braiding_rApp_iso`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- **The unit of the centre passes every object by the unit constraints.** -/
theorem CentreUnit.nonempty_braiding_rApp_iso (U : CentreUnit MC) (y : M) :
    Nonempty (U.braiding.app y ≫ MC.tensorUnit.rApp y ≅ MC.tensorUnit.lApp y) := by
  let V := MC.tensorUnit
  let I := V.unit
  let u : MC.tensorObj I y ⟶ MC.tensorObj y I := U.braiding.app y
  let p : MC.tensorObj I y ⟶ y := u ≫ V.rApp y
  let i₁ : MC.assocInvApp I y I ≫ MC.tensorHom u (𝟙 I) ≫ MC.tensorHom (V.rApp y) (𝟙 I) ≫
      V.rApp y ≅ MC.tensorHom (𝟙 I) (V.rApp y) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.assocInvApp I y I)
        (whiskerRightIso (rightTensorComp u (V.rApp y) I) (V.rApp y) ≪≫ V.rNat p ≪≫
          whiskerRightIso (MC.twoUnitors.rho I y) p) ≪⊗≫
      whiskerRightIso (MC.assocCounitIso I y I) (MC.tensorHom (𝟙 I) (V.rApp y) ≫ p) ≪⊗≫ Iso.refl _
  let i₂ : MC.tensorHom (V.lApp I) (𝟙 y) ≫ u ≅
      (MC.assocApp I I y ≫ MC.tensorHom (𝟙 I) u ≫ MC.assocInvApp I y I ≫ MC.tensorHom u (𝟙 I) ≫
        MC.assocApp y I I) ≫ MC.tensorHom (𝟙 y) (V.lApp I) := U.left U.braiding y
  let e : MC.assocApp I I y ≫ V.lApp (MC.tensorObj I y) ≫ p ≅
      MC.assocApp I I y ≫ MC.tensorHom (𝟙 I) p ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerRightIso (MC.twoUnitors.lambda I y).symm u ≪≫ i₂)
        (V.rApp y) ≪⊗≫
      whiskerLeftIso (MC.assocApp I I y ≫ MC.tensorHom (𝟙 I) u ≫ MC.assocInvApp I y I ≫
        MC.tensorHom u (𝟙 I)) (whiskerRightIso (MC.twoUnitors.mu y I).symm (V.rApp y)) ≪⊗≫
      whiskerLeftIso (MC.assocApp I I y ≫ MC.tensorHom (𝟙 I) u) i₁ ≪⊗≫
      whiskerLeftIso (MC.assocApp I I y) (whiskerRightIso (leftTensorComp u (V.rApp y) I) p) ≪⊗≫
      Iso.refl _
  have hc {a b c : M} {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) {g k : b ⟶ c}
      (i : f ≫ g ≅ f ≫ k) : Nonempty (g ≅ k) := by
    obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
    exact ⟨(whiskerLeftIsoEquiv η ε _ _).symm i⟩
  have hu : Bicategory.IsEquivalence u := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
    exact show Bicategory.IsEquivalence (U.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := hu.comp (HigherFusion.isEquivalence_app V.rightUnitor y).1
  obtain ⟨i₃⟩ := hc (isEquivalence_app MC.associator ((I, I), y)) e
  let i₄ : V.lApp (MC.tensorObj I y) ≅ MC.tensorHom (𝟙 I) p :=
    (whiskerRightIsoEquiv η ε _ _).symm i₃
  exact hc (isEquivalence_app V.leftUnitor (MC.tensorObj I y))
    ((V.lNat p).symm ≪≫ whiskerRightIso i₄.symm (V.lApp y))

end FurtherProofs.EmergentFermions
end
