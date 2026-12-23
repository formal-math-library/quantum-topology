import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.UnitTwist
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique

/-!
# The double braiding with the unit

In a braided monoidal bicategory the two braidings of an object with the unit are composed of
unitors, so the double braiding with the unit is trivial.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_bApp_rApp_iso`: the braiding of the unit with an
  object.
* `FurtherProofs.EmergentFermions.nonempty_doubleBraiding_unit_iso`: the double braiding.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FurtherNotions.UnitUnique
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
    MC.tensorUnit MC.twoUnitors)

/-- **The braiding of the unit followed by the right unitor is the left unitor.** -/
theorem nonempty_bApp_rApp_iso (c : M) : Nonempty (Br.braiding.bApp MC.tensorUnit.unit c ≫
    MC.tensorUnit.rApp c ≅ MC.tensorUnit.lApp c) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let U := MC.tensorUnit
  let I := U.unit
  let q := Br.braiding.bApp I c
  let p := q ≫ U.rApp c
  -- the second hexagonator at `(I, I, c)`, followed by `(r ⊗ 1) ≫ r`
  let L : (MC.assocInvApp I I c ≫ Br.braiding.bApp (MC.tensorObj I I) c ≫ MC.assocInvApp c I I) ≫
      MC.tensorHom (U.rApp c) (𝟙 I) ≫ U.rApp c ≅ MC.tensorHom (𝟙 I) (U.lApp c) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.assocInvApp I I c ≫ Br.braiding.bApp (MC.tensorObj I I) c ≫
        MC.assocInvApp c I I) (whiskerRightIso (MC.twoUnitors.mu c I) (U.rApp c)) ≪⊗≫
      whiskerLeftIso (MC.assocInvApp I I c ≫ Br.braiding.bApp (MC.tensorObj I I) c)
        (whiskerRightIso (MC.assocCounitIso c I I) (MC.tensorHom (𝟙 c) (U.lApp I) ≫ U.rApp c)) ≪⊗≫
      whiskerLeftIso (MC.assocInvApp I I c)
        (whiskerRightIso (Br.braiding.bNat (U.lApp I) (𝟙 c)).symm (U.rApp c)) ≪⊗≫
      whiskerLeftIso (MC.assocInvApp I I c) (whiskerRightIso
        (MC.tensorHomIso θ (Iso.refl (𝟙 c)) ≪≫ MC.twoUnitors.mu I c) p) ≪⊗≫
      whiskerRightIso (MC.assocCounitIso I I c) (MC.tensorHom (𝟙 I) (U.lApp c) ≫ p) ≪⊗≫ Iso.refl _
  let R : (MC.tensorHom (𝟙 I) q ≫ MC.assocInvApp I c I ≫ MC.tensorHom q (𝟙 I)) ≫
      MC.tensorHom (U.rApp c) (𝟙 I) ≫ U.rApp c ≅ MC.tensorHom (𝟙 I) p ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.tensorHom (𝟙 I) q ≫ MC.assocInvApp I c I)
        (whiskerRightIso (rightTensorComp q (U.rApp c) I) (U.rApp c) ≪≫ U.rNat p ≪≫
          whiskerRightIso (MC.twoUnitors.rho I c) p) ≪⊗≫
      whiskerLeftIso (MC.tensorHom (𝟙 I) q) (whiskerRightIso (MC.assocCounitIso I c I)
        (MC.tensorHom (𝟙 I) (U.rApp c) ≫ p)) ≪⊗≫
      whiskerRightIso (leftTensorComp q (U.rApp c) I) p ≪⊗≫ Iso.refl _
  have hp : IsEquivalence p := (HigherFusion.isEquivalence_app Br.braiding (I, c)).1.comp
    (isEquivalence_rApp U c)
  obtain ⟨e⟩ := nonempty_iso_of_comp_right hp
    (R.symm ≪≫ whiskerRightIso (Br.hexagonators.hexS I I c).symm _ ≪≫ L)
  exact nonempty_iso_of_comp (isEquivalence_lApp U (MC.tensorObj I c))
    ((U.lNat p).symm ≪≫ whiskerRightIso e _ ≪≫ U.lNat (U.lApp c))

/-- **The double braiding with the unit is trivial.** -/
theorem nonempty_doubleBraiding_unit_iso (c : M) :
    Nonempty ((doubleBraiding Br.braiding).app (MC.tensorUnit.unit, c) ≅ 𝟙 _) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  obtain ⟨i⟩ := nonempty_bApp_lApp_iso Br θ c
  obtain ⟨j⟩ := nonempty_bApp_rApp_iso Br c
  exact nonempty_iso_of_comp_right (isEquivalence_lApp MC.tensorUnit c)
    (α_ _ _ _ ≪≫ whiskerLeftIso (Br.braiding.bApp MC.tensorUnit.unit c) i ≪≫ j ≪≫ (λ_ _).symm)

end FurtherProofs.EmergentFermions

end
