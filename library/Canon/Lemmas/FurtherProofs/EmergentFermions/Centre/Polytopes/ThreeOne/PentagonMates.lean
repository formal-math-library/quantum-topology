/-
Mates of the pentagonator in the cell of an associator.
-/
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo

/-!
# Mates of the pentagonator

The cell of an associator in the Drinfeld centre is pasted from four pentagons. Over the inverse of
the associator their mates occur, and each of them cancels against the conjugate of the
pentagonator between inverse associators.

## Main results

* `FurtherProofs.EmergentFermions.ThreeOne.mate₁_conjApp`,
  `FurtherProofs.EmergentFermions.ThreeOne.mate₃_conjApp`,
  `FurtherProofs.EmergentFermions.ThreeOne.mate₅_conjApp`,
  `FurtherProofs.EmergentFermions.ThreeOne.mate₇_conjApp`: the four relations.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions.ThreeOne

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- A unit pasted through the conjugate `c` of a 2-cell `p` cancels a mate of `p`. -/
theorem core_mate₇ {w₁ w₂ w₃ w₄ w₅ : Q} {h₁ : w₁ ⟶ w₂} {h₁' : w₂ ⟶ w₁} {h₂ : w₂ ⟶ w₃}
    {h₂' : w₃ ⟶ w₂} {h₃ : w₃ ⟶ w₄} {h₃' : w₄ ⟶ w₃} {h₄ : w₁ ⟶ w₅} {h₄' : w₅ ⟶ w₁}
    {h₅ : w₅ ⟶ w₄} {h₅' : w₄ ⟶ w₅} (c : (h₃' ≫ h₂') ≫ h₁' ≅ h₅' ≫ h₄')
    (p : h₁ ≫ h₂ ≫ h₃ ≅ h₄ ≫ h₅) (η₁ : 𝟙 w₁ ≅ h₁ ≫ h₁') (η₂ : 𝟙 w₂ ≅ h₂ ≫ h₂')
    (η₃ : 𝟙 w₃ ≅ h₃ ≫ h₃') (η₄ : 𝟙 w₁ ≅ h₄ ≫ h₄') (κ₄ : h₄' ≫ h₄ ≅ 𝟙 w₅)
    (η₅ : 𝟙 w₅ ≅ h₅ ≫ h₅')
    (tri : rightZigzag η₄.hom κ₄.hom = (ρ_ _).hom ≫ (λ_ _).inv)
    (H : η₄.hom ⊗≫ h₄ ◁ η₅.hom ▷ h₄' ⊗≫ (h₄ ≫ h₅) ◁ c.inv ⊗≫
        𝟙 (h₄ ≫ h₅ ≫ h₃' ≫ h₂' ≫ h₁') =
      η₁.hom ⊗≫ h₁ ◁ η₂.hom ▷ h₁' ⊗≫ (h₁ ≫ h₂) ◁ η₃.hom ▷ (h₂' ≫ h₁') ⊗≫
        p.hom ▷ (h₃' ≫ h₂' ≫ h₁') ⊗≫ 𝟙 (h₄ ≫ h₅ ≫ h₃' ≫ h₂' ≫ h₁')) :
    h₅ ◁ c.inv ⊗≫ (mateSquare η₃ κ₄ (p.symm ≪≫ (α_ _ _ _).symm)).inv ▷ (h₂' ≫ h₁') ⊗≫
        (h₄' ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 (h₄' ≫ h₁ ≫ h₁') =
      𝟙 (h₅ ≫ h₅' ≫ h₄') ⊗≫ η₅.inv ▷ h₄' ⊗≫ h₄' ◁ η₁.hom ⊗≫ 𝟙 (h₄' ≫ h₁ ≫ h₁') := by
  have tri' : κ₄.inv ▷ h₄' ⊗≫ h₄' ◁ η₄.inv = (λ_ h₄').hom ≫ (ρ_ h₄').inv := by
    have := congrArg Iso.inv (Iso.ext (β := ρ_ h₄' ≪≫ (λ_ h₄').symm)
      (show (rightZigzagIso η₄ κ₄).hom = _ from tri))
    rw [rightZigzagIso_inv] at this
    simpa [leftZigzag] using this
  let T : (h₄ ≫ h₅) ≫ (h₃' ≫ h₂') ≫ h₁' ⟶ h₁ ≫ h₁' :=
    𝟙 _ ⊗≫ p.inv ▷ (h₃' ≫ h₂' ≫ h₁') ⊗≫ (h₁ ≫ h₂) ◁ η₃.inv ▷ (h₂' ≫ h₁') ⊗≫
      h₁ ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _
  have hT : (h₄ ≫ h₅) ◁ c.inv ≫ T =
      𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ η₄.inv ≫ η₁.hom := by
    calc
      _ = 𝟙 _ ⊗≫ h₄ ◁ (η₅.inv ≫ η₅.hom) ▷ h₄' ⊗≫ (h₄ ≫ h₅) ◁ c.inv ≫ T := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ (η₄.inv ≫ η₄.hom) ⊗≫ h₄ ◁ η₅.hom ▷ h₄' ⊗≫
            (h₄ ≫ h₅) ◁ c.inv ≫ T := by
        rw [Iso.inv_hom_id η₄]; bicategory
      _ = 𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ η₄.inv ≫ (η₄.hom ⊗≫ h₄ ◁ η₅.hom ▷ h₄' ⊗≫
            (h₄ ≫ h₅) ◁ c.inv ⊗≫ 𝟙 (h₄ ≫ h₅ ≫ h₃' ≫ h₂' ≫ h₁')) ⊗≫ T := by
        bicategory
      _ = 𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ η₄.inv ≫ η₁.hom ⊗≫ h₁ ◁ η₂.hom ▷ h₁' ⊗≫
            (h₁ ≫ h₂) ◁ η₃.hom ▷ (h₂' ≫ h₁') ⊗≫ (p.hom ≫ p.inv) ▷ (h₃' ≫ h₂' ≫ h₁') ⊗≫
            (h₁ ≫ h₂) ◁ η₃.inv ▷ (h₂' ≫ h₁') ⊗≫ h₁ ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
        rw [H]; dsimp only [T]; bicategory
      _ = 𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ η₄.inv ≫ η₁.hom ⊗≫ h₁ ◁ η₂.hom ▷ h₁' ⊗≫
            (h₁ ≫ h₂) ◁ (η₃.hom ≫ η₃.inv) ▷ (h₂' ≫ h₁') ⊗≫ h₁ ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ h₄ ◁ η₅.inv ▷ h₄' ⊗≫ η₄.inv ≫ η₁.hom ⊗≫ h₁ ◁ (η₂.hom ≫ η₂.inv) ▷ h₁' ⊗≫
            𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 w₅ ◁ (h₅ ◁ c.inv) ≫ κ₄.inv ▷ (h₅ ≫ (h₃' ≫ h₂') ≫ h₁')) ⊗≫ h₄' ◁ T ⊗≫
          𝟙 _ := by
      simp only [mateSquare, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
        Iso.trans_hom, Iso.symm_hom, T]
      bicategory
    _ = 𝟙 _ ⊗≫ κ₄.inv ▷ (h₅ ≫ h₅' ≫ h₄') ⊗≫ h₄' ◁ ((h₄ ≫ h₅) ◁ c.inv ≫ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (κ₄.inv ▷ ((h₅ ≫ h₅') ≫ h₄') ≫ (h₄' ≫ h₄) ◁ (η₅.inv ▷ h₄')) ⊗≫ h₄' ◁ η₄.inv ⊗≫
          h₄' ◁ η₁.hom ⊗≫ 𝟙 _ := by rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫ η₅.inv ▷ h₄' ⊗≫ (κ₄.inv ▷ h₄' ⊗≫ h₄' ◁ η₄.inv) ⊗≫ h₄' ◁ η₁.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [tri']; bicategory

end Plain

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (a b c d : C)

/-- The mate of the pentagonator along its first and its last associator. -/
def mate₁ := mateSquare (MC.assocUnitIso a b (MC.tensorObj c d))
  (MC.whiskerTensorRight (MC.assocCounitIso a b c).symm d).symm (MC.pentagonator.app a b c d)

/-- The mate of the pentagon of the right associators along its middle associators. -/
def mate₃ := mateSquare (MC.assocUnitIso a (MC.tensorObj b c) d)
  (MC.assocCounitIso a b (MC.tensorObj c d))
  (pentagonRightIso MC.pentagonator a b c d ≪≫ (α_ _ _ _).symm)

/-- The mate of the pentagon of the left associators along its middle associators. -/
def mate₅ := mateSquare (MC.assocUnitIso (MC.tensorObj a b) c d)
  (MC.assocCounitIso a (MC.tensorObj b c) d) (pentagonLeftIso MC.pentagonator a b c d).symm

/-- The mate of the inverse pentagonator along its two outer associators. -/
def mate₇ := mateSquare (MC.whiskerTensorLeft a (MC.assocUnitIso b c d))
  (MC.assocCounitIso (MC.tensorObj a b) c d)
  ((MC.pentagonator.app a b c d).symm ≪≫ (α_ _ _ _).symm)

/-- The first mate and the conjugate of the pentagonator cancel. -/
theorem mate₁_conjApp :
    𝟙 ((MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫ MC.assocInvApp a (MC.tensorObj b c) d) ≫
        (MC.assocApp a (MC.tensorObj b c) d ≫ MC.tensorHom (𝟙 a) (MC.assocApp b c d)) ≫
          MC.assocInvApp a b (MC.tensorObj c d)) ⊗≫
        (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫ MC.assocInvApp a (MC.tensorObj b c) d) ◁
          (mate₁ a b c d).inv ⊗≫
        (MC.pentagonator.conjApp a b c d).hom ▷ MC.assocApp (MC.tensorObj a b) c d ⊗≫
        MC.assocInvApp a b (MC.tensorObj c d) ◁ (MC.assocCounitIso (MC.tensorObj a b) c d).hom ⊗≫
        𝟙 (MC.assocInvApp a b (MC.tensorObj c d)) =
      𝟙 _ ⊗≫ (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ◁
          (MC.assocCounitIso a (MC.tensorObj b c) d).hom) ▷
          (MC.tensorHom (𝟙 a) (MC.assocApp b c d) ≫ MC.assocInvApp a b (MC.tensorObj c d)) ⊗≫
        (MC.whiskerTensorLeft a (MC.assocCounitIso b c d).symm).inv ▷
          MC.assocInvApp a b (MC.tensorObj c d) ⊗≫ 𝟙 _ := by
  have h := leftMate_conjApp MC.pentagonator a b c d
  have h₁ : (mate₁ (MC := MC) a b c d).hom = MC.pentagonator.leftMate a b c d ⊗≫ 𝟙 _ := by
    simp only [mate₁, mateSquare, Pentagonator.leftMate, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₂ : (mate₁ (MC := MC) a b c d).inv ⊗≫ MC.pentagonator.leftMate a b c d =
      (α_ _ _ _).hom := by
    have := (mate₁ (MC := MC) a b c d).inv_hom_id
    rw [h₁] at this
    calc
      _ = ((mate₁ a b c d).inv ≫ MC.pentagonator.leftMate a b c d ⊗≫ 𝟙 _) ≫ (α_ _ _ _).hom := by
        bicategory
      _ = _ := by rw [this, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫
            MC.assocInvApp a (MC.tensorObj b c) d) ◁ (mate₁ a b c d).inv ⊗≫
          ((MC.pentagonator.conjApp a b c d).hom ▷ MC.assocApp (MC.tensorObj a b) c d ⊗≫
          MC.assocInvApp a b (MC.tensorObj c d) ◁
            (MC.assocCounitIso (MC.tensorObj a b) c d).hom ⊗≫
          𝟙 (MC.assocInvApp a b (MC.tensorObj c d))) := by bicategory
    _ = 𝟙 _ ⊗≫ (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫
            MC.assocInvApp a (MC.tensorObj b c) d) ◁
          ((mate₁ a b c d).inv ⊗≫ MC.pentagonator.leftMate a b c d) ⊗≫
        (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ◁
          (MC.assocCounitIso a (MC.tensorObj b c) d).hom) ▷
          (MC.tensorHom (𝟙 a) (MC.assocApp b c d) ≫ MC.assocInvApp a b (MC.tensorObj c d)) ⊗≫
        (MC.whiskerTensorLeft a (MC.assocCounitIso b c d).symm).inv ▷
          MC.assocInvApp a b (MC.tensorObj c d) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [h₂]; bicategory

/-- The second mate and the conjugate of the pentagonator cancel. -/
theorem mate₃_conjApp :
    (mate₃ a b c d).inv ⊗≫
        (MC.pentagonator.conjApp a b c d).inv ▷ MC.tensorHom (MC.assocApp a b c) (𝟙 d) =
      𝟙 _ ⊗≫ (MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫ MC.assocInvApp a (MC.tensorObj b c) d) ◁
          (MC.whiskerTensorRight (MC.assocCounitIso a b c).symm d).hom ⊗≫ 𝟙 _ := by
  have h := rightMate_conjApp MC.pentagonator a b c d
  let Y := MC.tensorHom (𝟙 a) (MC.assocInvApp b c d) ≫ MC.assocInvApp a (MC.tensorObj b c) d
  let κ := MC.whiskerTensorRight (MC.assocCounitIso a b c).symm d
  have h₀ : (pentagonRightIso MC.pentagonator a b c d).hom =
      MC.pentagonator.rightMate a b c d := by
    simp only [pentagonRightIso, Pentagonator.rightMate, bicategoricalIsoComp, bicategoricalComp,
      Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have h₁ : (mate₃ a b c d).inv =
      𝟙 _ ⊗≫ Y ◁ κ.hom ⊗≫
        (MC.pentagonator.conjApp a b c d).hom ▷ MC.tensorHom (MC.assocApp a b c) (𝟙 d) ⊗≫
        𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ Y ◁ (κ.hom ≫ κ.inv) ⊗≫ (mate₃ a b c d).inv := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by
        rw [h]
        simp only [mate₃, mateSquare, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom, h₀, Y, κ]
        bicategory
  rw [h₁]
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ κ.hom ⊗≫ ((MC.pentagonator.conjApp a b c d).hom ≫
          (MC.pentagonator.conjApp a b c d).inv) ▷ MC.tensorHom (MC.assocApp a b c) (𝟙 d) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The third mate is the conjugate of the pentagonator, moved past an associator. -/
theorem mate₅_conjApp :
    𝟙 ((MC.tensorHom (𝟙 a) (MC.assocApp b c d) ≫ MC.assocInvApp a b (MC.tensorObj c d)) ≫
          MC.assocInvApp (MC.tensorObj a b) c d) ⊗≫
        MC.tensorHom (𝟙 a) (MC.assocApp b c d) ◁ (MC.pentagonator.conjApp a b c d).inv ⊗≫
        (MC.whiskerTensorLeft a (MC.assocUnitIso b c d)).inv ▷
          (MC.assocInvApp a (MC.tensorObj b c) d ≫ MC.tensorHom (MC.assocInvApp a b c) (𝟙 d)) ⊗≫
        𝟙 (MC.assocInvApp a (MC.tensorObj b c) d ≫ MC.tensorHom (MC.assocInvApp a b c) (𝟙 d)) =
      (mate₅ a b c d).inv := by
  have h : (mate₅ a b c d).inv =
      𝟙 _ ⊗≫ (middleAssociators (a := a) (b := d) MC.pentagonator b c).hom := by
    simp only [mate₅, mateSquare, middleAssociators, bicategoricalIsoComp, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  rw [h, TwoTwo.middleAssociators_hom]
  bicategory

/-- The last mate and the conjugate of the pentagonator cancel. -/
theorem mate₇_conjApp :
    MC.assocApp a b (MC.tensorObj c d) ◁ (MC.pentagonator.conjApp a b c d).inv ⊗≫
        (mate₇ a b c d).inv ▷
          (MC.assocInvApp a (MC.tensorObj b c) d ≫ MC.tensorHom (MC.assocInvApp a b c) (𝟙 d)) ⊗≫
        (MC.assocInvApp (MC.tensorObj a b) c d ≫ MC.tensorHom (MC.assocApp a b c) (𝟙 d)) ◁
          (MC.assocUnitIso a (MC.tensorObj b c) d).inv ▷
            MC.tensorHom (MC.assocInvApp a b c) (𝟙 d) ⊗≫
        𝟙 (MC.assocInvApp (MC.tensorObj a b) c d ≫ MC.tensorHom (MC.assocApp a b c) (𝟙 d) ≫
          MC.tensorHom (MC.assocInvApp a b c) (𝟙 d)) =
      𝟙 (MC.assocApp a b (MC.tensorObj c d) ≫ MC.assocInvApp a b (MC.tensorObj c d) ≫
          MC.assocInvApp (MC.tensorObj a b) c d) ⊗≫
        (MC.assocUnitIso a b (MC.tensorObj c d)).inv ▷ MC.assocInvApp (MC.tensorObj a b) c d ⊗≫
        MC.assocInvApp (MC.tensorObj a b) c d ◁
          (MC.whiskerTensorRight (MC.assocUnitIso a b c) d).hom ⊗≫ 𝟙 _ := by
  have H := Adjunction.unit_conjugateEquiv
    ((MC.assocAdjunction (MC.tensorObj a b) c d).comp (MC.assocAdjunction a b (MC.tensorObj c d)))
    ((MC.tensorAdjunction (MC.assocAdjunction a b c) (Adjunction.id d)).comp
      ((MC.assocAdjunction a (MC.tensorObj b c) d).comp
        (MC.tensorAdjunction (Adjunction.id a) (MC.assocAdjunction b c d))))
    (MC.pentagonator.app a b c d).hom
  have h₀ : conjugateEquiv
    ((MC.assocAdjunction (MC.tensorObj a b) c d).comp (MC.assocAdjunction a b (MC.tensorObj c d)))
    ((MC.tensorAdjunction (MC.assocAdjunction a b c) (Adjunction.id d)).comp
      ((MC.assocAdjunction a (MC.tensorObj b c) d).comp
        (MC.tensorAdjunction (Adjunction.id a) (MC.assocAdjunction b c d))))
      (MC.pentagonator.app a b c d).hom = (MC.pentagonator.conjApp a b c d).inv := rfl
  have hu : ∀ x y z : C, (MC.assocAdjunction x y z).unit = (MC.assocUnitIso x y z).hom :=
    fun _ _ _ => rfl
  rw [h₀] at H
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    tensorAdjunction_id_left_unit a (MC.assocAdjunction b c d) (MC.assocUnitIso b c d) rfl,
    tensorAdjunction_id_right_unit d (MC.assocAdjunction a b c) (MC.assocUnitIso a b c) rfl,
    hu] at H
  refine core_mate₇ (MC.pentagonator.conjApp a b c d) (MC.pentagonator.app a b c d) _ _ _
    (MC.assocUnitIso (MC.tensorObj a b) c d) _ _
    (MC.assocAdjunction (MC.tensorObj a b) c d).right_triangle ?_
  refine Eq.trans ?_ ((congrArg (fun z => z ⊗≫ 𝟙 _) H).trans ?_)
  · bicategory
  · bicategory

end FurtherProofs.EmergentFermions.ThreeOne

end
