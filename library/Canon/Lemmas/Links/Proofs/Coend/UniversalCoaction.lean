/-
The coaction of the coend of `L ⊗ ᘁL` is the universal coaction of the coend of `Yᘁ ⊗ Y`.
-/
import Canon.Lemmas.TensorCat.Shimizu.CentrePairing
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Published3.Category.UniversalCoaction

/-!
# The universal coaction of a coend

Let `F` be the coend of the objects `L ⊗ ᘁL` in a rigid monoidal category, with the components
`j_L`.  For `L = Yᘁ` it is the coend of the objects `Yᘁ ⊗ Y`, so that `Published3.universalCoaction`
is a natural transformation `δ_Y : Y ⟶ Y ⊗ F`.  A proof in the library uses the morphisms
`TensorCat.dualCoaction j L : ᘁL ⟶ ᘁL ⊗ F`.

## Main results

* `Published.Links.UniversalCoaction.dualCoaction_eq_app`: they are the values of `δ` at the objects
  `ᘁL`.
* `Published.Links.UniversalCoaction.app_eq`: conversely, they give `δ` at every object, since each
  object is isomorphic to a dual one.
-/

universe v u

namespace Published.Links.UniversalCoaction

open CategoryTheory MonoidalCategory TensorCat
open Published3 (universalCoaction)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] {F : C}

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- **The coaction on a left dual object** is the value of the universal coaction there. -/
theorem dualCoaction_eq_app {j : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (h : IsDualCoend (𝟭 C) F j) (L : C) :
    dualCoaction j L = (universalCoaction (isRightDualCoend_toRightCoendLeg h)).app (ᘁL : C) := by
  have hη : η_ (ᘁL : C) L ≫ (ᘁL : C) ◁ (rightDualOfLeftDualIso L).inv =
      η_ (ᘁL : C) ((ᘁL : C)ᘁ) := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (ᘁL : C) (ᘁL : C) ⟨((ᘁL : C)ᘁ : C)⟩ ⟨L⟩ (𝟙 _)
    rw [id_whiskerRight, Category.comp_id] at this
    exact this
  have hj : j L = (rightDualOfLeftDualIso L).inv ▷ (ᘁL : C) ≫ toRightCoendLeg j (ᘁL : C) :=
    (congrFun (toLeftCoendLeg_toRightCoendLeg h.1) L).symm
  change _ = (λ_ (ᘁL : C)).inv ≫ η_ (ᘁL : C) ((ᘁL : C)ᘁ) ▷ (ᘁL : C) ≫ (α_ _ _ _).hom ≫
    (ᘁL : C) ◁ toRightCoendLeg j (ᘁL : C)
  rw [dualCoaction, hj, ← hη]
  monoidal

/-- **The universal coaction on any object** comes from the coaction on a left dual object. -/
theorem app_eq {i : ∀ Y : C, (Yᘁ : C) ⊗ Y ⟶ F} (h : IsRightDualCoend F i) (Y : C) :
    (universalCoaction h).app Y = (leftDualOfRightDualIso Y).inv ≫
      dualCoaction (toLeftCoendLeg i) (Yᘁ : C) ≫ (leftDualOfRightDualIso Y).hom ▷ F := by
  have hi := toRightCoendLeg_toLeftCoendLeg h.dinatural
  have e := dualCoaction_eq_app h.isDualCoend_toLeftCoendLeg (Yᘁ : C)
  have : (universalCoaction (isRightDualCoend_toRightCoendLeg h.isDualCoend_toLeftCoendLeg)) =
      universalCoaction h := by
    congr
  rw [e, this, Iso.eq_inv_comp]
  exact (universalCoaction h).naturality (leftDualOfRightDualIso Y).hom

end Published.Links.UniversalCoaction
