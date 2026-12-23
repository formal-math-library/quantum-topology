/-
The squares of the braiding of the Drinfeld centre as pastings.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# The squares of the braiding of the centre

The square of the braiding of the Drinfeld centre at two 1-morphisms is the naturality square of a
half-braiding, pasted with the cell of a 1-morphism of the centre.

## Main result

* `FurtherProofs.EmergentFermions.legsComm_crossSquare`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a a' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'}

/-- The square of a braiding is the square of the half-braiding at the 1-morphism that is passed,
pasted with the cell. -/
theorem legsComm_crossSquare (n : FamilySquares S h) {f : a ⟶ a'} (γ : CellOver S h h' f)
    {x x' : M} (g : x ⟶ x') :
    LegsComm (sqVPaste (n g) (γ x')) (crossSquare n γ g)
      ((tensorator S.tensor (𝟙 a) f g (𝟙 x')).hom ≫ S.tensor.map₂ ((λ_ f).hom ×ₘ (ρ_ g).hom))
      ((tensorator S.tensor g (𝟙 x') (𝟙 a) f).hom ≫
        S.tensor.map₂ ((ρ_ g).hom ×ₘ (λ_ f).hom)) := by
  show (S.tensorHomIso (λ_ f).symm (ρ_ g).symm ≪≫ (tensorator S.tensor (𝟙 a) f g (𝟙 x')).symm).inv
    ▷ _ ≫ (whiskerRightIso _ _ ≪≫ _).hom = _
  rw [Iso.trans_hom, whiskerRightIso_hom, inv_hom_whiskerRight_assoc]
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rfl

end FurtherProofs.EmergentFermions

end
