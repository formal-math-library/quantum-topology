/-
Cells over an involution between half-braidings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# Involutive cells

Let `s` be an endomorphism of a half-braided object with `s ≫ s` isomorphic to the identity. A cell
over `s` at one object is involutive if its composite with itself is the identity cell.

* `FurtherProofs.EmergentFermions.compCellAt`: composites of single cells.
* `FurtherProofs.EmergentFermions.IsInvolutive`: involutive cells.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' a'' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}

/-- The composite of two cells at one object. -/
def compCellAt {f : a ⟶ a'} {g : a' ⟶ a''} {y : D} (γ : CellAt h h' f y) (δ : CellAt h' h'' g y) :
    CellAt h h'' (f ≫ g) y :=
  whiskerRightIso (rightComp f g y) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ δ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (leftComp y f g).symm

/-- A cell over an endomorphism `s` whose composite with itself is the identity cell along
`μ : s ≫ s ≅ 𝟙`. -/
def IsInvolutive {s : a ⟶ a} (μ : s ≫ s ≅ 𝟙 a) {y : D} (γ : CellAt h h s y) : Prop :=
  rightMap₂ μ.hom y ▷ h y ≫ (idCell h y).hom = (compCellAt γ γ).hom ≫ h y ◁ leftMap₂ y μ.hom

end FurtherProofs.EmergentFermions
