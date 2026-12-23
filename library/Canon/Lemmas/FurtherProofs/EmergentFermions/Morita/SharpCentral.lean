/-
Half-braided endofunctors over the endofunctors, as a central homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpHexagonSecond
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpLiftAssoc

/-!
# Half-braided endofunctors as a central homomorphism

Half-braided endofunctors of a module 2-category are module 2-functors over the endofunctors, and
these are half-braided as well. This is compatible with tensor products, and it carries the braiding
to the half-braidings.

* `FurtherProofs.EmergentFermions.sharpCentral`: the central homomorphism.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- The cells over the endofunctors lift half-braided endofunctors to half-braided objects. -/
theorem liftLaws_sharp : LiftLaws (sharpHomomorphism L).toMonoidalHomomorphismData
    (fun X => sharpBraiding X) (fun f => sharpCell f) (fun X Y => sharpLift L X Y) where
  cell_natural := sharpCell_natural
  cell_monoidal := sharpCell_monoidal
  cell_map₂ := sharpCell_map₂
  cell_id := sharpCell_id
  cell_comp := sharpCell_comp
  tensorLift_natural := sharpLift_natural L
  tensorLift_monoidal := sharpLift_monoidal L
  tensorLift_square := sharpLift_square L
  tensorLift_assoc := sharpLift_assoc L

/-- **Half-braided endofunctors over the endofunctors, as a central homomorphism.** -/
def sharpCentral : CentralHomomorphism L.braided (OppEnd.monoidal k (evalModule k A)) :=
  .mk (sharpHomomorphism L) sharpBraiding sharpCell sharpCell_natural sharpCell_monoidal
    sharpCell_map₂ sharpCell_id sharpCell_comp (sharpLift L) (sharpLift_natural L)
    (sharpLift_monoidal L) (sharpLift_square L) (sharpLift_assoc L) (liftLaws_sharp L).liftsUnit
    (sharpBraidCell L) (sharpBraidCell_naturality L) (sharpBraidCell_comm L) (sharp_hexagon₁ L)
    (sharp_hexagon₂ L)

end FurtherProofs.EmergentFermions

end
