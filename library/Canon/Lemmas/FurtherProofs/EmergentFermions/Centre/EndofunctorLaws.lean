import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.AssociatorMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CentreUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LawsTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.MonoidalityCompatible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.PentagonatorCompatible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCocycle

/-!
# The laws of the Drinfeld centre for endofunctors

The endofunctors of a module 2-category obey the laws of the Drinfeld centre, and so does every
connected fusion 2-category, as it is equivalent to such endofunctors.

## Main results

* `FurtherProofs.EmergentFermions.centreLaws_oppEnd`: the laws.
* `FurtherProofs.EmergentFermions.centreLaws_of_connected`: the laws for a connected fusion
  2-category.
-/

universe w w' w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- **The endofunctors of a module 2-category obey the laws of the Drinfeld centre.** -/
theorem centreLaws_oppEnd {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
    {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
    (A : ModuleTwoCategory MC M) : CentreLaws (OppEnd.monoidal k A) where
  cocycle h g x y z := cocycle_tensorMonoidality_oppEnd k A h g x y z
  associator := associatorCell_cellMonoidal_oppEnd k A
  cellCompatible_pentagonator := pentagonator_cellCompatible_oppEnd k A
  exists_unit := exists_centreUnit_oppEnd k A
  braiding h g := braidingCell_cellMonoidal_oppEnd k A h g
  cellCompatible_monoidality := monoidality_cellCompatible_oppEnd k A
  braidingCell_composite := braidingCell_composite_oppEnd k A

/-- **A connected fusion 2-category obeys the laws of the Drinfeld centre.** -/
theorem centreLaws_of_connected {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {D : Type u}
    [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    {MD : MonoidalBicategory D} (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ d : D, ¬ Limits.IsZero (𝟙 d) →
      ∃ f : MD.tensorUnit.unit ⟶ d, ¬ Limits.IsZero f) : CentreLaws MD := by
  obtain ⟨C, _, _, _, MC, -, _, _, h, he⟩ := exists_areMonoidallyEquivalent_oppEnd hD hconn
  have := h.isLinear.toLocallyLinear
  exact centreLaws_of_areMonoidallyEquivalent k he
    (centreLaws_oppEnd k (ModuleTwoCategory.regular MC))

end FurtherProofs.EmergentFermions

end
