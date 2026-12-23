/-
Fusion 2-categories as boundaries of topological orders.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Nondegenerate
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.UniqueCentre

/-!
# Boundaries of topological orders

Every fusion 2-category has a Drinfeld centre, its half-braided objects, and this is a topological
order. Braided equivalence with an order that has a gapped boundary is symmetric.

* `FurtherProofs.EmergentFermions.exists_topologicalOrder`: the topological order.
* `FurtherProofs.EmergentFermions.TopologicalOrder.areBraidedEquivalent_symm`: symmetry.
-/

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {D : Type 1} [Bicategory.{0, 1} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, CategoryTheory.Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Every fusion 2-category is the boundary of a topological order.** -/
theorem exists_topologicalOrder (hD : IsFusionTwoCategory ℂ MD) :
    ∃ A : TopologicalOrder, IsLinearDrinfeldCentre A.braiding ℂ MD := by
  have L := centreLaws_of_isFusionTwoCategory hD
  let _ := preadditiveHalfBraided hD.isLinear
  let _ := linearHalfBraided hD.isLinear
  have h := L.isLinearDrinfeldCentre hD.isLinear
  exact ⟨⟨⟨HalfBraided MD, _, L.braided, isFusionTwoCategory_of_isLinearDrinfeldCentre hD h⟩,
    CentreNondegenerate.isNondegenerate_of_isLinearDrinfeldCentre hD h⟩, h⟩

/-- Braided equivalence with a topological order that has a gapped boundary is symmetric. -/
theorem TopologicalOrder.areBraidedEquivalent_symm {A B : TopologicalOrder}
    (hB : HasGappedBoundary B.braiding) (h : AreBraidedEquivalent ℂ A.braiding B.braiding) :
    AreBraidedEquivalent ℂ B.braiding A.braiding := by
  obtain ⟨C, _, _, _, MC, hC, hB⟩ := hB
  exact areBraidedEquivalent_of_isLinearDrinfeldCentre hC hB
    (isLinearDrinfeldCentre_of_areBraidedEquivalent hC hB h)

end FurtherProofs.EmergentFermions
