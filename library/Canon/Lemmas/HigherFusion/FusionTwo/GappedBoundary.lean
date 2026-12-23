/-
Topological orders with a gapped boundary.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TwistedGaugeTheory
import Canon.Lemmas.HigherFusion.FusionTwo.BraidedEquivalenceRefl
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Boundary

/-!
# Topological orders with a gapped boundary

A braided monoidal 2-category over `ℂ` has a gapped boundary when it is the Drinfeld centre of a
fusion 2-category.  Then it is a topological order.

## Main results

* `HigherFusion.hasGappedBoundary_iff_exists_topologicalOrder`: the braided monoidal 2-categories
  with a gapped boundary are the topological orders with one.
* `HigherFusion.hasGappedBoundary_of_hasTannakianPointParticles`: an order all of whose point
  particles are bosons has a gapped boundary.
-/

open CategoryTheory Bicategory

namespace HigherFusion

/-- **The bulk of a boundary is a topological order**: a braided monoidal 2-category has a gapped
boundary exactly when it is equivalent to a topological order with one. -/
theorem hasGappedBoundary_iff_exists_topologicalOrder {Z : Type 1} [Bicategory.{0, 1} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Bz : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors} :
    HasGappedBoundary Bz ↔ ∃ A : TopologicalOrder,
      HasGappedBoundary A.braiding ∧ AreBraidedEquivalent ℂ Bz A.braiding := by
  refine ⟨fun h => ?_, fun ⟨A, ⟨C, _, _, _, MC, hC, h⟩, hA⟩ => ⟨C, _, _, _, MC, hC,
    FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_areBraidedEquivalent hC h hA⟩⟩
  have ⟨_, _, _, _, _, hC, hZ⟩ := h
  exact ⟨⟨⟨Z, MZ, Bz,
    FurtherProofs.EmergentFermions.isFusionTwoCategory_of_isLinearDrinfeldCentre hC hZ⟩,
    CentreNondegenerate.isNondegenerate_of_isLinearDrinfeldCentre hC hZ⟩, h,
    areBraidedEquivalent_refl ℂ _ _⟩

/-- **Orders without fermions have a gapped boundary**: if all point particles of a topological
order are bosons, it is the centre of the 2-vector spaces graded by a finite group, with a twisted
associator. -/
theorem hasGappedBoundary_of_hasTannakianPointParticles (A : TopologicalOrder)
    (h : HasTannakianPointParticles ℂ A.monoidal) : HasGappedBoundary A.braiding :=
  let ⟨G, _, _, _, hω, h⟩ := FarTopology.Fusion.exists_centre_gradedTwoVect A.monoidal A.braiding
    A.isFusionTwoCategory A.isNondegenerate h
  ⟨GradedTwoVect ℂ G, inferInstance, fun _ _ => inferInstance, fun _ _ => inferInstance,
    GradedTwoVect.monoidal _ hω, GradedTwoVect.isFusionTwoCategory _ hω, h⟩

end HigherFusion
