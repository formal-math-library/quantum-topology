/-
Topological orders with emergent fermions have a boundary whose point particles are fermionic.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.SmallBoundary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.SuperUnit

/-!
# Fermionic boundaries

A topological order with a gapped boundary is the Drinfeld centre of a fusion 2-category whose point
particles have at most two dimensions. If the order has emergent fermions, then so have these point
particles.

* `FurtherProofs.EmergentFermions.exists_fermionic_boundary`: the boundary.
-/

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

/-- **A topological order with emergent fermions and a gapped boundary is the Drinfeld centre of a
fusion 2-category whose point particles are super vector spaces.** -/
theorem exists_fermionic_boundary {A : TopologicalOrder} (hb : HasGappedBoundary A.braiding)
    (hA : HasEmergentFermions ℂ A.monoidal) :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
      IsFusionTwoCategory ℂ MD ∧ IsLinearDrinfeldCentre A.braiding ℂ MD ∧
      ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
        HasPointParticles ℂ MD S := by
  obtain ⟨C, _, _, _, MC, hC, hZ⟩ := hb
  obtain ⟨D, _, _, _, _, MD, hD, hZ', h2, -⟩ := exists_small_boundary hC hZ
  obtain ⟨-, -, U, -, hU⟩ := id hZ'
  exact ⟨D, inferInstance, inferInstance, inferInstance, MD, hD, hZ',
    exists_hasPointParticles_of_FPdimCat_le_two hA.2 hD h2 U.toMonoidalHomomorphism hU⟩

end FurtherProofs.EmergentFermions
