/-
The point particles of a topological order.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Supergroup
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic

/-!
# Point particles of topological orders

The point particles of a topological order form a symmetric fusion category. So they are the
representations of a finite supergroup `(G, ε)`, and they are emergent fermions exactly when `ε` is
not the unit of `G`.

* `FurtherProofs.EmergentFermions.exists_hasPointParticles`: the supergroup.
* `FurtherProofs.EmergentFermions.hasEmergentFermions_iff_isFermionic`: the criterion.
-/

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

/-- **The point particles of a topological order are those of a finite supergroup.** -/
theorem exists_hasPointParticles (A : TopologicalOrder) :
    ∃ S : FiniteSupergroup.{0}, HasPointParticles ℂ A.monoidal S :=
  have := A.isFusionTwoCategory.isLinear.toLocallyLinear
  exists_hasPointParticles_of_isFusion A.braiding (isFusion_endUnit A.isFusionTwoCategory)

/-- A topological order whose point particles are those of a finite supergroup has emergent fermions
exactly when the supergroup is fermionic. -/
theorem hasEmergentFermions_iff_isFermionic {A : TopologicalOrder} {S : FiniteSupergroup.{0}}
    (h : HasPointParticles ℂ A.monoidal S) : HasEmergentFermions ℂ A.monoidal ↔ S.IsFermionic :=
  (and_iff_right (by have := A.isFusionTwoCategory; tauto)).trans
    (hasFermionicPointParticles_iff_isFermionic h)

end FurtherProofs.EmergentFermions
