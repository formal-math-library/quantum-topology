/-
Emergent fermions are those of fusion 2-categories.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Fusion

/-!
# Emergent fermions of fusion 2-categories

Over an algebraically closed field of characteristic zero a monoidal 2-category with emergent
fermions is a fusion 2-category, also when it is given as a Drinfeld centre.

* `HigherFusion.hasEmergentFermions_iff`
-/

universe w w' v u

open CategoryTheory Bicategory

namespace HigherFusion

/-- **Emergent fermions are fermionic point particles of a fusion 2-category**, over an
algebraically closed field of characteristic zero. -/
theorem hasEmergentFermions_iff {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type u}
    [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [NeZero (2 : k)] (MB : MonoidalBicategory B) :
    HasEmergentFermions k MB ↔ IsFusionTwoCategory k MB ∧ HasFermionicPointParticles k MB :=
  and_congr_left fun _ => ⟨fun h => h.elim id fun ⟨_, _, _, _, _, _, _, _, hC, hZ⟩ =>
    FurtherProofs.EmergentFermions.isFusionTwoCategory_of_isLinearDrinfeldCentre hC hZ, Or.inl⟩

end HigherFusion
