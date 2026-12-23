/-
Operators with the laws of the heat equation exist.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Connection
import Canon.Lemmas.FurtherProofs.LaszloHitchin.MovingOperator

/-!
# The operators of the heat equation exist

The operators that give the derivatives of the sections of moving vacua, over neighbourhoods of the
points of Teichmüller space, are glued to operators with the laws of the heat equation.

## Main result

* `LaszloHitchin.exists_hasHeatLaws`
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
  FurtherProofs.LaszloSection

namespace LaszloHitchin

/-- **Operators with the laws of the heat equation exist** at every level, for degree zero. -/
theorem exists_hasHeatLaws {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+) :
    ∃ u, HasHeatLaws Q k u := by
  obtain ⟨M, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  refine exists_hasHeatLaws_of_isOperatorAt C fun y₀ i => ?_
  obtain ⟨W, κ, hy₀, hκ⟩ :=
    exists_comparisonFamily Q hN C.isTeichmullerPoint_lift C.contDiff_lift y₀
  obtain ⟨W₀, v, ℓ, U, hW₀, hy, -, -, hU, -, hUs⟩ :=
    exists_isOperatorAt_isVelocityAt C.contDiff_lift hκ (EuclideanSpace.single i 1) hy₀
  exact ⟨W₀, U k, hW₀, hy, hU k, hUs k⟩

end LaszloHitchin
