/-
The run of the drawing of the partner.
-/
import Canon.Lemmas.Knot.CompanionChain.PartnerMoves1
import Canon.Lemmas.Knot.CompanionChain.PartnerMoves2
import Canon.Lemmas.Knot.CompanionChain.PartnerMoves3
import Canon.Lemmas.Knot.CompanionChain.PartnerMoves4

/-!
# The run of the drawing of the partner

## Main results

* `Knot.CompanionChain.partner_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- All the moves of the run of the drawing of the partner. -/
def partnerSteps : List Step :=
  partnerSteps1 ++ partnerSteps2 ++ partnerSteps3 ++ partnerSteps4 ++
    partnerSteps5 ++ partnerSteps6 ++ partnerSteps7 ++ partnerSteps8

/-- **The run of the drawing of the partner is checked.** -/
theorem partner_run :
    run partnerSteps (scaleState 1000 [partnerPolygon]) = some partner8 := by
  simp only [partnerSteps, List.append_assoc]
  exact
    append_run partner_run1 <|
    append_run partner_run2 <|
    append_run partner_run3 <|
    append_run partner_run4 <|
    append_run partner_run5 <|
    append_run partner_run6 <|
    append_run partner_run7 <|
    partner_run8

end Knot.CompanionChain
