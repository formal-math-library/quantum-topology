/-
The pairing of the modified trace on weight modules, in the proofs and officially.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.TurnValue
import Canon.Published2.ModifiedTrace.Pairing

/-!
# The pairing of the modified trace on weight modules

The proofs cut a ribbon graph, coloured by weight modules over unrolled quantum `sl(2)`, along a
line and pair the two halves by the modified trace.  This is the official pairing of the modified
trace.

## Main results

* `Published2.Links.ModifiedTrace.cutPairing_eq`: the pairings agree.
-/

noncomputable section

open CategoryTheory Canon Canon.UnrolledWeightModule

namespace Published2.Links.ModifiedTrace

variable {r : ℕ} [r.AtLeastTwo] {κ : Type*} {σ : κ → UnrolledWeightModule r}
  {u : List (TangleEnd κ)}

/-- **The pairing at a line.**  For every list `u` of coloured ends whose module lies in the ideal
of the modified trace, the pairing of the morphisms from the unit with the morphisms to the unit is
the official pairing of the modified trace. -/
theorem cutPairing_eq (hU : rightIdealGeneratedBy (idealGenerator r) (endsObject σ u)) :
    SpaceRibbonGraph.cutPairing hU =
      Published2.ModifiedTrace.pairing (I := ModifiedTrace.rightIdealOf (idealGenerator r))
        (fun P => typicalTrace r P.obj P.property) ⟨endsObject σ u, hU⟩ (endsObject σ []) :=
  rfl

end Published2.Links.ModifiedTrace
