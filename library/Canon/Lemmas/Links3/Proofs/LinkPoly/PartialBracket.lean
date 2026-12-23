import Canon.Lemmas.LinkPoly.SublinkDivisibility
import Canon.Published3.LinkPoly.PartialBracket

/-!
# State sums over some of the crossings

The proofs of moves for the Kauffman bracket use state sums over a set of crossings of an abstract
diagram, given by its darts and two smoothings, in which a state prescribes what happens at the
other crossings.  On the darts of a link diagram these are the brackets of the partial smoothings,
up to the factor of the components without crossings.

## Main results

* `partialBracket_eq`: the bracket of a partial smoothing as such a state sum.
-/

open Diagram StateCircles

namespace Published3.Links.PartialBracket

/-- The **Kauffman bracket of a partial smoothing** of a link diagram, in which the crossings in `L`
are left and the others are smoothed as in the state `s`, is the abstract state sum over `L` for the
darts of the diagram and the same prescription elsewhere, times `-A ^ 2 - A ^ (-2)` for every
component without crossings. -/
theorem partialBracket_eq {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (L : Finset D.Crossing)
    (s : D.State) : partialBracket A D L s =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.loops *
        stateSumAt A D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
          (fun c => if s c then 1 else 0) L := by
  unfold partialBracket stateSumAt
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun T _ => L \ T) (fun T _ => L \ T)
    (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT))
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)) fun T hT => ?_
  have hT := Finset.mem_powerset.1 hT
  have hst : D.smooth (fun c => if c ∈ L then decide (c ∈ T) else s c) =
      triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst
        (liveState (fun c => if s c then 1 else 0) L (L \ T)) := by
    rw [PD.smooth_eq_statePairing, statePairing_eq_triPairing]
    refine congrArg _ (funext fun c => ?_)
    by_cases hc : c ∈ L <;> by_cases hcT : c ∈ T <;> cases hs : s c <;>
      simp [liveState, hc, hcT, hs]
  rw [PD.numCircles_eq, hst, pow_add, Finset.card_sdiff_of_subset hT,
    Nat.sub_sub_self (Finset.card_le_card hT)]
  ring

end Published3.Links.PartialBracket
