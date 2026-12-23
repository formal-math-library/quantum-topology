/-
The signs of the cube of smoothings given by an order of the crossings.
-/
import Canon.Khovanov.SignAssignment
import Canon.Lemmas.KhovanovR3.SwapSign

/-!
# Signs from an order of the crossings

The standard signs of the cube of smoothings read through a permutation of the crossings count
the crossings that come earlier in the order and carry the 1-smoothing; they are a sign
assignment.

## Main results

* `KhovanovB.isSignAssignment_of_order`
-/

namespace KhovanovB

open Diagram

/-- For an order `π` of the crossings the signs `-1` to the number of earlier crossings with the
1-smoothing are a sign assignment. -/
theorem isSignAssignment_of_order (D : PD) (π : Equiv.Perm (Fin D.numCrossings)) :
    IsSignAssignment D fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
      (-1 : ℤ) ^ (Finset.univ.filter fun k => π k < π c ∧ s k = true).card := by
  have key : ∀ (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings),
      (-1 : ℤ) ^ (Finset.univ.filter fun k => π k < π c ∧ s k = true).card =
        KhovanovR3.pullSign π s c := by
    intro s c
    unfold KhovanovR3.pullSign CubeCommutes.edgeSign
    congr 1
    exact Finset.card_equiv π fun k => by simp
  refine ⟨fun s c => neg_one_pow_eq_or ℤ _, fun s c c' hne hc hc' => ?_⟩
  simp only [key]
  exact KhovanovR3.pullSign_antisymm π s c c' hne hc hc'

end KhovanovB
