/-
The half twist on three strands is the Garside element.
-/
import Canon.Braid.Positive
import Canon.Lemmas.Burau.FaithfulThree

/-!
# The half twist on three strands

* `Published.Links.HalfTwistThree.halfTwistThree_eq_garside`: the half twist `Burau.halfTwistThree`
  of the faithfulness proof for three strands is `Braid.garside 3`.
-/

namespace Published.Links.HalfTwistThree

open Braid BraidGroup

/-- The Garside element on three strands, written out. -/
theorem garside_three : garside 3 = σ 1 * σ 0 * σ 1 := by
  simp [garside, descendingRun, List.finRange_succ]

/-- **The half twist on three strands.**  The braid `Burau.halfTwistThree` is the Garside element
`Braid.garside` of the braid group on three strands. -/
theorem halfTwistThree_eq_garside : Burau.halfTwistThree = garside 3 := by
  rw [garside_three, Burau.halfTwistThree]
  exact σ_braid rfl

end Published.Links.HalfTwistThree
