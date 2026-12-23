import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links2.Proofs.Braid.StrandCable

/-!
# The doubling of the strand of a braid that ends last

The proofs double the strand of a braid that ends at the last place, for all braids and not only
pure ones.  Officially this is the cabled word in which this strand has the label `2`.

## Main results

* `Published2.Links.StrandCable.groupEquiv_cableWord_eq_doubleLast`: the two doublings agree.
-/

open Function
open KnotsQuivers (labelledCableWord)
open Published3.Links.StrandBundle (sum_update)

namespace Published2.Links.StrandCable

/-- **The doubling of the strand that ends last is the official cabled word** with the label `2` on
this strand and `1` on all others, for every word of every braid.  The labels belong to the places
at the top, where the strand starts at the place given by the permutation of the braid. -/
theorem groupEquiv_cableWord_eq_doubleLast (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    Bridge.Braid.groupEquiv (m + 2) (_root_.Braid.BraidGroup.mk (m + 2) (FreeGroup.mk
      ((labelledCableWord (update 1 (_root_.Braid.BraidGroup.toPerm (m + 1)
        (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) (Fin.last m)) 2) w).map fun x =>
          (Fin.cast (congrArg (· - 1) (sum_update (by omega) _)) x.1, x.2)))) =
      Canon.BraidGroup.doubleLast m (Bridge.Braid.groupEquiv (m + 1)
        (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) := by
  rw [groupEquiv_mk, groupEquiv_mk, Canon.BraidGroup.doubleLast_ofWord, bundleWord_eq,
    ← _root_.Braid.toPerm_groupEquiv, groupEquiv_mk]

end Published2.Links.StrandCable
