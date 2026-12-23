import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Links3.Proofs.Braid.StrandBundle
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidLevels

/-!
# The doubling of the last strand of a pure braid

The proofs double the last strand of a pure braid.  Officially this is the cabled word with the
label `2` on the last strand and `1` on all others.

## Main results

* `Published2.Links.StrandCable.bundleWord_eq`: words with the strand that ends last replaced by
  parallel strands.
* `Published2.Links.StrandCable.groupEquiv_cableWord`: the doubling of the last strand of a pure
  braid.
-/

open Function
open KnotsQuivers (labelledCableWord)
open Published3.Links.StrandBundle (sum_update cableWord_eq_map_cast)

namespace Published2.Links.StrandCable

variable {N M c : ℕ}

/-- The word with the strand that ends last replaced by `c` parallel strands. -/
theorem bundleWord_eq (c : ℕ) (w : Canon.BraidWord (M + 1)) :
    Canon.SlicedTangle.bundleWord c w = (labelledCableWord (update 1
      (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) (Fin.last M)) c) w).map fun x =>
        (Fin.cast (congrArg (· - 1) (sum_update (by omega) _)) x.1, x.2) :=
  cableWord_eq_map_cast _ _ w

/-- The isomorphism of the two braid groups keeps the braid of a word. -/
theorem groupEquiv_mk (w : List (Fin (N - 1) × Bool)) :
    Bridge.Braid.groupEquiv N (_root_.Braid.BraidGroup.mk N (FreeGroup.mk w)) =
      Canon.BraidGroup.ofWord w := by
  rw [_root_.Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  obtain ⟨i, b⟩ := l
  cases b <;> simp

/-- **The doubling of the last strand of a pure braid is the official cabled word** with the label
`2` on the last strand and `1` on all others. -/
theorem groupEquiv_cableWord (m : ℕ) (x : Canon.BraidGroup.pureBraidGroup (m + 1))
    {w : List (Fin (m + 1 - 1) × Bool)}
    (hw : Bridge.Braid.groupEquiv (m + 1) (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      x) :
    Bridge.Braid.groupEquiv (m + 2) (_root_.Braid.BraidGroup.mk (m + 2) (FreeGroup.mk
      ((labelledCableWord (update 1 (Fin.last m) 2) w).map fun x =>
        (Fin.cast (congrArg (· - 1) (sum_update (by omega) _)) x.1, x.2)))) =
      Canon.BraidGroup.pureDoubleLast m x := by
  rw [groupEquiv_mk] at hw
  have hx : Canon.BraidGroup.toPerm (x : Canon.BraidGroup (m + 1)) = 1 := MonoidHom.mem_ker.1 x.2
  have hp : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) (Fin.last m) = Fin.last m := by
    rw [hw, hx]
    rfl
  show _ = Canon.BraidGroup.doubleLast m x
  rw [groupEquiv_mk, ← hw, Canon.BraidGroup.doubleLast_ofWord, bundleWord_eq, hp]

end Published2.Links.StrandCable
