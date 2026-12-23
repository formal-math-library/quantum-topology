import Canon.Bridge.Proofs.Clasper.SlabCommutator.CableBraid
import Canon.Lemmas.Links2.Proofs.Braid.StrandCable

/-!
# The doubling of a strand of a pure braid

The proofs double one strand of a pure braid, which is a homomorphism of pure braid groups.
Officially a strand is doubled by the cabled word in which it has the label `2`.

## Main results

* `Published2.Links.StrandCable.groupEquiv_cableWord_eq_doubleStrand`: the two doublings agree.
-/

open KnotsQuivers (labelledCableWord)
open Published3.Links.StrandBundle (sum_update cableWord_eq_map_cast)

namespace Published2.Links.StrandCable

/-- **The doubling of a strand of a pure braid is the official cabled word** with the label `2` on
this strand and `1` on all others, for every strand and every word of the braid. -/
theorem groupEquiv_cableWord_eq_doubleStrand {m : ℕ} (p : Fin (m + 1))
    (x : Canon.BraidGroup.pureBraidGroup (m + 1)) {w : List (Fin (m + 1 - 1) × Bool)}
    (hw : Bridge.Braid.groupEquiv (m + 1) (_root_.Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      x) :
    Bridge.Braid.groupEquiv (m + 2) (_root_.Braid.BraidGroup.mk (m + 2) (FreeGroup.mk
      ((labelledCableWord (Function.update 1 p 2) w).map fun x =>
        (Fin.cast (congrArg (· - 1) (sum_update (by omega) _)) x.1, x.2)))) =
      Canon.BraidGroup.doubleStrand p x := by
  rw [groupEquiv_mk] at hw
  obtain ⟨x, hx⟩ := x
  obtain rfl : Canon.BraidGroup.ofWord w = x := hw
  have hp : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) p = p :=
    DFunLike.congr_fun (MonoidHom.mem_ker.1 hx) p
  rw [groupEquiv_mk, Canon.BraidGroup.coe_doubleStrand p (by omega) hx, cableWord_eq_map_cast, hp]

end Published2.Links.StrandCable
