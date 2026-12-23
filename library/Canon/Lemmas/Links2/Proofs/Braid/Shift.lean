import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Plain
import Canon.Published3.Braid.Shift

/-!
# Braids among straight strands

The proofs move a braid `k` places to the right among straight strands by the homomorphism
`Canon.BraidGroup.shift`, and a word two places to the right among two more places at each side by
`Canon.BraidWord.Finger.shiftTwo`. Both are the official shift of braids.

## Main results

* `Published2.Links.Braid.groupEquiv_shift`: the two shifts of braids agree.
* `Published2.Links.Braid.ofWord_shiftTwo_eq`: the braid of a moved word is the shifted braid.
-/

namespace Published2.Links.Braid

/-- The shift of braids of the proofs is the official one. -/
theorem groupEquiv_shift {k n a : ℕ} (h : a + k ≤ n) (b : _root_.Braid.BraidGroup k) :
    Bridge.Braid.groupEquiv n (Published3.Braid.shift a h b) =
      Canon.BraidGroup.shift a h (Bridge.Braid.groupEquiv k b) :=
  DFunLike.congr_fun (_root_.Braid.BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv n).toMonoidHom.comp (Published3.Braid.shift a h))
    (ψ := (Canon.BraidGroup.shift a h).comp (Bridge.Braid.groupEquiv k).toMonoidHom) fun i => by
      simp [Published3.Braid.shift]) b

/-- **A word moved two places to the right.** Its braid is the official shift, by two strands, of
the braid of the word, with two more straight strands on the right. -/
theorem ofWord_shiftTwo_eq {m : ℕ} (w : Canon.BraidWord m) :
    Canon.BraidGroup.ofWord (Canon.BraidWord.Finger.shiftTwo w) =
      Bridge.Braid.groupEquiv (m + 4) (Published3.Braid.shift 2 (by omega)
        ((Bridge.Braid.groupEquiv m).symm (Canon.BraidGroup.ofWord w))) := by
  rw [groupEquiv_shift, MulEquiv.apply_symm_apply, Canon.BraidWord.Finger.ofWord_shiftTwo]

end Published2.Links.Braid
