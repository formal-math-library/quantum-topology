import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Links3.Proofs.Braid.MirrorLetter
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.FullTwist
import Canon.Published3.Braid.HalfTwistWord

/-!
# Two words for the half twist

The words `Canon.BraidWord.halfTwistWord n` and `Published3.halfTwistWord n` represent the same
braid, the half twist of `n` strands, and each becomes the other when the generators are numbered
from the other end.

## Main results

In the namespace `Published3.Links.HalfTwistWord`:

* `halfTwistWord_eq_map_rev`: the two words.
* `ofWord_halfTwistWord`: their common braid.
* `signedHalfTwistWord_eq`: the words for the half twist in both senses.
-/

namespace Published3.Links.HalfTwistWord

/-- The two words for the half twist are the same up to the numbering of the generators from the
left or from the right. -/
theorem halfTwistWord_eq_map_rev (n : ℕ) :
    Canon.BraidWord.halfTwistWord n = (halfTwistWord n).map fun a => (a.1.rev, a.2) := by
  have h (k : Fin (n - 1)) :
      List.ofFn (fun i : Fin (n - 1 - k) => (⟨i, by omega⟩ : Fin (n - 1))) =
        ((List.finRange (n - 1)).filter (k ≤ ·)).reverse.map Fin.rev := by
    refine List.map_injective_iff.2 Fin.val_injective ?_
    have e : (((List.finRange (n - 1)).filter (k ≤ ·)).reverse.map Fin.rev).map Fin.val =
        (List.range' k (n - 1 - k)).reverse.map fun i => n - 1 - (i + 1) := by
      rw [← Braid.filter_le_finRange_map_val, ← List.map_reverse, List.map_map, List.map_map]
      exact List.map_congr_left fun i _ => Fin.val_rev i
    rw [e]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp at h₁ ⊢
    omega
  rw [Canon.BraidWord.halfTwistWord, halfTwistWord, List.map_flatMap, List.flatMap,
    List.ofFn_eq_map]
  refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
  have e := congrArg (List.map fun i => (i, true)) (h k)
  rw [List.map_ofFn, List.map_map] at e
  rw [List.map_map]
  exact e

/-- The words of the half twist in the one sense and in the other are the word of the half twist and
its formal inverse, up to the numbering of the generators from the left or from the right. -/
theorem signedHalfTwistWord_eq (n : ℕ) (b : Bool) :
    Canon.BraidWord.signedHalfTwistWord n b =
      (cond b (halfTwistWord n) (FreeGroup.invRev (halfTwistWord n))).map
        fun a => (a.1.rev, a.2) := by
  cases b
  · simp [Canon.BraidWord.signedHalfTwistWord, halfTwistWord_eq_map_rev, FreeGroup.invRev]
  · exact halfTwistWord_eq_map_rev n

/-- **The half twist.** Both words represent the half twist of `n` strands. -/
theorem ofWord_halfTwistWord (n : ℕ) :
    Canon.BraidGroup.ofWord (Canon.BraidWord.halfTwistWord n) =
      Bridge.Braid.groupEquiv n (Braid.BraidGroup.mk n (FreeGroup.mk (halfTwistWord n))) := by
  have h : Braid.BraidGroup.mk n (FreeGroup.mk (halfTwistWord n)) = Braid.garside n := by
    have e : halfTwistWord n = ((List.finRange (n - 1)).flatMap fun k =>
        ((List.finRange (n - 1)).filter (k ≤ ·)).reverse).map fun i => (i, true) := by
      rw [halfTwistWord, List.map_flatMap]
    rw [e, Braid.mk_map_true_eq_prod, Braid.garside, List.map_flatMap, List.flatMap,
      List.prod_flatten, List.map_map]
    rfl
  have e := MirrorLetter.groupEquiv_garsideFlip_ofWord (halfTwistWord n)
  rw [← Braid.groupEquiv_mk, MulEquiv.symm_apply_apply, h, garsideFlip, MulAut.conj_apply, inv_inv,
    inv_mul_cancel, one_mul] at e
  rw [halfTwistWord_eq_map_rev, h]
  exact e.symm

end Published3.Links.HalfTwistWord
