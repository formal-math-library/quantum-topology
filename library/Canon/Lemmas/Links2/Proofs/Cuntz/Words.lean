import Canon.Lemmas.Cuntz.Basic
import Canon.Published2.CuntzWords

/-!
# The Cuntz isometries on infinite words

The proofs about Cuntz algebras use operators that remove or prepend a letter of an infinite word.
They are the official Cuntz isometries and their adjoints, for every alphabet.

## Main results

* `ann_eq_strip`, `gen_eq_prepend`.
-/

namespace Published2.Links.Cuntz

variable {ι : Type*}

/-- For every alphabet and every letter, the operator of the proofs that removes a leading letter is
the official adjoint Cuntz isometry. -/
theorem ann_eq_strip (i : ι) : _root_.Cuntz.ann i = CuntzWords.strip i := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (_root_.Cuntz.cons_injective i).tsum_eq
    (f := fun w => inner ℂ (f w) ((CuntzWords.prepend i).toContinuousLinearMap g w))]
  · exact tsum_congr fun x => by simp [CuntzWords.prepend]
  · refine fun w hw => ⟨_root_.Cuntz.tail w, ?_⟩
    by_contra h
    have h0 : w 0 ≠ i := fun h0 => h (by simp [← h0])
    exact hw (by simp [CuntzWords.prepend, h0])

/-- For every alphabet and every letter, the operator of the proofs that prepends a letter is the
official Cuntz isometry. -/
theorem gen_eq_prepend (i : ι) :
    _root_.Cuntz.gen i = (CuntzWords.prepend i).toContinuousLinearMap := by
  rw [_root_.Cuntz.gen, ann_eq_strip, CuntzWords.strip, ContinuousLinearMap.adjoint_adjoint]

end Published2.Links.Cuntz
