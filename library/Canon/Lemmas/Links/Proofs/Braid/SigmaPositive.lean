import Canon.Lemmas.Braid.Dehornoy.CoxeterBraidGroup
import Canon.Lemmas.Links.Proofs.Braid.Words
import Canon.Other.Proofs.Braid.Dehornoy

/-!
# Sigma-positive words and braids in the presentations of the braid group

The library holds the braid group on `n` strands as `Canon.BraidGroup n` and `Braid.BraidGroup n`,
both by Artin's presentation, and as `BraidGroup n`, the braid group of the Coxeter matrix of
type `A`. The isomorphisms that keep the generators carry the `σ`-positive and the `σ`-negative
braids to each other.

## Main results

* `Published.Links.Braid.isSigmaPositiveWord_iff`: the `σᵢ`-positive words agree.
* `Published.Links.Braid.isSigmaPositive_groupEquiv`,
  `Published.Links.Braid.isSigmaNegative_groupEquiv`: the braids agree.
* `Published.Links.Braid.isSigmaPositiveAt_coxeterEquiv`,
  `Published.Links.Braid.isSigmaNegativeAt_coxeterEquiv`: the braids agree for each index.
-/

namespace Published.Links.Braid

variable {n : ℕ}

/-- The words that are positive at `i` in the sense of `Canon.IsSigmaPositiveWord` are those that
are so in the sense of `Braid.IsSigmaPositiveWord`: all letters have index at least `i`, the letter
`σᵢ` occurs and its inverse does not. -/
theorem isSigmaPositiveWord_iff (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Canon.IsSigmaPositiveWord i w ↔ _root_.Braid.IsSigmaPositiveWord i w := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun hi => ?_, fun l hl => (h l hl).1⟩,
    fun h l hl => ⟨h.2 l hl, fun hi => ?_⟩⟩
  · exact Bool.false_ne_true ((h _ hi).2 rfl)
  · obtain ⟨j, b⟩ := l
    obtain rfl : j = i := hi
    cases b
    · exact absurd hl h.1
    · rfl

/-- The braids that are positive at `i` in the sense of `Canon.BraidGroup.IsSigmaPositiveAt` are
those that are so in the sense of `BraidGroup.IsSigmaPositiveAt`, across the isomorphism
`coxeterEquiv` of the two braid groups, which keeps the generators. -/
theorem isSigmaPositiveAt_coxeterEquiv (i : Fin (n - 1)) (β : _root_.BraidGroup n) :
    Canon.BraidGroup.IsSigmaPositiveAt i (coxeterEquiv n β) ↔
      _root_.BraidGroup.IsSigmaPositiveAt i β :=
  exists_congr fun w => and_congr (isSigmaPositiveWord_iff i w)
    (by rw [← coxeterEquiv_ofWord, (coxeterEquiv n).injective.eq_iff])

/-- The braids that are negative at `i` in the sense of `Canon.BraidGroup.IsSigmaNegativeAt`, whose
inverses are positive at `i`, are those that are so in the sense of `BraidGroup.IsSigmaNegativeAt`,
which are given by negative words, across the isomorphism `coxeterEquiv` of the two braid groups,
which keeps the generators. -/
theorem isSigmaNegativeAt_coxeterEquiv (i : Fin (n - 1)) (β : _root_.BraidGroup n) :
    Canon.BraidGroup.IsSigmaNegativeAt i (coxeterEquiv n β) ↔
      _root_.BraidGroup.IsSigmaNegativeAt i β := by
  rw [_root_.BraidGroup.isSigmaNegativeAt_iff_inv, Canon.BraidGroup.IsSigmaNegativeAt, ← map_inv,
    isSigmaPositiveAt_coxeterEquiv]

/-- The isomorphism `Bridge.Braid.groupEquiv` carries the braid of a word, as the product of its
letters, to `Canon.BraidGroup.ofWord`. -/
theorem groupEquiv_prod (w : List (Fin (n - 1) × Bool)) :
    Bridge.Braid.groupEquiv n (w.map fun p => cond p.2 (_root_.Braid.BraidGroup.σ p.1)
      (_root_.Braid.BraidGroup.σ p.1)⁻¹).prod = Canon.BraidGroup.ofWord w := by
  rw [Canon.BraidGroup.ofWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  obtain ⟨i, b⟩ := a
  cases b <;> simp

/-- The positive braids in the sense of `Canon.BraidGroup.IsSigmaPositive` are those in the sense
of `Braid.BraidGroup.IsSigmaPositive`, across the isomorphism `Bridge.Braid.groupEquiv` of the two
braid groups, which keeps the generators. -/
theorem isSigmaPositive_groupEquiv (β : _root_.Braid.BraidGroup n) :
    Canon.BraidGroup.IsSigmaPositive (Bridge.Braid.groupEquiv n β) ↔ β.IsSigmaPositive :=
  exists_congr fun i => exists_congr fun w => and_congr (isSigmaPositiveWord_iff i w)
    (by rw [← groupEquiv_prod, (Bridge.Braid.groupEquiv n).injective.eq_iff])

/-- The negative braids in the sense of `Canon.BraidGroup.IsSigmaNegative` are those in the sense
of `Braid.BraidGroup.IsSigmaNegative`, across the isomorphism `Bridge.Braid.groupEquiv` of the two
braid groups, which keeps the generators. -/
theorem isSigmaNegative_groupEquiv (β : _root_.Braid.BraidGroup n) :
    Canon.BraidGroup.IsSigmaNegative (Bridge.Braid.groupEquiv n β) ↔ β.IsSigmaNegative := by
  rw [_root_.Braid.BraidGroup.IsSigmaNegative, ← isSigmaPositive_groupEquiv, map_inv]
  rfl

end Published.Links.Braid
