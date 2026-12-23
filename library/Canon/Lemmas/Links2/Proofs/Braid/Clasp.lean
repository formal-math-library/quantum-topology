import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# The clasps of a last strand and the generators of the pure braid group

`Canon.BraidWord.lastClasp i` is a word for the full twist of the strand `i` with a further last
strand. It spells the generator `Braid.PureBraidGroup.A` of the pure braid group for these two
strands, and every generator of that group is such a clasp with straight strands added.

## Main results

* `Published2.Links.Braid.ofWord_lastClasp`: the clasps are the generators of the last strand.
* `Published2.Links.Braid.inclusion_ofWord_lastClasp`: with straight strands added they are all
  generators.
-/

namespace Published2.Links.Braid

open Canon.BraidGroup (inclusion natGen toLast)
open _root_.Braid.PureBraidGroup (A generators)

variable {n : ℕ}

/-- A descending product of generators, in both versions of the braid group. -/
private theorem groupEquiv_segment {t : ℕ} (ht : t + 1 ≤ n) {j : ℕ} (hj : j ≤ t) :
    Bridge.Braid.groupEquiv n (((generators n).take t).drop j).reverse.prod =
      inclusion ht (toLast t j) := by
  induction hj using Nat.decreasingInduction with
  | self => simp [Canon.BraidGroup.toLast_of_le, List.drop_eq_nil_of_le]
  | of_succ j hj ih =>
    have hlen : j < ((generators n).take t).length := by simp; omega
    rw [List.drop_eq_getElem_cons hlen, List.reverse_cons, List.prod_append, map_mul, ih,
      Canon.BraidGroup.toLast_succ t hj, map_mul, List.prod_singleton, List.getElem_take,
      _root_.Braid.PureBraidGroup.getElem_generators, Bridge.Braid.groupEquiv_σ,
      Canon.BraidGroup.inclusion_natGen ht (by omega), Canon.BraidGroup.natGen_of_lt (by omega)]

/-- **The clasps agree with the generators of the pure braid group.** For two strands `s < t` among
`n`, the braid `Braid.PureBraidGroup.A s t` is the braid of the word `Canon.BraidWord.lastClasp s`,
in which `t` is the last strand, with the `n - t - 1` further strands added straight. -/
theorem inclusion_ofWord_lastClasp {s t : Fin n} (h : s < t) :
    inclusion t.isLt (Canon.BraidGroup.ofWord (Canon.BraidWord.lastClasp (⟨s, h⟩ : Fin t))) =
      Bridge.Braid.groupEquiv n (A s t) := by
  have hst : s.val < t.val := h
  rw [_root_.Braid.PureBraidGroup.A_of_lt h, map_mul, map_mul, map_inv, map_pow,
    groupEquiv_segment t.isLt hst, Bridge.Braid.groupEquiv_σ, Canon.BraidWord.ofWord_lastClasp,
    Canon.BraidGroup.lastLoop, map_mul, map_mul, map_inv, map_pow,
    Canon.BraidGroup.inclusion_natGen t.isLt (by simpa using h),
    Canon.BraidGroup.natGen_of_lt (by omega)]

/-- The word `Canon.BraidWord.lastClasp i` spells the generator of the pure braid group for the
strand `i` and the last strand. -/
theorem ofWord_lastClasp (i : Fin n) :
    Canon.BraidGroup.ofWord (Canon.BraidWord.lastClasp i) =
      Bridge.Braid.groupEquiv (n + 1) (A i.castSucc (Fin.last n)) := by
  rw [← inclusion_ofWord_lastClasp i.castSucc_lt_last]
  exact (Canon.BraidGroup.inclusion_le_refl _ _).symm

end Published2.Links.Braid
