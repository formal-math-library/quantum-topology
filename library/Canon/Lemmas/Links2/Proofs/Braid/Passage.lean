import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.Braid.Traced.FullTwist

/-!
# The passage of a strand round its neighbours and the generators of the pure braid group

`Canon.TracedBraid.passage n l` is the braid `σ₀ ⋯ σ_{l-1} σ_{l-1} ⋯ σ₀` on `n` strands, in which
the first strand goes once round the `l` next ones. It is the product of the pure braids
`Braid.PureBraidGroup.A 0 t` for `1 ≤ t ≤ l`, in which the first strand goes round one other strand
at a time, and each of these is the quotient of two passages.

## Main results

* `Published2.Links.Passage.passage_eq`: the passage is the product of the pure braids `A 0 t`.
* `Published2.Links.Passage.groupEquiv_A`: the pure braid `A 0 t` is the quotient of two passages.
* `Published2.Links.Passage.passage_of_le`: numbers `l` that exceed the last position give the
  passage round all other strands.
-/

namespace Published2.Links.Passage

open Canon.TracedBraid (passage ascent path gen gen_of_lt gen_eq_one gen_braid path_succ
  commute_gen_path)
open Braid.PureBraidGroup (A)

variable {n l : ℕ}

/-- The quotient of two successive passages is a conjugate of the square of a generator. -/
theorem inv_passage_mul_passage_succ :
    (passage n l)⁻¹ * passage n (l + 1) = (path n 0 l)⁻¹ * gen n l ^ 2 * path n 0 l := by
  simp only [passage, ascent, path_succ (Nat.zero_le l), pow_two, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- **The pure braid `A 0 t` is the quotient of two passages.** For `l + 1 < n` the pure braid in
which the strands at the places `0` and `l + 1` make one full twist is the passage round `l + 1`
strands after the inverse of that round `l` strands, under the isomorphism of the two braid groups
that keeps the Artin generators. -/
theorem groupEquiv_A (h : l + 1 < n) :
    Bridge.Braid.groupEquiv n (A ⟨0, by omega⟩ ⟨l + 1, h⟩) =
      (passage n l)⁻¹ * passage n (l + 1) := by
  rw [inv_passage_mul_passage_succ]
  induction l with
  | zero =>
    have hA := Braid.PureBraidGroup.A_adjacent (n := n) ⟨0, by omega⟩
    simp only [zero_add] at hA ⊢
    rw [hA, map_pow, Bridge.Braid.groupEquiv_σ, gen_of_lt h]
    simp [path]
  | succ l ih =>
    have hA := Braid.PureBraidGroup.A_succ_right (n := n) (s := ⟨0, by omega⟩)
      (t := ⟨l + 1, by omega⟩) (by simp [Fin.lt_def]) h
    have hc := commute_gen_path (n := n) (l := l + 1) (a := 0) (b := l) (Or.inr le_rfl)
    have hb := gen_braid (n := n) (i := l) (by omega)
    have hconj : (gen n l)⁻¹ * gen n (l + 1) ^ 2 * gen n l =
        gen n (l + 1) * gen n l ^ 2 * (gen n (l + 1))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
      simp only [pow_two, ← mul_assoc] at hb ⊢
      rw [hb, mul_assoc (gen n (l + 1)), mul_assoc (gen n (l + 1)), ← hb]
      simp only [← mul_assoc]
      rw [hb]
    rw [hA, map_mul, map_mul, map_inv, ih (by omega), Bridge.Braid.groupEquiv_σ,
      ← gen_of_lt h, path_succ (Nat.zero_le l)]
    calc _ = (gen n (l + 1) * (path n 0 l)⁻¹) * gen n l ^ 2 *
          (path n 0 l * (gen n (l + 1))⁻¹) := by group
      _ = (path n 0 l)⁻¹ * (gen n (l + 1) * gen n l ^ 2 * (gen n (l + 1))⁻¹) * path n 0 l := by
        rw [hc.inv_right.eq, ← hc.inv_left.eq]
        group
      _ = _ := by
        rw [← hconj]
        group

/-- **The passage is a product of generators of the pure braid group.** For every place `l` of `n`
strands the passage is the product of the pure braids `A 0 1, A 0 2, …, A 0 l` in this order, under
the isomorphism of the two braid groups that keeps the Artin generators. -/
theorem passage_eq (h : l < n) :
    passage n l = Bridge.Braid.groupEquiv n
      ((List.finRange l).map fun t : Fin l => A ⟨0, by omega⟩ ⟨t + 1, by omega⟩).prod := by
  induction l with
  | zero => simp [passage, ascent, path]
  | succ l ih =>
    rw [List.finRange_succ_last, List.map_append, List.prod_append, map_mul, List.map_map]
    have := groupEquiv_A h
    rw [eq_inv_mul_iff_mul_eq] at this
    rw [← this, ih (by omega)]
    simp [Function.comp_def]

/-- A number that is not the place of a strand gives the passage round all other strands. -/
theorem passage_of_le (h : n ≤ l + 1) : passage n l = passage n (n - 1) := by
  induction l with
  | zero =>
    rw [show n - 1 = 0 by omega]
  | succ l ih =>
    rcases Nat.lt_or_ge (l + 1) n with h' | h'
    · rw [show n - 1 = l + 1 by omega]
    · rw [← ih h', passage, passage, ascent, path_succ (Nat.zero_le l), gen_eq_one h', mul_one,
        one_mul]

end Published2.Links.Passage
