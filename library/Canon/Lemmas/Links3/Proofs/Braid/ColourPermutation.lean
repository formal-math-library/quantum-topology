import Canon.Braid.Perm
import Canon.Lemmas.LinkPoly.MortonCromwell.Colour

/-!
# The permutation of a braid word in the proof on coloured state sums

The proof that a state sum splits into a sum over colours keeps the permutation by which a braid
word moves the positions from its first letter to its last. The official permutation of the braid
goes the other way, from the last letter to the first, so the two are inverse to each other.

## Main results

* `Published3.Links.ColourPermutation.wordSwap_eq_inv_toPerm`: the two permutations are inverse.
-/

namespace Published3.Links.ColourPermutation

open Braid (BraidGroup)
open LinkPoly.MortonCromwell (wordSwap letterSwap)

/-- **The permutation of a word.** The permutation of the positions by a word is the inverse of the
official permutation of its braid. -/
theorem wordSwap_eq_inv_toPerm {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    wordSwap w = (BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil =>
    rw [show (FreeGroup.mk [] : FreeGroup (Fin (m - 1))) = 1 from rfl, map_one, map_one, inv_one,
      wordSwap]
  | cons x w ih =>
    have hx : BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk [x])) = letterSwap x := by
      obtain ⟨i, b⟩ := x
      have h : BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.of i)) = letterSwap (i, b) :=
        BraidGroup.lift_σ _ _ _ i
      cases b
      · rw [show (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m - 1))) = (FreeGroup.of i)⁻¹
          from rfl, map_inv, map_inv, h, letterSwap, Equiv.swap_inv]
      · exact h
    rw [show (FreeGroup.mk (x :: w) : FreeGroup (Fin (m - 1))) =
      FreeGroup.mk [x] * FreeGroup.mk w from rfl, map_mul, map_mul, mul_inv_rev, ← ih, hx, wordSwap,
      letterSwap, Equiv.swap_inv]

end Published3.Links.ColourPermutation
