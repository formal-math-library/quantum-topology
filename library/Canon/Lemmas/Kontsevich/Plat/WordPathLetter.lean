import Canon.Lemmas.Kontsevich.Plat.WordPath

/-!
# The letters of a word path, by heights

The path of a word `W` of `ℓ` letters (`Kontsevich.Plat.wordPath`) performs the letter number
`i` (from `0`, the first letter highest) between the heights `1 - 2 * (i + 1) / ℓ` and
`1 - 2 * i / ℓ`. This file describes the strands in that window, each strand being named by its
place just below the letter: the strand at the place `q` there is the one that starts at the
bottom at the place `Braid.strandPerm (W.drop (i + 1)) q`.

Read upwards, a letter `(p, b)` has three thirds. In the lowest third the strand at the place
`p` slides to the right along the real axis, up to the distance `2 * δ p` from the strand at the
place `p + 1`; in the middle third the two strands make half a turn about their midpoint; in
the highest third the strand that was at the place `p + 1` slides to the left to the base point
of the place `p`. All the other strands stand at their base points.

## Main definitions

* `Kontsevich.Plat.letterDepth ℓ i t`: the depth of the height `t` below the top of the window
  of the letter number `i`, in units of the height of a window.

## Main statements

* `Kontsevich.Plat.wordPath_eq_letterMove`: a strand follows the move of the letter in its
  window.
-/

open scoped ContDiff

namespace Kontsevich.Plat

open Braid

variable {n : ℕ}

/-- The depth of the height `t` below the top of the window of the letter number `i` of a word
of `ℓ` letters performed between the heights `-1` and `1`, in units of the height of a window:
it is `0` at the top of the window and `1` at its bottom. -/
noncomputable def letterDepth (ℓ i : ℕ) (t : ℝ) : ℝ :=
  (1 - t) * ℓ / 2 - i

/-- **The window of a letter, by heights.** In the window of the letter number `i` of `W` the
strand that is at the place `q` just below this letter follows the move of the letter from the
place that the letter exchanges with `q`. -/
theorem wordPath_eq_letterMove (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (W : List (Fin (n - 1) × Bool)) {i : ℕ} (hi : i < W.length) (q : Fin n) {t : ℝ}
    (h0 : 0 ≤ letterDepth W.length i t) (h1 : letterDepth W.length i t ≤ 1) :
    wordPath x δ W (strandPerm (W.drop (i + 1)) q) t =
      letterMove x δ W[i] (BraidGroup.adjSwap n W[i].1 q) (letterDepth W.length i t) := by
  rw [letterDepth] at h0 h1
  rw [wordPath, wordStrand_eq_letterMove x δ W _ hi (by linarith) (by linarith), letterDepth]
  congr 1
  have hW : strandPerm W =
      strandPerm (W.drop (i + 1)) * BraidGroup.adjSwap n W[i].1 * strandPerm (W.take i) := by
    conv_lhs => rw [← List.take_append_drop i W, List.drop_eq_getElem_cons hi]
    rw [strandPerm_append, strandPerm_cons]
  have hτ : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk W)) = (strandPerm W)⁻¹ := by
    rw [strandPerm_eq_toPerm_inv, inv_inv]
  have hinv : (BraidGroup.adjSwap n W[i].1)⁻¹ = BraidGroup.adjSwap n W[i].1 :=
    Equiv.swap_inv _ _
  rw [hτ, hW, mul_inv_rev, mul_inv_rev, hinv]
  simp

end Kontsevich.Plat
