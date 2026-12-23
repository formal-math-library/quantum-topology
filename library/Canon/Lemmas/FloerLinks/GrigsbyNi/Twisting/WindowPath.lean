/-
The strands of a word followed by whole turns of the first slots.
-/
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Strands followed by whole turns of the first slots

The strands of a word on `m` strands are followed, in a short window of depth after the word, by
`N` whole turns of the slots `0, …, n - 1` about their middle, the other slots resting.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.windowPath`: these paths.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.isBraidPath_windowPath`: they are braid paths, with the
  permutation of the word.
* `FloerLinks.GrigsbyNi.Twisting.injective_windowPath`: they never meet.
-/

open Braid Real
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m : ℕ}

/-- The middle of the slots `0, …, n - 1`. -/
def middle (n : ℕ) : ℂ := ((n : ℂ) - 1) / 2

/-- The slot `k` turned `s` times about the middle of the first `n` slots, clockwise in the
picture, if it is one of them. -/
def turnSlot (n : ℕ) (s : ℝ) (k : Fin m) : ℂ :=
  if k.val < n then middle n + ((k.val : ℂ) - middle n) *
    Complex.exp (((-(2 * π * s) : ℝ) : ℂ) * Complex.I)
  else (k.val : ℂ)

/-- The depth at which the window of the turns begins: late enough that the strands rest in the
last quarter of the turn. -/
def windowStart (w : List (Fin (m - 1) × Bool)) : ℝ := 4 * w.length + 7

/-- The depth reached in one turn about the axis. -/
def windowDepth (w : List (Fin (m - 1) × Bool)) : ℝ := windowStart w + 2

/-- The number of turns made at the depth `t`. -/
def windowTurns (w : List (Fin (m - 1) × Bool)) (N : ℤ) (t : ℝ) : ℝ :=
  N * smoothTransition (t - windowStart w)

/-- The strands of the word, followed by `N` turns of the first `n` slots. -/
def windowPath (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (a : Fin m) (t : ℝ) : ℂ :=
  strand w a t +
    (turnSlot n (windowTurns w N t) (strandPerm w a) - ((strandPerm w a).val : ℂ))

/-- Whole turns bring every slot back. -/
theorem turnSlot_int (n : ℕ) (j : ℤ) (k : Fin m) : turnSlot n j k = (k.val : ℂ) := by
  unfold turnSlot
  split
  · rw [show (((-(2 * π * (j : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((-j : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    ring
  · rfl

/-- Before the window the path is the strand. -/
theorem windowPath_of_le (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (a : Fin m) {t : ℝ}
    (ht : t ≤ windowStart w) : windowPath w n N a t = strand w a t := by
  rw [windowPath, windowTurns, smoothTransition.zero_of_nonpos (by linarith), mul_zero,
    show (0 : ℝ) = ((0 : ℤ) : ℝ) from Int.cast_zero.symm, turnSlot_int, sub_self, add_zero]

/-- From the end of the word on the path only turns. -/
theorem windowPath_of_length_le (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (a : Fin m)
    {t : ℝ} (ht : (w.length : ℝ) ≤ t) :
    windowPath w n N a t = turnSlot n (windowTurns w N t) (strandPerm w a) := by
  rw [windowPath, strand_of_length_le w a ht]
  ring

/-- The real part of a turned slot stays among the slots. -/
theorem turnSlot_re_lt {n : ℕ} (hn : n ≤ m) (s : ℝ) (k : Fin m) :
    (turnSlot n s k).re < m := by
  unfold turnSlot
  split
  · next h =>
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hc := abs_le.1 (Real.abs_cos_le_one (-(2 * π * s)))
    simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, middle, Complex.div_ofNat_re, Complex.sub_re,
      Complex.natCast_re, Complex.one_re, Complex.sub_im, Complex.natCast_im, Complex.div_ofNat_im,
      Complex.one_im]
    nlinarith
  · simp

/-- Turned slots differ. -/
theorem turnSlot_injective {n : ℕ} (s : ℝ) : Function.Injective (turnSlot (m := m) n s) := by
  intro i k h
  by_cases hi : i.val < n <;> by_cases hk : k.val < n <;>
    simp only [turnSlot, hi, hk, ↓reduceIte] at h
  · have := mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel h)
    exact Fin.ext (by exact_mod_cast sub_left_injective this)
  · exfalso
    set e := Complex.exp (((-(2 * π * s) : ℝ) : ℂ) * Complex.I) with he
    have h1 : ‖((i.val : ℂ) - middle n) * e‖ = ‖(k.val : ℂ) - middle n‖ := by
      rw [← h, add_sub_cancel_left]
    rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (i.val : ℂ) - middle n = (((i.val : ℝ) - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) by
        simp [middle],
      show (k.val : ℂ) - middle n = (((k.val : ℝ) - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) by
        simp [middle],
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hi' : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hk' : (n : ℝ) ≤ k.val := by exact_mod_cast not_lt.1 hk
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    rw [abs_of_pos (show (0 : ℝ) < (k.val : ℝ) - ((n : ℝ) - 1) / 2 by linarith)] at h1
    rcases abs_choice ((i.val : ℝ) - ((n : ℝ) - 1) / 2) with he' | he' <;> rw [he'] at h1 <;>
      linarith
  · exfalso
    set e := Complex.exp (((-(2 * π * s) : ℝ) : ℂ) * Complex.I) with he
    have h1 : ‖((k.val : ℂ) - middle n) * e‖ = ‖(i.val : ℂ) - middle n‖ := by
      rw [h, add_sub_cancel_left]
    rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (k.val : ℂ) - middle n = (((k.val : ℝ) - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) by
        simp [middle],
      show (i.val : ℂ) - middle n = (((i.val : ℝ) - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) by
        simp [middle],
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hk' : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hi' : (n : ℝ) ≤ i.val := by exact_mod_cast not_lt.1 hi
    have h0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    rw [abs_of_pos (show (0 : ℝ) < (i.val : ℝ) - ((n : ℝ) - 1) / 2 by linarith)] at h1
    rcases abs_choice ((k.val : ℝ) - ((n : ℝ) - 1) / 2) with he' | he' <;> rw [he'] at h1 <;>
      linarith
  · exact Fin.ext (by exact_mod_cast h)

/-- **The paths are braid paths with the permutation of the word.** -/
theorem isBraidPath_windowPath (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : n ≤ m) (N : ℤ) :
    IsBraidPath (strandPerm w) (windowPath w n N) (windowDepth w) where
  nonneg := by unfold windowDepth windowStart; positivity
  contDiff a := by
    unfold windowPath turnSlot windowTurns
    refine (contDiff_strand w a).add (ContDiff.sub ?_ contDiff_const)
    split
    · refine contDiff_const.add (contDiff_const.mul ?_)
      exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_const.mul
        (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))).neg)).mul
          contDiff_const |>.cexp
    · exact contDiff_const
  of_nonpos a t ht := by
    rw [windowPath_of_le w n N a (by
      have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      simp only [windowStart]
      linarith), strand_of_nonpos w a ht]
  of_le a t ht := by
    simp only [windowDepth, windowStart] at ht
    rw [windowPath_of_length_le w n N a (by linarith), windowTurns,
      smoothTransition.one_of_one_le (by simp only [windowStart]; linarith), mul_one, turnSlot_int]
  re_lt a t := by
    rcases le_or_gt t w.length with h | h
    · rw [windowPath_of_le w n N a (by simp only [windowStart]; linarith)]
      have := (strand_re_mem w a t).2
      linarith
    · rw [windowPath_of_length_le w n N a h.le]
      exact turnSlot_re_lt hn _ _

/-- **The paths never meet.** -/
theorem injective_windowPath (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (t : ℝ) :
    Function.Injective fun a => windowPath w n N a t := by
  intro a b h
  rcases le_or_gt t w.length with ht | ht
  · have hle : t ≤ windowStart w := by simp only [windowStart]; linarith
    simp only [windowPath_of_le w n N _ hle] at h
    exact strand_injective w t h
  · simp only [windowPath_of_length_le w n N _ ht.le] at h
    exact (strandPerm w).injective (turnSlot_injective _ h)

end FloerLinks.GrigsbyNi.Twisting
