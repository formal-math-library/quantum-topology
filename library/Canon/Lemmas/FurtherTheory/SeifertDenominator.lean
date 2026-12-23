/-
The walls of the surgery sum of a Seifert manifold as the zeros of its denominator.
-/
import Canon.Lemmas.FurtherTheory.SeifertWalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The walls and the denominator of the surgery sum

The summand of the surgery sum has the product of the sines of `π (β_i - β_j) / l` over the pairs
`i < j` in its denominator.  The walls are the zeros of this product, so the sum over the other
weights has a meaning.  Fewer translations of the wall of the alcove would not be enough.

## Main results

* `FurtherTheory.mem_seifertWalls_iff_prod_sin_eq_zero`: the zeros of the denominator.
* `FurtherTheory.zero_mem_seifertWalls_two_and_notMem`: the upper wall of the alcove with its
  reflections and its translations by `l P` only, for `P ≥ 2`, leaves out a zero.
-/

open Finset Real

namespace FurtherTheory

open ChernSimons

/-- **The walls are the zeros of the denominator** `∏_{i < j} sin (π (β_i - β_j) / l)` of the sum
over the weights. -/
theorem mem_seifertWalls_iff_prod_sin_eq_zero {N l : ℕ} (hl : 0 < l) (β : Fin N → ℝ) :
    β ∈ seifertWalls N l ↔ ∏ i, ∏ j ∈ Ioi i, sin (π * (β i - β j) / l) = 0 := by
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have key (i j : Fin N) : sin (π * (β i - β j) / l) = 0 ↔
      ∃ t : ℤ, β i - β j = (l : ℝ) * t := by
    rw [sin_eq_zero_iff]
    refine exists_congr fun t => ?_
    rw [eq_div_iff hl', mul_comm (t : ℝ) π, mul_assoc, mul_right_inj' pi_ne_zero, eq_comm,
      mul_comm (l : ℝ)]
  simp only [mem_seifertWalls_iff hl, prod_eq_zero_iff, mem_univ, true_and, mem_Ioi, key]
  refine ⟨fun ⟨i, j, hij, t, h⟩ => ?_, fun ⟨i, j, hij, h⟩ => ⟨i, j, hij.ne, h⟩⟩
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact ⟨i, j, hij, t, h⟩
  · exact ⟨j, i, hij, -t, by push_cast; linarith⟩

/-- **Translations by multiples of `l P` are not enough.**  At `β = 0` the denominator of the sum
for `U(2)` vanishes.  For `P ≥ 2` this weight is on none of the sets that come from the upper wall
`a₁ - a₀ = l` of the alcove by permutations and translations by `l P ℤ²`. -/
theorem zero_mem_seifertWalls_two_and_notMem {l P : ℕ} (hl : 0 < l) (hP : 2 ≤ P) :
    0 ∈ seifertWalls 2 l ∧ ∀ (w : Equiv.Perm (Fin 2)) (t : Fin 2 → ℤ) (a : Fin 2 → ℝ),
      a 1 - a 0 = l → ¬ ∀ i, (0 : Fin 2 → ℝ) (w i) = a i + (l : ℝ) * P * t i := by
  refine ⟨(mem_seifertWalls_iff hl 0).2 ⟨0, 1, by decide, 0, by simp⟩, fun w t a ha h => ?_⟩
  have h0 := h 0
  have h1 := h 1
  simp only [Pi.zero_apply] at h0 h1
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have h2 : (P : ℝ) * (t 0 - t 1) = 1 := mul_left_cancel₀ hl' (by linarith)
  have h3 : (P : ℤ) * (t 0 - t 1) = 1 := by exact_mod_cast h2
  have h4 := Int.le_of_dvd one_pos ⟨_, h3.symm⟩
  omega

end FurtherTheory
