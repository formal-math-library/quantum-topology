/-
The bracket of a primitive slope with twice another of determinant two.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.DoubleMiddle

/-!
# The commutator of the slope `(1, -1)` with the curves winding twice

The four switches express the commutator of the line of slope `(1, -1)` with the sum of the two
curves winding twice through double commutators with the first axis.

## Main results

* `Homfly.TorusLoop.double_mul_sub`.
-/

noncomputable section

namespace Homfly.TorusLoop

open TorusAlgebra FramedAnnulus

/-- The algebra of the four switches. -/
theorem double_algebra {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {z : R}
    {X E C C' L L' P : A} (ha : X * C' - L' = z • P) (hb : L - C * X = z • P)
    (hc : L - L' = z • (E * X * E)) (hd : C - C' = z • (E * E)) :
    X * (C + C') - (C + C') * X =
      (4 * z) • P + z • ((X * E - E * X) * E - E * (X * E - E * X)) := by
  obtain rfl : L' = X * C' - z • P := eq_sub_of_add_eq' (by linear_combination (norm := abel) -ha)
  obtain rfl : L = C * X + z • P := by linear_combination (norm := abel) hb
  obtain rfl : C = C' + z • (E * E) := by linear_combination (norm := abel) hd
  have e : X * C' - C' * X = (2 * z) • P + z • (E * E * X) - z • (E * X * E) := by
    simp only [add_mul, smul_mul_assoc] at hc
    simp only [mul_smul, two_smul]
    linear_combination (norm := abel) -hc
  simp only [mul_add, add_mul, sub_mul, mul_sub, smul_sub, mul_smul_comm,
    smul_mul_assoc, ← mul_assoc] at e ⊢
  linear_combination (norm := module) (2 : R) • e

variable {R : Type*} [CommRing R] {a z δ : R}

/-- A line above or below the curve winding twice. -/
theorem element_triple_mul {τ : ℝ} (hτ : Real.cos (τ / 2) ≠ 0)
    (H : IsLoop triplePerm tripleY (tripleH 2 τ))
        (H' : IsLoop triplePerm tripleY (tripleH (-2) τ)) :
    element a z δ H = (element a z δ (isLoop_line 1 (-1) 0) * element a z δ (isLoop_double hτ) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) ∧
      element a z δ H' = (element a z δ (isLoop_double hτ) * element a z δ (isLoop_line 1 (-1) 0) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
  have hh : ∀ θ j, |doubleH τ j θ| ≤ 1 := fun θ j => by
    simp only [doubleH, abs_mul]
    refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans ?_
    split_ifs <;> norm_num
  constructor
  · rw [element_line_height (-1) 0 2, element_mul (isLoop_line 1 (-1) 2) (isLoop_double hτ)
      fun θ _ j => by have := abs_le.1 (hh θ j); linarith]
    rfl
  · rw [element_line_height (-1) 0 (-2), element_mul' (isLoop_line 1 (-1) (-2)) (isLoop_double hτ)
      fun θ _ j => by have := abs_le.1 (hh θ j); linarith]
    rfl

/-- **The commutator with the sum of the two curves winding twice.** -/
theorem double_mul_sub :
    (element a z δ (isLoop_line 1 (-1) 0) *
          decorate a z δ 1 (∑ i ∈ Finset.range (1 + 1), closure a z δ (crossingWord (1 + 1) i)) -
        decorate a z δ 1 (∑ i ∈ Finset.range (1 + 1), closure a z δ (crossingWord (1 + 1) i)) *
          element a z δ (isLoop_line 1 (-1) 0) :
      FramedSkeinAlgebra Surface.torusOrientation a z δ) =
      (4 * z) • element a z δ (isLoop_line 3 (-1) 0) + z •
        ((element a z δ (isLoop_line 1 (-1) 0) * element a z δ (isLoop_line 1 0 0) -
            element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 (-1) 0)) *
            element a z δ (isLoop_line 1 0 0) -
          element a z δ (isLoop_line 1 0 0) *
            (element a z δ (isLoop_line 1 (-1) 0) * element a z δ (isLoop_line 1 0 0) -
              element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 (-1) 0))) := by
  obtain ⟨hc2, hc4⟩ := cos_neg_one_pos
  have hsum : decorate a z δ 1
      (∑ i ∈ Finset.range (1 + 1), closure a z δ (crossingWord (1 + 1) i)) =
      element a z δ (isLoop_double hc2.ne') + element a z δ (isLoop_double hc4.ne) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, map_add,
      ← element_double hc4.ne (Or.inr ⟨rfl, hc4⟩),
      ← element_double hc2.ne' (Or.inl ⟨le_rfl, hc2⟩), add_comm]
  rw [hsum]
  have n2 : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have n2' : (1 : ℝ) < |(-2 : ℝ)| := by norm_num
  refine double_algebra
    (L := element a z δ (isLoop_triple_pos (c := 0) (Or.inl rfl)))
    (L' := element a z δ (isLoop_triple_neg (c := 0) (Or.inl rfl))) ?_ ?_
    element_triple_sub_middle (element_double_sub hc2 hc4)
  · rw [← (element_triple_mul hc4.ne (isLoop_triple_neg (Or.inr n2))
      (isLoop_triple_neg (Or.inr n2'))).1]
    exact element_triple_sub_first
  · rw [← (element_triple_mul hc2.ne' (isLoop_triple_pos (Or.inr n2))
      (isLoop_triple_pos (Or.inr n2'))).2]
    exact element_triple_sub_second

end Homfly.TorusLoop
