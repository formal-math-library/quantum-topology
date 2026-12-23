import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.CrossingAxes
import Canon.Lemmas.Links3.Hyperbolic.AxesCross

/-!
# Matrices with crossing axes

The proofs say that the axes of two real matrices of size two cross if the inner products of their
traceless parts satisfy the inequality of Cauchy and Schwarz strictly. For matrices of determinant
one this means that the two isometries of the hyperbolic plane have axes and that these have exactly
one common point.
-/

open Matrix MatrixGroups

namespace Published3.Links.AxesCross

/-- For two matrices without real eigenvalues the inequality is reversed. -/
theorem mul_le_sq {a b c x y z : ℝ} (h : x ^ 2 + y * z < 0) :
    4 * (a ^ 2 + b * c) * (x ^ 2 + y * z) ≤ (2 * a * x + b * z + c * y) ^ 2 := by
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg x]
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := y ^ 2) ?_ (by positivity))
  have h1 : ((2 * a * x + b * z + c * y) ^ 2 - 4 * (a ^ 2 + b * c) * (x ^ 2 + y * z)) * y ^ 2 =
      ((2 * a * x + b * z + c * y) * y - 2 * (x ^ 2 + y * z) * b) ^ 2 +
        4 * -(x ^ 2 + y * z) * (a * y - b * x) ^ 2 := by
    ring
  rw [h1]
  have := neg_pos.2 h
  positivity

/-- **Crossing axes.** For matrices of determinant one the inequality of the proofs says that the
axes of the two isometries cross. -/
theorem axesCross_iff (g h : SL(2, ℝ)) :
    LowDimensionalTopology.Lerf.AxesCross g h ↔ Hyperbolic.AxesCross (.constSMul g) (.constSMul h) := by
  have key : ∀ g : SL(2, ℝ), (g 0 0 + g 1 1) ^ 2 - 4 =
      4 * (((g 0 0 - g 1 1) / 2) ^ 2 + g 0 1 * g 1 0) := fun g => by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination 4 * h
  have h1 : ∀ g h : SL(2, ℝ), LowDimensionalTopology.Lerf.tracePair g h =
      2 * ((g 0 0 - g 1 1) / 2) * ((h 0 0 - h 1 1) / 2) + g 0 1 * h 1 0 + g 1 0 * h 0 1 := by
    intro g h
    simp only [LowDimensionalTopology.Lerf.tracePair, Matrix.trace_fin_two, LowDimensionalTopology.Lerf.mul_apply_two]
    ring
  have h2 : 2 * ((g * h) 0 0 + (g * h) 1 1) - (g 0 0 + g 1 1) * (h 0 0 + h 1 1) =
      2 * LowDimensionalTopology.Lerf.tracePair g h := by
    rw [LowDimensionalTopology.Lerf.tracePair, Matrix.trace_fin_two, Matrix.trace_fin_two,
      Matrix.trace_fin_two, mul_sub, mul_div_cancel₀ _ two_ne_zero]
    rfl
  rw [Hyperbolic.axesCross_iff, h2, ← sub_pos, ← sub_pos (b := (4 : ℝ)), key, key,
    LowDimensionalTopology.Lerf.AxesCross, h1, h1, h1]
  have h3 := mul_le_sq (a := (g 0 0 - g 1 1) / 2) (b := g 0 1) (c := g 1 0)
    (x := (h 0 0 - h 1 1) / 2) (y := h 0 1) (z := h 1 0)
  constructor
  · intro H
    have h4 : 0 < (((g 0 0 - g 1 1) / 2) ^ 2 + g 0 1 * g 1 0) *
        (((h 0 0 - h 1 1) / 2) ^ 2 + h 0 1 * h 1 0) := by
      nlinarith [sq_nonneg (2 * ((g 0 0 - g 1 1) / 2) * ((h 0 0 - h 1 1) / 2) + g 0 1 * h 1 0 +
        g 1 0 * h 0 1)]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with ⟨h5, h6⟩ | ⟨-, h6⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · linarith [h3 h6]
  · rintro ⟨-, -, H⟩
    linarith

end Published3.Links.AxesCross
