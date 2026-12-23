import Canon.Lemmas.Montesinos.Turning.Bound
import Canon.RingTheory.KTheory.PreBloch

/-!
# The ratio of two chords is a cross-ratio

The turning of two crossing chords `x < x' < y < y'` of the line is computed from the number
`Montesinos.Turning.ratio x y x' y'`.  It is the official cross-ratio `PreBloch.crossRatio` of the
four end points, up to the sign that makes it positive.

## Main results

* `Published2.Links.Montesinos.ratio_eq_neg_crossRatio`: the equality, for all real end points.
* `Published2.Links.Montesinos.ratio_eq_norm_crossRatio`: for crossing chords the ratio is the
  absolute value of the cross-ratio.
-/

namespace Published2.Links.Montesinos

open _root_.Montesinos.Turning

/-- **The cross-ratios agree up to sign.**  For all real numbers, the ratio of the chords with the
end points `x`, `y` and `x'`, `y'` is minus the official cross-ratio of `x`, `y`, `y'`, `x'`. -/
theorem ratio_eq_neg_crossRatio (x y x' y' : ℝ) :
    (ratio x y x' y' : ℂ) =
      -PreBloch.crossRatio ((x : ℂ) : OnePoint ℂ) (y : ℂ) (y' : ℂ) (x' : ℂ) := by
  have hdet : ∀ a b : ℂ, PreBloch.det (a : OnePoint ℂ) (b : OnePoint ℂ) = a - b := fun a b => by
    simp [PreBloch.det, PreBloch.coord]
  rw [PreBloch.crossRatio, hdet, hdet, hdet, hdet, ratio, ← div_neg, ← neg_mul, neg_sub]
  push_cast
  rfl

/-- For crossing chords `x < x' < y < y'` the ratio is the absolute value of the official
cross-ratio of their end points in the order `x`, `y`, `y'`, `x'`. -/
theorem ratio_eq_norm_crossRatio {x y x' y' : ℝ} (h : Crosses (x, y) (x', y')) :
    ratio x y x' y' =
      ‖PreBloch.crossRatio ((x : ℂ) : OnePoint ℂ) (y : ℂ) (y' : ℂ) (x' : ℂ)‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hr : 0 ≤ ratio x y x' y' := by
    simp only at h₁ h₂ h₃
    exact (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))).le
  rw [← norm_neg, ← ratio_eq_neg_crossRatio, Complex.norm_real, Real.norm_of_nonneg hr]

end Published2.Links.Montesinos
