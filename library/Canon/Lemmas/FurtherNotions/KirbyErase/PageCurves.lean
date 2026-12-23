/-
The legs of a standing 1-handle and the cups above it, as graphs.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.RoundCap

/-!
# Curves on the page through a standing 1-handle

In the coordinates of the page the legs on the two feet of a standing 1-handle become parabolas with
the focus `0`, and the cups above the handle become graphs of functions, which agree with the
parabolas far from `0`.

## Main results

* `FurtherNotions.KirbyErase.legGraph_le_iff`: the legs as parabolas.
* `FurtherNotions.KirbyErase.exists_cupFun`: the cups as graphs.
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyErase

variable {η b b' h₀ h₁ x : ℝ} {z : ℂ}

/-- The parabola of the legs at the distance `b` from the middle of the handle. -/
def legGraph (b x : ℝ) : ℝ :=
  x ^ 2 / (4 * b ^ 2) - b ^ 2

/-- The parabola of the legs is the graph of a smooth function. -/
theorem contDiff_legGraph (b : ℝ) : ContDiff ℝ ∞ (legGraph b) :=
  ((contDiff_id.pow 2).div_const _).sub contDiff_const

/-- The height of a point over a parabola. -/
theorem im_sub_legGraph (hb : 0 < b) (z : ℂ) : z.im - legGraph b z.re =
    (b - pageDistance z) * ((b + pageDistance z) * (1 + (‖z‖ + z.im) / (2 * b ^ 2))) := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h2 := sq_pageDistance z
  have h3 : (b - pageDistance z) * ((b + pageDistance z) * (1 + (‖z‖ + z.im) / (2 * b ^ 2))) =
      (b ^ 2 - pageDistance z ^ 2) * (1 + (‖z‖ + z.im) / (2 * b ^ 2)) := by ring
  rw [h3, h2, legGraph]
  field_simp
  linear_combination 4 * h1

/-- The points on the parabola of the legs or above it are those within the distance `b` of the
middle of the handle. -/
theorem legGraph_le_iff (hb : 0 < b) : legGraph b z.re ≤ z.im ↔ pageDistance z ≤ b := by
  have h1 := abs_le.1 (Complex.abs_im_le_norm z)
  have h2 := pageDistance_nonneg z
  have h3 : 0 ≤ (‖z‖ + z.im) / (2 * b ^ 2) := div_nonneg (by linarith) (by positivity)
  rw [← sub_nonneg, im_sub_legGraph hb, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]

/-- The points on the parabola of the legs are those at the distance `b` from the middle of the
handle. -/
theorem eq_legGraph_iff (hb : 0 < b) : z.im = legGraph b z.re ↔ pageDistance z = b := by
  have h1 := abs_le.1 (Complex.abs_im_le_norm z)
  have h2 := pageDistance_nonneg z
  have h3 : 0 ≤ (‖z‖ + z.im) / (2 * b ^ 2) := div_nonneg (by linarith) (by positivity)
  rw [← sub_eq_zero, im_sub_legGraph hb, mul_eq_zero_iff_right (by positivity), sub_eq_zero,
    eq_comm]

/-- A function that is positive below the cup of half width `b` and least height `h₀`, and `0` on
it. -/
def cupFun (b h₀ : ℝ) (z : ℂ) : ℝ :=
  pageDistance z ^ 2 * flare (pageHeight (1 / 16) z - h₀) - b ^ 2 * (pageHeight (1 / 16) z - h₀)

/-- **The cup as a graph.** -/
theorem exists_cupFun (hb : 0 < b) (hh : 0 < h₀) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z : ℂ, (z.im < g z.re ↔ 0 < cupFun b h₀ z) ∧
      (z.im = g z.re ↔ cupFun b h₀ z = 0) := by
  have hη : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨g, hg, h⟩ := exists_cupGraph hb hh hη
  refine ⟨g, hg, fun z => ?_⟩
  obtain hH | hH := (pageHeight_nonneg hη z).lt_or_eq
  · have e := page_pageHeight hη hH
    have h1 := h (z.re / (2 * (1 / 16) * pageHeight (1 / 16) z)) _ hH
    have h2 : (z.re / (2 * (1 / 16) * pageHeight (1 / 16) z)) ^ 2 = pageDistance z ^ 2 := by
      rw [div_pow, sq_re hη.ne']
      field_simp
    rw [e, h2] at h1
    rw [cupFun, sub_pos, sub_eq_zero, eq_comm (a := pageDistance z ^ 2 * _)]
    exact h1
  · have h1 : z.re = 0 := by
      have := sq_re hη.ne' z
      rw [← hH, mul_zero] at this
      simpa using this
    have h2 : z.im ≤ 0 := by
      have := sq_pageHeight hη.ne' z
      rw [← hH, mul_zero] at this
      have := norm_nonneg z
      linarith
    have h3 := (h 0 h₀ hh).2.2 (by ring)
    have h4 : 0 < g z.re := by
      have e : (page (1 / 16) 0 h₀).re = z.re := by simp [page, h1]
      have e' : (page (1 / 16) 0 h₀).im = (1 / 16 * h₀) ^ 2 := by simp [page]
      rw [← e, ← h3, e']
      positivity
    have h5 : 0 < cupFun b h₀ z := by
      rw [cupFun, ← hH, flare_of_nonpos (by linarith)]
      have := pow_pos hb 2
      nlinarith [sq_nonneg (pageDistance z)]
    exact ⟨iff_of_true (by linarith) h5, iff_of_false (by linarith) h5.ne'⟩

end FurtherNotions.KirbyErase

end
