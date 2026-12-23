/-
Signs on a disc slit along either half of the real axis.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Quaternion

/-!
# The double covering of a punctured disc has no section

A punctured disc is covered by the disc slit along either half of the real axis.  Continuous signs
on the two slit discs cannot agree above the axis and differ below it.

## Main results

* `GaugeAnalysis.Marking.not_exists_signs_slitDisc`.
-/

open scoped Quaternion
open Set Metric Complex

namespace GaugeAnalysis.Marking

/-- A continuous sign on a disc slit along the negative half line is the same above and below the
origin. -/
theorem eq_neg_of_slitPlane {f : ℂ → ℍ[ℝ]} {δ t : ℝ} (hf : ContinuousOn f (ball 0 δ ∩ slitPlane))
    (hv : ∀ z ∈ ball 0 δ ∩ slitPlane, f z = 1 ∨ f z = -1) (ht : 0 < t) (h : t < δ) :
    f (t * I) = f (-(t * I)) := by
  have hs : StarConvex ℝ ((t : ℝ) : ℂ) (ball 0 δ ∩ slitPlane) :=
    ((convex_ball 0 δ).starConvex (by simpa [abs_of_pos ht])).inter (starConvex_ofReal_slitPlane ht)
  exact (hs.isPathConnected
    ⟨by simpa [abs_of_pos ht], by simpa using ht⟩).isConnected.isPreconnected.constant_of_mapsTo
    (Set.toFinite ({1, -1} : Set ℍ[ℝ])).isDiscrete hf hv
    ⟨by simpa [abs_of_pos ht], .inr (by simpa using ht.ne')⟩
    ⟨by simpa [abs_of_pos ht], .inr (by simpa using ht.ne')⟩

/-- Continuous signs on the two slit discs do not agree above the real axis and differ below it. -/
theorem not_exists_signs_slitDisc {f g : ℂ → ℍ[ℝ]} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (ball 0 δ ∩ slitPlane)) (hg : ContinuousOn g (ball 0 δ ∩ -slitPlane))
    (hf' : ∀ z ∈ ball 0 δ ∩ slitPlane, f z = 1 ∨ f z = -1)
    (hg' : ∀ z ∈ ball 0 δ ∩ -slitPlane, g z = 1 ∨ g z = -1) :
    ¬ ∀ z ∈ ball (0 : ℂ) δ, z.im ≠ 0 → f z = g z * if 0 < z.im then 1 else -1 := by
  intro h
  have hm : MapsTo (-·) (ball 0 δ ∩ slitPlane) (ball 0 δ ∩ -slitPlane) := fun z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have e := eq_neg_of_slitPlane hf hf' (half_pos hδ) (half_lt_self hδ)
  have e' := eq_neg_of_slitPlane (f := fun z => g (-z)) (hg.comp continuousOn_neg hm)
    (fun z hz => hg' _ (hm hz)) (half_pos hδ) (half_lt_self hδ)
  have hb : |δ| / 2 < δ := by rw [abs_of_pos hδ]; exact half_lt_self hδ
  rw [h _ (by simpa using hb) (by simpa using hδ.ne'),
    h _ (by simpa using hb) (by simpa using hδ.ne')] at e
  simp only [neg_neg] at e'
  rw [e'] at e
  have hi : ((δ / 2 : ℝ) * I).im = δ / 2 := by simp
  rw [neg_im, hi, if_pos (half_pos hδ), if_neg (by linarith)] at e
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) (mul_left_cancel₀ (fun h0 => ?_) e)
  · norm_num at h1
  · rcases hg' ((δ / 2 : ℝ) * I) ⟨by simpa using hb, .inr (by simpa using hδ.ne')⟩ with h' | h' <;>
      exact absurd (h0.symm.trans h') (by simp)

end GaugeAnalysis.Marking
