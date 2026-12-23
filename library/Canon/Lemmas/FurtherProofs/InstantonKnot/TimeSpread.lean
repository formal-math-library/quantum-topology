/-
Changes of the time which shift both ends of the line.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Longer lines

A change of the time may shift both ends of the line outwards.

## Main result

* `FurtherProofs.InstantonKnot.exists_timeSpread`
-/

open scoped ContDiff
open Set

namespace FurtherProofs.InstantonKnot

/-- There is a change of the time which shifts both ends of the line outwards by `b`. -/
theorem exists_timeSpread {b : ℝ} (hb : 0 ≤ b) : ∃ τ : OpenPartialHomeomorph ℝ ℝ,
    τ.source = univ ∧ τ.target = univ ∧ ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ.symm ∧
      (∀ t, 0 < deriv τ t) ∧ (∀ t < -1, τ t = t - b) ∧ ∀ t > 1, τ t = t + b := by
  have hd (t : ℝ) : 0 < deriv (PropertyP.neckTime (b + 1 / 2)) t :=
    one_pos.trans_le (PropertyP.one_le_deriv_neckTime (by linarith) t)
  obtain ⟨τ, hs, ht, hτ, hτ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    (PropertyP.contDiff_neckTime (b + 1 / 2)).contDiffOn fun t _ => hd t
  have h1 {t : ℝ} (h : t < -1) : τ t = t - b := by
    rw [hτ, PropertyP.neckTime_of_le (by linarith)]
    ring
  have h2 {t : ℝ} (h : 1 < t) : τ t = t + b := by
    rw [hτ, PropertyP.neckTime_of_ge (by linarith)]
    ring
  have ht' : τ.target = univ := by
    rw [ht, image_univ]
    refine eq_univ_of_forall fun u => mem_range_of_exists_le_of_exists_ge
      (PropertyP.contDiff_neckTime (b + 1 / 2)).continuous ⟨-|u| - 2, ?_⟩ ⟨|u| + 2, ?_⟩
    · rw [← hτ, h1 (by linarith [abs_nonneg u])]
      linarith [neg_abs_le u]
    · rw [← hτ, h2 (by linarith [abs_nonneg u])]
      linarith [le_abs_self u]
  refine ⟨τ, hs, ht', hτ ▸ PropertyP.contDiff_neckTime _, ?_, hτ ▸ hd, fun t h => h1 h,
    fun t h => h2 h⟩
  rwa [ht', contDiffOn_univ] at hτ'

end FurtherProofs.InstantonKnot
