/-
Changes of the time of the line which shift both ends inwards.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Shifts of the ends of the line

A cylinder stays a cylinder when a piece of it is taken out in the middle.  Its time then changes by
a diffeomorphism of the line which is a translation near each end.

## Main results

* `FurtherProofs.InstantonKnot.exists_timeShift`: both ends are shifted inwards by a given
  number.
-/

open scoped ContDiff
open Set

namespace FurtherProofs.InstantonKnot

/-- There is a change of the time which shifts both ends of the line inwards by `c`. -/
theorem exists_timeShift {c : ℝ} (hc : 0 ≤ c) : ∃ τ : OpenPartialHomeomorph ℝ ℝ,
    τ.source = univ ∧ τ.target = univ ∧ StrictMono τ ∧ ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ.symm ∧
      (∀ t ≤ -(c + 1), τ t = t + c) ∧ ∀ t ≥ c + 1, τ t = t - c := by
  have hc' : 1 / 2 ≤ c + 1 / 2 := by linarith
  obtain ⟨b, hs, ht, hb, hb'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    (PropertyP.contDiff_neckTime (c + 1 / 2)).contDiffOn fun t _ =>
      one_pos.trans_le (PropertyP.one_le_deriv_neckTime hc' t)
  have h1 {t : ℝ} (h : t ≤ -1) : b t = t - c := by
    rw [hb, PropertyP.neckTime_of_le (by linarith)]
    ring
  have h2 {t : ℝ} (h : 1 ≤ t) : b t = t + c := by
    rw [hb, PropertyP.neckTime_of_ge (by linarith)]
    ring
  have h3 (t : ℝ) : b.symm (b t) = t := b.left_inv (hs ▸ mem_univ t)
  have hm : StrictMono b := hb ▸ PropertyP.strictMono_neckTime hc'
  have ht' : b.target = univ := by
    rw [ht, image_univ]
    refine eq_univ_of_forall fun u => mem_range_of_exists_le_of_exists_ge
      (PropertyP.contDiff_neckTime (c + 1 / 2)).continuous ⟨-|u| - 1, ?_⟩ ⟨|u| + 1, ?_⟩
    · rw [← hb, h1 (by linarith [abs_nonneg u])]
      linarith [neg_abs_le u]
    · rw [← hb, h2 (by linarith [abs_nonneg u])]
      linarith [le_abs_self u]
  have h4 (t : ℝ) : b (b.symm t) = t := b.right_inv (ht' ▸ mem_univ t)
  refine ⟨b.symm, ht', hs, fun s t h => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rwa [← hm.lt_iff_lt, h4, h4]
  · rwa [ht', contDiffOn_univ] at hb'
  · rw [b.symm_symm, hb]
    exact PropertyP.contDiff_neckTime _
  · rw [← hm.injective.eq_iff, h4, h1 (by linarith), add_sub_cancel_right]
  · rw [← hm.injective.eq_iff, h4, h2 (by linarith), sub_add_cancel]

/-- There is a change of the time which shifts both ends of the line inwards by one. -/
theorem exists_timeChange : ∃ τ : OpenPartialHomeomorph ℝ ℝ, τ.source = univ ∧ τ.target = univ ∧
    StrictMono τ ∧ ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ.symm ∧ (∀ t ≤ -2, τ t = t + 1) ∧
      ∀ t ≥ 2, τ t = t - 1 := by
  simpa only [one_add_one_eq_two] using exists_timeShift zero_le_one

end FurtherProofs.InstantonKnot
