/-
Two strands cross each 1-handle at the seam of a stack.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Crossed
import Canon.Lemmas.FurtherNotions.KirbyStack.StackRows
import Canon.Lemmas.FurtherNotions.KirbyStack.StackStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists

/-!
# The handles at the seam of a stack

In a stack of two handlebodies in standard form, one vertical strand runs to each 1-handle of the
seam from below, and one from above.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isCrossed_stack`
-/

open Set Metric Skein EuclideanSpace
open RibbonGraphB (outward)

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t u m m' n n' : ℕ} {k k' : ℕ → ℕ} {w w' : ℝ} {V : OneHandlebody s t}
  {V' : OneHandlebody t u} {b : Fin n → ℝ × ℝ → V.region.Front}
  {b' : Fin n' → ℝ × ℝ → V'.region.Front}

/-- **Two strands cross each 1-handle of the seam.** -/
theorem HasLegs.isCrossed_stack (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') {i : ℕ}
    (hi : i < t) : (V.stack V').IsCrossed (stackBands b b') (standardFoot i V.height) := by
  have hmem : standardFoot i V.height ∈ (V.stack V').handles := Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have hφ := (V.stack V').mem_feet hmem
  have hr : rowHandle t V.height i = standardFoot i V.height := by
    rw [rowHandle, rowLift, if_pos hi, add_zero]
  have hlegs : ∀ e, ∀ v : Space, ‖v‖ ≤ 2 → (standardFoot i V.height e v ∈ rowLegs t m' k' V.height ↔
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 ≠ 0) := by
    intro e v hv
    have hn : ∀ top, legNumber t k' i top = 1 := fun top => if_pos hi
    have h0 : offset 1 0 = 0 := by norm_num [offset]
    rw [← hr, rowHandle_mem_rowLegs_iff (by omega) hv]
    constructor
    · rintro ⟨top, h1, h2, j, hj, h3⟩
      rw [hn] at hj h3
      obtain rfl := Nat.lt_one_iff.1 hj
      refine ⟨by rw [h3, h0, mul_zero, zero_mul], h1, fun h4 => ?_⟩
      rw [h4, mul_zero] at h2
      exact h2.false
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨top, h4⟩ : ∃ top, 0 < outward top * v 2 := by
        obtain h3 | h3 := h3.lt_or_gt
        · exact ⟨false, by simpa [outward] using h3⟩
        · exact ⟨true, by simpa [outward] using h3⟩
      exact ⟨top, h2, h4, 0, by rw [hn]; exact one_pos, by rw [hn, h0, h1, mul_zero, zero_mul]⟩
  refine ⟨hmem, isUpright_standardFoot _ _, fun e v τ ν hv hf => ?_, fun e top x hx => ?_⟩
  · obtain ⟨-, -, h1⟩ := hf.isRadial_of_row (h.isBandGerm_stack h')
      (fun p τ ν hf => (h.mem_rowLegs_stack h' hf).2.1) hφ (Or.inl ⟨i, hi, rfl⟩) hv
    have h2 := ((h.mem_rowLegs_stack h' (Region.IsFrame.apply (f := standardFoot i V.height e) hf
      (contDiff_standardFoot _ _ e))).2.1 (by rw [← hr]; exact abs_rowHandle_sub_le hv.le)).1
    obtain ⟨h3, h4, h5⟩ := (hlegs e v hv.le).1 h2
    exact ⟨h3, h4, h5, h1⟩
  · have hv : ‖(single 2 (outward top * x) : Space)‖ = x := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_outward_mul, abs_of_pos (by linarith [hx.1])]
    have hv2 := mem_closedBall_zero_iff.2 (hv.trans_le hx.2.le)
    have hz := abs_le.1 (abs_rowHandle_sub_le (r := t) (z := V.height) (i := i) (e := e)
      (hv.trans_le hx.2.le))
    rw [hr] at hz
    have hleg := (hlegs e _ (hv.trans_le hx.2.le)).2 ⟨by simp, by simp, by
      simpa using outward_mul_ne_zero top (by linarith [hx.1])⟩
    obtain ⟨τ, ν, hP⟩ := (h.stack_followsRow h' k).2.1.exists_point _ hleg (by
      rintro ψ hψ c ⟨w, hw, hwv⟩
      have hψ' : ψ ∈ (V.stack V').region.feet := by
        rw [stack_region_feet, h'.region_feet, raiseFeet_union, ← rowFeet_add, zero_add]
        exact Or.inr (Or.inl hψ)
      rw [mem_ball_zero_iff] at hw
      obtain ⟨-, -, rfl⟩ := (V.stack V').region.isFeet.injective ψ hψ' _ hφ c e w
        (mem_closedBall_zero_iff.2 (by linarith)) _ hv2 hwv
      linarith [hx.1])
    obtain ⟨hf, -⟩ | ⟨⟨z, hz', j, -, c, hc⟩ | ⟨z, hz', j, -, c, hc⟩, -⟩ :=
      isPicturePoint_one_iff.1 hP
    · obtain ⟨τ', ν', hf', -, -⟩ := (Region.isFrame_apply_iff hφ hv2).1 hf
      exact ⟨τ', ν', hf'⟩
    · rw [hc, standardFoot_zero_two] at hz
      linarith [hz.1, hz'.2, h.four_le_height]
    · rw [hc, standardFoot_zero_two] at hz
      have h1 : (V.stack V').height = V.height + V'.height := rfl
      linarith [hz.2, hz'.1, h'.four_le_height]

end FurtherNotions.RelativeHandlebody.OneHandlebody
