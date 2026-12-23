/-
The levels about a quarter of the turns are between those at the meridian and at the depth.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.StrandBand

/-!
# The quarter turn

The step is one half on the meridian and below one eighth near the left end of its climb.  So for
large negative `N` the twist of any strand falls there, and the levels within a bound of `N / 4`
lie between its values at the meridian and at that depth.

## Main results

* `FloerTheory.NegativeDefinite.exists_quarterTurn`: the depth and the levels.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The step at an integer is half way. -/
theorem periodicStep_id_zero {W : ℝ} (hW : 0 < W) (hW2 : W < 1 / 2) :
    Real.periodicStep 0 (2 * W) id 0 = 1 / 2 := by
  rw [periodicStep_id_eq hW hW2 0 (u := 0) (by simp; linarith)]
  have hsym : ∀ s : ℝ, Real.smoothTransition s + Real.smoothTransition (1 - s) = 1 := fun s => by
    have h := Real.smoothTransition.pos_denom s
    simp only [Real.smoothTransition, sub_sub_cancel]
    rw [add_comm (expNegInvGlue (1 - s)) (expNegInvGlue s), ← add_div, div_self h.ne']
  have h := hsym (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simp only [Int.cast_zero, sub_zero, zero_add, Real.smoothStep]
  rw [show ((0 : ℝ) - -W) / (W - -W) = 1 / 2 by field_simp; ring]
  linarith

/-- **The quarter turn.**  Some depth and width, independent of `N`, serve every strand of
slope at most `L` and offset at most `M`: for large negative `N` its twist falls and every level
within `B` of `N / 4` is between its turns at the meridian and at the depth. -/
theorem exists_quarterTurn {W : ℝ} (hW : 0 < W) (hW2 : W < 1 / 2) :
    ∃ w b : ℝ, 0 < w ∧ w < b ∧ b < W ∧ ∀ L M B : ℝ, ∃ N₀ : ℕ, ∀ N : ℤ, N ≤ -(N₀ : ℤ) →
      ∀ (c : ℝ) (γ : ℝ → ℝ),
        (∀ y ∈ Ioo (-W) W, DifferentiableAt ℝ γ y ∧ |deriv γ y| ≤ L) →
        |c - γ 0| ≤ M → |c - γ w| ≤ M →
        AntitoneOn (fun u => c + N * Real.periodicStep 0 (2 * W) id u - γ (-u)) (Icc (-b) b) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ B →
          (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id 0 - γ 0))
            (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id (-w) - γ w)) := by
  set P := Real.periodicStep 0 (2 * W) id
  have hP : ContDiff ℝ ∞ P := contDiff_periodicStep_id hW hW2
  have hleft : P (-W) = 0 := by
    rw [show P (-W) = _ from periodicStep_id_eq hW hW2 0 (u := -W) (by
      simp only [Int.cast_zero, sub_zero, abs_neg, abs_of_pos hW]; linarith)]
    simp [Real.smoothStep_of_le (show -W < W by linarith) le_rfl]
  have hev : ∀ᶠ w in 𝓝[<] W, P (-w) < 1 / 8 ∧ 0 < w := by
    refine ((((hP.continuous.comp continuous_neg).tendsto W).eventually
      (eventually_lt_nhds (show P (-W) < 1 / 8 by rw [hleft]; norm_num))).and
        (eventually_gt_nhds hW)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, ⟨hw8, hw⟩, hwW : w < W⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨w, (w + W) / 2, hw, by linarith [hwW], by linarith [hwW], fun L M B => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_antitoneOn_twist hW hW2 (b := (w + W) / 2) (by linarith)
    (by linarith [hwW]) L
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 * (|M| + |B| + 1))
  refine ⟨max N₁ N₂, fun N hN c γ hγ hM0 hMw => ⟨hN₁ N (hN.trans (by simp)) c γ hγ,
    fun ε hε hε' j hj => ?_⟩⟩
  have hNR : (N : ℝ) ≤ -(N₂ : ℝ) := by
    have : N ≤ -(N₂ : ℤ) := hN.trans (by simp)
    exact_mod_cast this
  have h1 : (N : ℝ) * P 0 = N / 2 := by
    rw [show P 0 = 1 / 2 from periodicStep_id_zero hW hW2]; ring
  have h2 : (N : ℝ) / 8 ≤ N * P (-w) := by
    nlinarith [mul_le_mul_of_nonpos_left hw8.le
      (show (N : ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) N₂])]
  obtain ⟨h3, h4⟩ := abs_le.1 hj
  obtain ⟨h5, h6⟩ := abs_le.1 hM0
  obtain ⟨h7, h8⟩ := abs_le.1 hMw
  have h9 := le_abs_self M
  have h10 := le_abs_self B
  rw [h1]
  constructor <;> linarith

end FloerTheory.NegativeDefinite

end
