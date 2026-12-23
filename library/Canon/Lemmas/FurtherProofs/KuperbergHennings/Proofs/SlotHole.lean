/-
The lines which bend to a slit, near the hole above it.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlotSpeed

/-!
# The lines beside a slit and the hole

The lines beside a slit leave the hole above it when they go up: a line which is outside the hole at
one height is outside it at all greater heights, and the bump which makes the hole decreases along
it, up to a multiple of its speed.

## Main results

* `FurtherProofs.KuperbergHennings.slot_lt_of_lt`: a line does not come back to the hole.
* `FurtherProofs.KuperbergHennings.exists_hole_bound`: the bump along the lines.
-/

open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {ε X η : ℝ}

/-- The lines away from the slit are far from the hole. -/
theorem three_le_slotRoot (hε : 0 < ε) (hX : 25 < X ^ 2) (h : -1 ≤ ε * η) :
    3 ≤ slotRoot ε X η := by
  have h1 : (4 : ℝ) ≤ √(X ^ 2 - slotCut X * slotWidth η) :=
    Real.le_sqrt_of_sq_le (by linarith [lt_sub_slotCut_mul hX η])
  have h2 : slotSlack ε η ≤ 1 := by
    rcases le_total (-1) η with h2 | h2
    · rw [slotSlack_of_ge h2]
      exact zero_le_one
    · rw [slotSlack]
      nlinarith [ramp_le (v := -1 - η) (by linarith)]
  have h3 : slotCut X * slotSlack ε η ≤ 1 :=
    mul_le_one₀ (slotCut_le_one X) (mul_nonneg hε.le (ramp_nonneg _)) h2
  rw [slotRoot]
  linarith

/-- The function which shows whether a line has reached the slit increases when the line goes up. -/
theorem strictMonoOn_gap (hε : 0 < ε) :
    StrictMonoOn (fun η => -slotWidth η - slotSlack ε η ^ 2) (Iic (1 / 2)) := by
  have hd : ∀ η, HasDerivAt (fun η => -slotWidth η - slotSlack ε η ^ 2)
      (3 * (smoothTransition (1 - 2 * η) - smoothTransition (-4 / 3 - η)) +
        2 * slotSlack ε η * (ε * smoothTransition (-1 - η))) η := fun η => by
    have h1 := (hasDerivAt_ramp (1 - 2 * η)).comp η (((hasDerivAt_id η).const_mul 2).const_sub 1)
    have h2 := (hasDerivAt_ramp (-4 / 3 - η)).comp η ((hasDerivAt_id η).const_sub (-4 / 3))
    have h3 := (hasDerivAt_ramp (-1 - η)).comp η ((hasDerivAt_id η).const_sub (-1))
    refine ((((h1.div_const 2).sub h2).const_mul 3).neg.sub ((h3.const_mul ε).pow 2)).congr_deriv ?_
    simp only [slotSlack, Function.comp_apply]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun η _ => (hd η).continuousAt.continuousWithinAt) fun η hη => ?_
  rw [interior_Iic, mem_Iio] at hη
  rw [(hd η).deriv]
  have h0 := fun v => Real.smoothTransition.nonneg v
  have h1 : 0 ≤ slotSlack ε η := mul_nonneg hε.le (ramp_nonneg _)
  have h2 : 0 ≤ 2 * slotSlack ε η * (ε * smoothTransition (-1 - η)) :=
    mul_nonneg (mul_nonneg two_pos.le h1) (mul_nonneg hε.le (h0 _))
  rcases le_or_gt η (-(7 / 3)) with h3 | h3
  · have h4 : 0 < slotSlack ε η :=
      mul_pos hε (lt_of_lt_of_le (by linarith) (sub_one_le_ramp (-1 - η)))
    rw [Real.smoothTransition.one_of_one_le (x := 1 - 2 * η) (by linarith),
      Real.smoothTransition.one_of_one_le (x := -1 - η) (by linarith)]
    have h5 := Real.smoothTransition.le_one (-4 / 3 - η)
    have h6 : 0 < 2 * slotSlack ε η * (ε * 1) := by positivity
    linarith
  · have h4 : smoothTransition (-4 / 3 - η) < smoothTransition (1 - 2 * η) := by
      rcases le_or_gt η 0 with h5 | h5
      · rw [Real.smoothTransition.one_of_one_le (x := 1 - 2 * η) (by linarith)]
        exact Real.smoothTransition.lt_one_of_lt_one (by linarith)
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact Real.smoothTransition.pos_of_pos (by linarith)
    linarith

/-- **A line does not come back to the slit**, when it goes up. -/
theorem one_add_slotGap_pos (hε : 0 < ε) (h : 0 ≤ 1 + slotGap ε X η) {η' : ℝ} (hη : η < η') :
    0 < 1 + slotGap ε X η' := by
  have hc := slotCut_nonneg X
  have hT := Real.smoothTransition.monotone (show 2 * η ≤ 2 * η' by linarith)
  rcases hc.eq_or_lt with hc0 | hc0
  · rw [slotGap, ← hc0, zero_mul, add_zero]
    exact one_pos
  rcases le_or_gt η' (1 / 2) with h1 | h1
  · have h2 := strictMonoOn_gap hε (hη.le.trans h1) h1 hη
    simp only at h2
    have h3 : slotGap ε X η < slotGap ε X η' := by
      rw [slotGap, slotGap]
      exact mul_lt_mul_of_pos_left (by linarith) hc0
    linarith
  · rw [slotGap, slotWidth_of_ge h1.le, slotSlack_of_ge (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    have h4 : 0 ≤ slotCut X * (X ^ 2 - 0 - 0 ^ 2 + 2 * 1 - 1) := mul_nonneg hc (by nlinarith)
    linarith

/-- Beside the hole the distance from its centre increases when the line goes up. -/
theorem strictMonoOn_sub_slotWidth : StrictMonoOn (fun η => η ^ 2 - slotWidth η) (Ici (-1)) := by
  have hd : ∀ η, HasDerivAt (fun η => η ^ 2 - slotWidth η)
      (2 * η + 3 * (smoothTransition (1 - 2 * η) - smoothTransition (-4 / 3 - η))) η := fun η => by
    have h1 := (hasDerivAt_ramp (1 - 2 * η)).comp η (((hasDerivAt_id η).const_mul 2).const_sub 1)
    have h2 := (hasDerivAt_ramp (-4 / 3 - η)).comp η ((hasDerivAt_id η).const_sub (-4 / 3))
    refine ((hasDerivAt_pow 2 η).sub (((h1.div_const 2).sub h2).const_mul 3)).congr_deriv ?_
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun η _ => (hd η).continuousAt.continuousWithinAt) fun η hη => ?_
  rw [interior_Ici, mem_Ioi] at hη
  rw [(hd η).deriv, Real.smoothTransition.zero_of_nonpos (x := -4 / 3 - η) (by linarith)]
  rcases le_or_gt η 0 with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · linarith [Real.smoothTransition.nonneg (1 - 2 * η)]

/-- **A line does not come back to the hole**, when it goes up, nor to the slit. -/
theorem slot_lt_of_lt (hε : 0 < ε) (h₁ : 0 ≤ 1 + slotGap ε X η)
    (h₂ : 1 ≤ slotRoot ε X η ^ 2 + η ^ 2) (h₃ : -1 ≤ ε * η) {η' : ℝ} (h : η < η') :
    0 < 1 + slotGap ε X η' ∧ 1 < slotRoot ε X η' ^ 2 + η' ^ 2 := by
  refine ⟨one_add_slotGap_pos hε h₁ h, ?_⟩
  rcases lt_or_ge 25 (X ^ 2) with hX | hX
  · have := three_le_slotRoot hε hX (h₃.trans (mul_le_mul_of_nonneg_left h.le hε.le))
    nlinarith
  have hc := slotCut_of_le hX
  rcases lt_or_ge 1 |η'| with h4 | h4
  · have : 1 < η' ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 h4
    nlinarith [sq_nonneg (slotRoot ε X η')]
  have h5 := abs_le.1 h4
  -- the squared distance from the axis
  have hroot : ∀ u, -1 ≤ u → slotRoot ε X u = √(X ^ 2 - slotWidth u) := fun u hu => by
    rw [slotRoot, hc, slotSlack_of_ge hu, mul_zero, sub_zero, one_mul]
  have hsq : ∀ u, -1 ≤ u → X ^ 2 - slotWidth u ≤ slotRoot ε X u ^ 2 := fun u hu => by
    rw [hroot u hu]
    rcases le_total 0 (X ^ 2 - slotWidth u) with h6 | h6
    · rw [Real.sq_sqrt h6]
    · exact h6.trans (sq_nonneg _)
  have hgap : 1 + slotGap ε X (-1) = X ^ 2 - slotWidth (-1) := by
    rw [slotGap, hc, slotSlack_of_ge le_rfl, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  have hmono := strictMonoOn_sub_slotWidth
  have h6 := hsq η' h5.1
  rcases lt_or_ge η (-1) with h7 | h7
  · have h8 := one_add_slotGap_pos hε h₁ h7
    have h9 := hmono.monotoneOn (mem_Ici.2 le_rfl) h5.1 h5.1
    rw [hgap] at h8
    linarith
  · have h9 := hmono h7 h5.1 h
    simp only at h9
    rw [hroot η h7] at h₂
    rcases le_or_gt 0 (X ^ 2 - slotWidth η) with h10 | h10
    · rw [Real.sq_sqrt h10] at h₂
      linarith
    · rw [Real.sqrt_eq_zero_of_nonpos h10.le] at h₂
      obtain rfl : η = -1 := by nlinarith
      linarith

/-! ### The bump along a line -/

theorem holeBump_nonneg (t : ℝ) : 0 ≤ holeBump t := by
  rcases le_or_gt t 2 with h | h
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
  · rw [holeBump_of_ge (by linarith)]

theorem antitone_holeBump : Antitone holeBump := fun a b hab => by
  rcases le_or_gt (7 / 4) b with h | h
  · rw [holeBump_of_ge h]
    exact holeBump_nonneg a
  · exact mul_le_mul (Real.smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
      (Real.smoothTransition.nonneg _)

theorem deriv_holeBump_of_ge {t : ℝ} (h : 7 / 4 ≤ t) : deriv holeBump t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => by
    rw [holeBump_of_ge h]
    exact holeBump_nonneg u)

theorem exists_le_deriv_holeBump : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ t, 1 ≤ t → -deriv holeBump t ≤ κ := by
  have h : ContDiff ℝ 1 holeBump :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (contDiff_const.sub contDiff_id)
  obtain ⟨κ, hκ⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image
    (h.continuous_deriv le_rfl).neg.continuousOn
  refine ⟨max 1 κ, le_max_left _ _, fun t ht => ?_⟩
  rcases le_or_gt t 2 with h2 | h2
  · exact (hκ ⟨t, ⟨ht, h2⟩, rfl⟩).trans (le_max_right _ _)
  · rw [deriv_holeBump_of_ge (by linarith), neg_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- **The bump which makes the hole decreases along a line which goes up**, up to a multiple of its
speed, and at the edge of the hole the line leaves the hole. -/
theorem exists_hole_bound : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ ε X η, 0 < ε → ε ≤ 1 → IsSlotPoint ε X η →
    0 ≤ -deriv holeBump (slotRoot ε X η ^ 2 + η ^ 2) *
        (2 * slotRoot ε X η * slotSpeed ε X η + 2 * η) +
      κ * slotSpeed ε X η * (1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2)) ∧
    (slotRoot ε X η ^ 2 + η ^ 2 = 1 →
      0 < 2 * slotRoot ε X η * slotSpeed ε X η + 2 * η) := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_le_deriv_holeBump
  refine ⟨κ, hκ, fun ε X η hε hε' h => ?_⟩
  have hr := h.slotRoot_nonneg hε
  have hv : 0 ≤ slotSpeed ε X η := slotSpeed_nonneg hε
  have h1 := h.one_le
  have h2 := hκ' _ h1
  have h3 : 0 ≤ -deriv holeBump (slotRoot ε X η ^ 2 + η ^ 2) :=
    neg_nonneg.2 antitone_holeBump.deriv_nonpos
  have h4 : 0 ≤ 1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2) :=
    sub_nonneg.2 (holeBump_le_one_iff.2 h1)
  have h5 : 0 ≤ κ * slotSpeed ε X η * (1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2)) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hκ) hv) h4
  have h6 : 0 ≤ slotRoot ε X η * slotSpeed ε X η := mul_nonneg hr hv
  -- where the line leaves the hole
  suffices h7 : 0 < 2 * slotRoot ε X η * slotSpeed ε X η + 2 * η ∨
      slotRoot ε X η ^ 2 + η ^ 2 ≠ 1 ∧ 0 ≤ -deriv holeBump (slotRoot ε X η ^ 2 + η ^ 2) *
          (2 * slotRoot ε X η * slotSpeed ε X η + 2 * η) +
        κ * slotSpeed ε X η * (1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2)) by
    rcases h7 with h7 | h7
    · exact ⟨add_nonneg (mul_nonneg h3 h7.le) h5, fun _ => h7⟩
    · exact ⟨h7.2, fun h8 => absurd h8 h7.1⟩
  rcases le_or_gt (7 / 4) (slotRoot ε X η ^ 2 + η ^ 2) with h7 | h7
  · refine Or.inr ⟨by linarith, ?_⟩
    rw [deriv_holeBump_of_ge h7, neg_zero, zero_mul, zero_add]
    exact h5
  have hX : X ^ 2 ≤ 25 := by
    by_contra hX
    have := three_le_slotRoot hε (not_le.1 hX) h.height_le
    nlinarith [sq_nonneg η]
  rcases lt_or_ge 0 η with h8 | h8
  · exact Or.inl (by nlinarith)
  have hD : 0 < X ^ 2 - slotWidth η := by
    have := (h.cases hε).resolve_left (by linarith)
    simpa [slotCut_of_le hX] using this.2
  have hη : -(4 / 3) < η := by nlinarith [sq_nonneg (slotRoot ε X η)]
  have hroot : slotRoot ε X η = √(X ^ 2 - slotWidth η) - slotSlack ε η := by
    rw [slotRoot, slotCut_of_le hX, one_mul, one_mul]
  have hspeed : 3 ≤ 2 * slotSpeed ε X η * √(X ^ 2 - slotWidth η) := by
    have h9 : 0 ≤ ε * smoothTransition (-1 - η) * √(X ^ 2 - slotWidth η) :=
      mul_nonneg (mul_nonneg hε.le (Real.smoothTransition.nonneg _)) (Real.sqrt_nonneg _)
    have h10 : 3 / (2 * √(X ^ 2 - slotWidth η)) * √(X ^ 2 - slotWidth η) = 3 / 2 := by
      have := (Real.sqrt_pos.2 hD).ne'
      field_simp
    rw [slotSpeed, slotCut_of_le hX, Real.smoothTransition.one_of_one_le (x := 1 - 2 * η)
      (by linarith), Real.smoothTransition.zero_of_nonpos (x := -4 / 3 - η) (by linarith), sub_zero,
      mul_one, one_mul, one_mul]
    linarith
  rcases le_or_gt (-1) η with h9 | h9
  · left
    rw [slotSlack_of_ge h9, sub_zero] at hroot
    rw [← hroot] at hspeed
    linarith
  · refine Or.inr ⟨by nlinarith [sq_nonneg (slotRoot ε X η)], ?_⟩
    have h10 : slotSlack ε η ≤ -1 - η :=
      (mul_le_of_le_one_left (ramp_nonneg _) hε').trans (ramp_le (by linarith))
    have h11 : slotRoot ε X η ^ 2 + η ^ 2 - 1 ≤ 1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2) := by
      have : holeBump (slotRoot ε X η ^ 2 + η ^ 2) ≤ 2 - (slotRoot ε X η ^ 2 + η ^ 2) :=
        mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one _)
      linarith
    generalize slotRoot ε X η = r at *
    generalize slotSpeed ε X η = v at *
    generalize √(X ^ 2 - slotWidth η) = q at *
    have hq : 0 < q := by
      by_contra hq
      nlinarith [mul_nonneg hv (neg_nonneg.2 (not_lt.1 hq))]
    have h12 : 0 ≤ 2 * r * v + 2 * η + v * (r ^ 2 + η ^ 2 - 1) := by
      refine nonneg_of_mul_nonneg_left (b := 2 * q) ?_ (by linarith)
      have h13 : 0 ≤ 2 * r + r ^ 2 + η ^ 2 - 1 := by nlinarith
      have h14 := mul_le_mul_of_nonneg_right hspeed h13
      have h15 : q ≤ r - 1 - η := by linarith
      have h16 := mul_le_mul_of_nonpos_left h15 h8
      nlinarith [mul_nonneg hr (show 0 ≤ 4 / 3 + η by linarith)]
    rcases le_or_gt 0 (2 * r * v + 2 * η) with h13 | h13
    · exact add_nonneg (mul_nonneg h3 h13) h5
    · have h14 := mul_le_mul_of_nonpos_right h2 h13.le
      have h15 := mul_le_mul_of_nonneg_left h11 (mul_nonneg (zero_le_one.trans hκ) hv)
      have h16 := mul_nonneg (zero_le_one.trans hκ) h12
      linarith

end FurtherProofs.KuperbergHennings

end
