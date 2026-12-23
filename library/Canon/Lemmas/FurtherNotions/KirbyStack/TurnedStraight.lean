/-
A strand from below is turned to the upper side of a 1-handle: the frames near the handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.TurnedStrands

/-!
# Crossed handles without lower legs

In the picture of a stack of two handlebodies, one strand enters each 1-handle of the seam from
below and one from above.  An isotopy turns the lower strand to the upper side, and all bands stay
straight.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCrossed.exists_isTurned`
-/

open Set Function Filter Metric Topology RibbonGraphB Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace IsTurnAngle

variable {β : ℝ → ℝ} {b : ℝ}

/-- Near the coupon the turned leg is a ray. -/
theorem eventually_turnedLeg (h : IsTurnAngle β b) :
    ∀ᶠ x in 𝓝 1, turnedLeg β x = x • !₂[-(1 / 2), 0, √3 / 2] := by
  filter_upwards [h.eventually_eq] with x hx
  have h1 : 5 * π / 6 = π - π / 6 := by ring
  rw [turnedLeg, hx, h1, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six,
    Real.cos_pi_div_six]
  ext j
  fin_cases j <;> simp

end IsTurnAngle

namespace OneHandlebody

variable {s t n : ℕ} {V : OneHandlebody s t} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {β : ℝ → ℝ} {b : ℝ}

/-- **Turning a strand.**  An isotopy turns the lower strand through a crossed 1-handle to the upper
side of the coupons in its feet.  The bands stay straight, and the bands at the other feet do not
move. -/
theorem IsCrossed.exists_isTurned (h : V.IsCrossed g φ)
    (hg : V.IsStraight (cutRadius fun _ => 1) g) (hβ : IsTurnAngle β b) :
    ∃ f, IsIsotopyEnd (𝓡 3) univ f ∧ V.IsTurned g (fun i => f ∘ g i) φ β ∧
      V.IsStraight (cutRadius fun _ => 1) (fun i => f ∘ g i) ∧
      (∀ e, V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e false = ∅ ∧
        (V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e true).ncard = 2) ∧
      (∀ p τ ν, (∀ e, p ∉ φ e '' ball 0 2) →
        (V.region.IsFrame id (fun i => f ∘ g i) p τ ν ↔ V.region.IsFrame id g p τ ν)) ∧
      ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
        (V.region.IsFrame (ψ e) (fun i => f ∘ g i) v τ ν ↔ V.region.IsFrame (ψ e) g v τ ν) := by
  have hφ : φ ∈ V.region.feet := V.mem_feet h.mem
  obtain ⟨f, hf, h1, h2⟩ := exists_turn hg.isBandGerm h.mem hβ fun v τ ν hv hf => by
    obtain ⟨h0, h1, h2, -⟩ := h.of_isFrame false v τ ν (hv.2.trans_lt hβ.lt_two) hf
    exact ⟨h1, (lt_or_gt_of_ne h2).imp (fun h => ⟨h0, h⟩) fun h => by rwa [h0, abs_zero, mul_zero]⟩
  have hball : ∀ e, φ e '' {w | ‖w‖ ∈ Ioo b⁻¹ b} ⊆ φ e '' ball 0 2 := fun e =>
    image_mono fun w hw => mem_ball_zero_iff.2 (hw.2.trans hβ.lt_two)
  have h6 : ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
      (V.region.IsFrame (ψ e) (fun i => f ∘ g i) v τ ν ↔ V.region.IsFrame (ψ e) g v τ ν) :=
    fun ψ hψ hne e v hv τ ν => h1 _ v τ ν (V.region.isFeet.contDiff ψ hψ e).continuous.continuousAt
      fun d hd => by
        obtain ⟨w, hw, hwv⟩ := hball d hd
        exact hne (V.region.isFeet.injective φ hφ ψ hψ d e w (ball_subset_closedBall hw) v hv
          hwv).1.symm
  have hsm : ∀ (i : Fin 3) (c : ℝ), (EuclideanSpace.single i c : Space) =
      c • EuclideanSpace.single i 1 := fun i c => by
    ext j
    fin_cases i <;> fin_cases j <;> simp
  -- the bands near the coupons of the handle
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.1 hβ.eventually_turnedLeg
  have key : ∀ e v τ ν, |‖v‖ - 1| < min δ (1 / 4) →
      V.region.IsFrame (φ e) (fun i => f ∘ g i) v τ ν →
      (v = EuclideanSpace.single 2 ‖v‖ ∨ v = ‖v‖ • !₂[-(1 / 2), 0, √3 / 2]) ∧ (∃ a : ℝ, τ = a • v) ∧
        ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b := by
    intro e v τ ν hv hfr
    obtain ⟨hv1, hv2⟩ := lt_min_iff.1 hv
    rw [abs_lt] at hv2
    have hvs : v ∈ shell := ⟨by linarith, by linarith⟩
    obtain ⟨w, τ', ν', hw, rfl, rfl, rfl⟩ := (h2 e v hvs τ ν).1 hfr
    rw [norm_turnLower] at hv1 hv2 ⊢
    obtain ⟨h0, h3, h4, ⟨a, rfl⟩, c, hc, a', rfl⟩ := h.of_isFrame e w _ _ (by linarith) hw
    have h5 : w = EuclideanSpace.single 2 (w 2) := eq_single_two h0 h3
    have hn : ‖w‖ = |w 2| := by
      rw [h5, PiLp.norm_single, Real.norm_eq_abs]
      simp
    obtain ⟨h7, h8, h9⟩ : (turnLower β w = EuclideanSpace.single 2 ‖w‖ ∨
        turnLower β w = ‖w‖ • !₂[-(1 / 2), 0, √3 / 2]) ∧
        fderiv ℝ (turnLower β) w w = turnLower β w ∧
        fderiv ℝ (turnLower β) w (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      rcases lt_or_gt_of_ne h4 with h4 | h4
      · have hx : 0 < ‖w‖ := by linarith
        have h7 : w = EuclideanSpace.single 2 (-‖w‖) := by rwa [hn, abs_of_neg h4, neg_neg]
        have h8 : turnedLeg β =ᶠ[𝓝 ‖w‖] fun y => y • !₂[-(1 / 2), 0, √3 / 2] := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (show ‖w‖ ∈ ball 1 δ from hv1)] with y hy
          exact hu hy
        have h9 : turnLower β w = turnedLeg β ‖w‖ := by
          conv_lhs => rw [h7]
          exact turnLower_single β hx
        have h10 : deriv (turnedLeg β) ‖w‖ = !₂[-(1 / 2), 0, √3 / 2] := by
          rw [h8.deriv_eq, ((hasDerivAt_id' ‖w‖).smul_const _).deriv, one_smul]
        refine ⟨Or.inr (h9.trans h8.eq_of_nhds), ?_, ?_⟩
        · have h11 := fderiv_turnLower_single_two hβ.contDiff hx
          rw [← h7, h10] at h11
          refine (congrArg _ (h7.trans (hsm 2 _))).trans ?_
          rw [map_smul, h11, h9, h8.eq_of_nhds, neg_smul_neg]
        · have h11 := fderiv_turnLower_single_one hβ.contDiff hx
          rwa [← h7] at h11
      · rw [turnLower_of_pos h4, fderiv_turnLower_of_pos h4, fderiv_turnLower_of_pos h4]
        exact ⟨Or.inl (by rwa [hn, abs_of_pos h4]), rfl, rfl⟩
    refine ⟨h7, ⟨a, by rw [map_smul, h8]⟩, c, hc, a', ?_⟩
    rw [map_sub, map_smul, h8, hsm 1 c, map_smul, h9]
  have hsqrt : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hleg : ∀ e v τ ν, ‖v‖ = 1 → V.region.IsFrame (φ e) (fun i => f ∘ g i) v τ ν →
      v = EuclideanSpace.single 2 1 ∨ v = !₂[-(1 / 2), 0, √3 / 2] := fun e v τ ν hv hfr => by
    have h3 := (key e v τ ν (by
      rw [hv, sub_self, abs_zero]
      exact lt_min hδ (by norm_num)) hfr).1
    rwa [hv, one_smul] at h3
  refine ⟨f, hf, h2, ⟨hf.isBandGerm hg.isBandGerm, hg.isCut, ?_⟩, fun e => ⟨?_, ?_⟩,
    fun p τ ν hp => h1 id p τ ν continuousAt_id fun e he => hp e (hball e he), h6⟩
  · obtain ⟨δ', hδ', hr⟩ := hg.exists_radial
    refine ⟨min (min δ (1 / 4)) δ', lt_min (lt_min hδ (by norm_num)) hδ',
      fun ψ hψ e v τ ν hv hfr => ?_⟩
    obtain ⟨hv1, hv2⟩ := lt_min_iff.1 hv
    by_cases hne : ψ = φ
    · subst hne
      rw [cutRadius_one] at hv1
      obtain ⟨h3, h4⟩ := key e v τ ν hv1 hfr
      have hv0 : 0 < ‖v‖ := by linarith [(abs_lt.1 (lt_min_iff.1 hv1).2).1]
      obtain h3 | h3 := h3
      · refine ⟨?_, ?_, h4⟩
        · rw [h3]
          simp
        · rw [h3]
          simpa using hv0
      · refine ⟨?_, ?_, h4⟩
        · rw [h3]
          simp
        · rw [h3]
          show |‖v‖ * -(1 / 2)| < |‖v‖ * (√3 / 2)|
          rw [mul_neg, abs_neg, abs_of_pos (mul_pos hv0 (by norm_num)),
            abs_of_pos (mul_pos hv0 (by linarith))]
          exact mul_lt_mul_of_pos_left (by linarith) hv0
    · have hv3 : v ∈ closedBall (0 : Space) 2 := by
        rw [cutRadius_one] at hv1
        rw [mem_closedBall_zero_iff]
        linarith [(abs_lt.1 (lt_min_iff.1 hv1).2).2]
      exact hr ψ hψ e v τ ν hv2 ((h6 ψ hψ hne e v hv3 τ ν).1 hfr)
  · refine eq_empty_of_forall_notMem ?_
    rintro v ⟨h3, h4, τ, ν, hfr⟩
    rw [cutRadius_one] at h3
    have h5 : v 2 < 0 := by simpa [outward] using h4
    obtain h6 | h6 := hleg e v τ ν h3 hfr <;> rw [h6] at h5
    · simp at h5
      linarith
    · exact h5.not_gt (half_pos (by linarith))
  · have h3 : V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e true =
        {EuclideanSpace.single 2 1, !₂[-(1 / 2), 0, √3 / 2]} := by
      refine Subset.antisymm ?_ ?_
      · rintro v ⟨h3, -, τ, ν, hfr⟩
        rw [cutRadius_one] at h3
        exact hleg e v τ ν h3 hfr
      · have hex : ∀ top, ∃ τ ν, V.region.IsFrame (φ e) (fun i => f ∘ g i)
            (turnLower β (EuclideanSpace.single 2 (outward top))) τ ν := fun top => by
          obtain ⟨τ, ν, h3⟩ := h.exists_isFrame e top 1 ⟨le_rfl, one_lt_two⟩
          rw [mul_one] at h3
          refine ⟨_, _, (h2 e _ ?_ _ _).2 ⟨_, τ, ν, h3, rfl, rfl, rfl⟩⟩
          have h4 : ‖turnLower β (EuclideanSpace.single 2 (outward top))‖ = 1 := by
            cases top <;> simp [norm_turnLower, outward]
          rw [shell, mem_ofPred_eq, h4]
          norm_num
        have hmem : ∀ v : Space, (∃ top, turnLower β (EuclideanSpace.single 2 (outward top)) = v) →
            ‖v‖ = 1 → 0 < v 2 → v ∈ V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e true := by
          rintro _ ⟨top, rfl⟩ h4 h5
          exact ⟨h4.trans (cutRadius_one φ e).symm, by simpa [outward] using h5, hex top⟩
        rintro v (rfl | rfl)
        · exact hmem _ ⟨true, if_neg (by simp [outward])⟩ (by simp) (by simp)
        · have h4 : turnLower β (EuclideanSpace.single 2 (outward false)) =
              !₂[-(1 / 2), 0, √3 / 2] :=
            (turnLower_single β one_pos).trans ((hu (by rwa [dist_self])).trans (one_smul _ _))
          refine hmem _ ⟨false, h4⟩ ?_ (half_pos (by linarith))
          rw [← h4, norm_turnLower]
          simp [outward]
    rw [h3, ncard_pair]
    intro h4
    have h5 : (0 : ℝ) = -(1 / 2) := by simpa using congrArg (fun v : Space => v 0) h4
    norm_num at h5

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
