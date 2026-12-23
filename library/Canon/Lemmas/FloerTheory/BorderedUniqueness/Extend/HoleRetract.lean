/-
The retraction of a punctured chart onto the outside of a small disc.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Curves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.RadialShift

/-!
# Retracting onto the outside of a small disc

In the chart at the puncture of a bordered diagram a point is pushed along the segment from the
centre `3/4` until it is at distance `ε` from it.  This is a retraction of the surface without
the centre onto the complement of the open disc of radius `ε` about it.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.holeRetract`: the retraction.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.holeRetract_spec`: where it maps to.
* `FloerTheory.BorderedUniqueness.Extend.continuousOn_holeRetract`: it is continuous.
-/

open Set Metric BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {ε : ℝ}

open Classical in
/-- The retraction off the disc of radius `ε` about `3/4`. -/
def holeRetract (H : AnalyticBorderedDiagram Z) (ε : ℝ) (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then
    H.endChart.symm (3 / 4 + ((max 1 (ε / ‖H.endChart x - 3 / 4‖) : ℝ) : ℂ) *
      (H.endChart x - 3 / 4))
  else x

/-- A pushed coordinate is in the chart at the larger of its distance from the centre and `ε`. -/
theorem pushed_coordinate (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {u : ℂ} (hu : u ≠ 0) :
    ‖((max 1 (ε / ‖u‖) : ℝ) : ℂ) * u‖ = max ‖u‖ ε ∧
      (‖3 / 4 + u‖ < 1 → ‖3 / 4 + ((max 1 (ε / ‖u‖) : ℝ) : ℂ) * u‖ < 1) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmax : 0 ≤ max 1 (ε / ‖u‖) := zero_le_one.trans (le_max_left _ _)
  have heq : ‖((max 1 (ε / ‖u‖) : ℝ) : ℂ) * u‖ = max ‖u‖ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmax, max_mul_of_nonneg _ _ hn.le,
      one_mul, div_mul_cancel₀ _ hn.ne']
  refine ⟨heq, fun h => ?_⟩
  rcases le_total ε ‖u‖ with hle | hle
  · rwa [max_eq_left ((div_le_one hn).2 hle), Complex.ofReal_one, one_mul]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [heq, max_eq_right hle, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    linarith [hε.2]

/-- Off the open disc nothing moves. -/
theorem holeRetract_of_notMem (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {x : H.Surface}
    (hx : x ∉ H.endChart.symm '' ball (3 / 4) ε) : holeRetract H ε x = x := by
  by_cases hs : x ∈ H.endChart.source
  · have hn : ε ≤ ‖H.endChart x - 3 / 4‖ := not_lt.1 fun h =>
      hx ⟨_, by rwa [mem_ball, dist_eq_norm], H.endChart.left_inv hs⟩
    rw [holeRetract, if_pos hs, max_eq_left ((div_le_one (hε.1.trans_le hn)).2 hn),
      Complex.ofReal_one, one_mul, add_sub_cancel, H.endChart.left_inv hs]
  · rw [holeRetract, if_neg hs]

theorem chart_sub_ne_zero {x : H.Surface} (hs : x ∈ H.endChart.source)
    (hne : x ≠ H.endChart.symm (3 / 4)) : H.endChart x - 3 / 4 ≠ 0 := fun h =>
  hne (by rw [← sub_eq_zero.1 h, H.endChart.left_inv hs])

/-- Off the centre the image is off the open disc; only points of that disc move, onto its
circle. -/
theorem holeRetract_spec (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {x : H.Surface}
    (hne : x ≠ H.endChart.symm (3 / 4)) :
    holeRetract H ε x ∉ H.endChart.symm '' ball (3 / 4) ε ∧
      (holeRetract H ε x ≠ x → holeRetract H ε x ∈ H.endChart.symm '' sphere (3 / 4) ε) := by
  by_cases hx : x ∈ H.endChart.symm '' ball (3 / 4) ε
  · obtain ⟨z, hz, rfl⟩ := hx
    have hz1 : ‖z‖ < 1 := by
      rw [mem_ball, dist_eq_norm] at hz
      calc ‖z‖ = ‖3 / 4 + (z - 3 / 4)‖ := by rw [add_sub_cancel]
        _ ≤ ‖(3 / 4 : ℂ)‖ + ‖z - 3 / 4‖ := norm_add_le _ _
        _ < 1 := by
          rw [show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
          linarith [hε.2]
    have hzt := mem_endChart_target H hz1
    have hs := H.endChart.map_target hzt
    have hu := chart_sub_ne_zero hs hne
    rw [H.endChart.right_inv hzt] at hu
    obtain ⟨hn, hball⟩ := pushed_coordinate hε hu
    have ht := mem_endChart_target H (hball (by rwa [add_sub_cancel]))
    have hval : ‖(3 / 4 + ((max 1 (ε / ‖z - 3 / 4‖) : ℝ) : ℂ) * (z - 3 / 4)) - 3 / 4‖ = ε := by
      rw [add_sub_cancel_left, hn, max_eq_right]
      rw [mem_ball, dist_eq_norm] at hz
      exact hz.le
    have hr : holeRetract H ε (H.endChart.symm z) =
        H.endChart.symm (3 / 4 + ((max 1 (ε / ‖z - 3 / 4‖) : ℝ) : ℂ) * (z - 3 / 4)) := by
      rw [holeRetract, if_pos hs, H.endChart.right_inv hzt]
    rw [hr]
    refine ⟨fun ⟨v, hv, hve⟩ => ?_, fun _ => ⟨_, by rwa [mem_sphere, dist_eq_norm], rfl⟩⟩
    have hvt : v ∈ H.endChart.target := mem_endChart_target H (by
      rw [mem_ball, dist_eq_norm] at hv
      calc ‖v‖ = ‖3 / 4 + (v - 3 / 4)‖ := by rw [add_sub_cancel]
        _ ≤ ‖(3 / 4 : ℂ)‖ + ‖v - 3 / 4‖ := norm_add_le _ _
        _ < 1 := by
          rw [show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
          linarith [hε.2])
    rw [H.endChart.symm.injOn hvt ht hve, mem_ball, dist_eq_norm, hval] at hv
    exact lt_irrefl _ hv
  · rw [holeRetract_of_notMem hε hx]
    exact ⟨hx, fun h => absurd rfl h⟩

/-- The retraction is continuous off the centre. -/
theorem continuousOn_holeRetract (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    ContinuousOn (holeRetract H ε) {H.endChart.symm (3 / 4)}ᶜ := by
  intro x hne
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hs : x ∈ H.endChart.source
  · have hu := chart_sub_ne_zero hs hne
    have h1 : ContinuousAt
        (fun v : ℂ => 3 / 4 + ((max 1 (ε / ‖v - 3 / 4‖) : ℝ) : ℂ) * (v - 3 / 4))
        (H.endChart x) := by
      fun_prop (disch := simp [hu])
    have hlt : ‖3 / 4 + (H.endChart x - 3 / 4)‖ < 1 := by
      rw [add_sub_cancel]
      exact mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
    refine ((ContinuousAt.comp_of_eq (H.endChart.continuousAt_symm
      (mem_endChart_target H ((pushed_coordinate hε hu).2 hlt))) h1 rfl).comp
        (H.endChart.continuousAt hs)).congr ?_
    filter_upwards [H.endChart.open_source.mem_nhds hs] with y hy
    simp [holeRetract, hy]
  · refine continuousAt_id.congr ?_
    have hsub : ball (3 / 4 : ℂ) ε ⊆ closedBall 0 (7 / 8) := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖3 / 4 + (z - 3 / 4)‖ := by rw [add_sub_cancel]
        _ ≤ ‖(3 / 4 : ℂ)‖ + ‖z - 3 / 4‖ := norm_add_le _ _
        _ ≤ 7 / 8 := by
          rw [show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
          linarith [hε.2]
    filter_upwards [(Nice.isClosed_disc H (r := 7 / 8) (by norm_num)).isOpen_compl.mem_nhds
      (notMem_disc H hs (closedBall_subset_ball (by norm_num)))] with y hy
    exact (holeRetract_of_notMem hε fun h => hy (image_mono hsub h)).symm

end FloerTheory.BorderedUniqueness.Extend

end
