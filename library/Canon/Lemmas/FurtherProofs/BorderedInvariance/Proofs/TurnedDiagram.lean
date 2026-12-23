/-
Bordered diagrams with the ends of the arcs turned to given directions.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendDiagram
import Canon.Lemmas.FurtherProofs.BorderedGlue.Shrunk
import Canon.Lemmas.FurtherProofs.BorderedInvariance.EndMatch
import Canon.Lemmas.FurtherProofs.BorderedInvariance.EndTurn

/-!
# Diagrams with turned ends

A homeomorphism of the surface that turns the ends of the arcs carries a diagram to one on the same
surface, with half the chart at the puncture, whose ends have the new directions.

## Main definitions

* `FurtherProofs.BorderedInvariance.EndTurn.diagram`: the new diagram.
* `FurtherProofs.BorderedInvariance.EndTurn.endMatch`: the homeomorphism identifies the two.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric HeegaardFloer BorderedFloer FloerAnalysis FloerTheory.BorderedSides

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {b : Fin (4 * k) → ℝ}

/-- One half is a radius. -/
theorem half_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num

namespace EndTurn

variable (T : EndTurn H b)

/-- The disc that the homeomorphism moves lies in the chart. -/
theorem moved_subset (H : AnalyticBorderedDiagram Z) :
    H.endChart.symm '' closedBall 0 (3 / 4) ⊆ H.endChart.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact H.endChart.map_target
    (H.endChart_spec.2.2.1 ▸ closedBall_subset_ball (by norm_num) hz)

/-- The moved disc is closed. -/
theorem isClosed_moved (H : AnalyticBorderedDiagram Z) :
    IsClosed (H.endChart.symm '' closedBall 0 (3 / 4)) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  exact ((isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono
    (H.endChart_spec.2.2.1 ▸ closedBall_subset_ball (by norm_num)))).isClosed

/-- Points off the chart are fixed. -/
theorem map_of_notMem {x : H.Surface} (hx : x ∉ H.endChart.source) : T.map x = x :=
  T.fixed x fun h => hx (moved_subset H h)

/-- Near the puncture only the directions change, at every point. -/
theorem map_symm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : T.map (H.endChart.symm z) =
    H.endChart.symm (‖z‖ * Complex.exp (T.turn (clockwise z) * Complex.I)) := by
  conv_lhs => rw [← norm_mul_exp_clockwise z]
  exact T.map_polar _ ⟨norm_nonneg z, hz⟩ _ (Ioc_subset_Icc_self (clockwise_mem z))

/-- The puncture is fixed. -/
theorem map_puncture : T.map H.puncture = H.puncture := by
  have h := T.map_symm (z := 0) (by norm_num)
  rwa [norm_zero, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
    H.endChart.left_inv H.endChart_spec.1] at h

/-- A curve off the chart is carried to itself. -/
theorem image_of_disjoint {s : Set H.Surface} (hs : Disjoint s H.endChart.source) :
    T.map '' s = s :=
  (image_congr fun _ hx => T.map_of_notMem (disjoint_left.1 hs hx)).trans (image_id' s)

/-- It is smooth off the puncture. -/
theorem contMDiffAt {x : H.Surface} (hx : x ≠ H.puncture) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T.map x :=
  T.contMDiffOn.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)

/-- A ray is met at its direction only. -/
theorem eq_polar_iff {z : ℂ} (hz : z ≠ 0) {α : ℝ} (hα : α ∈ Ioo (-(2 * π)) 0) :
    z = (‖z‖ : ℂ) * Complex.exp (α * Complex.I) ↔ clockwise z = α :=
  ⟨fun h => by rw [h, clockwise_polar (norm_pos_iff.2 hz) (Ioo_subset_Ioc_self hα)],
    fun h => by rw [← h, norm_mul_exp_clockwise]⟩

include T in
/-- The new directions are between those of the basepoint. -/
theorem direction_mem (q : Fin (4 * k)) : b q ∈ Ioo (-(2 * π)) 0 := by
  rw [← T.turn_angle q]
  exact ⟨T.turn_full.symm.trans_lt (T.strictMono_turn (H.angle_spec.2 q).1),
    (T.strictMono_turn (H.angle_spec.2 q).2).trans_eq T.turn_zero⟩

/-- In half the chart the turned arcs are the rays in the new directions. -/
theorem symm_mem_range_iff (i : Fin (2 * k)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    H.endChart.symm (((1 / 2 : ℝ) : ℂ) * z) ∈ range (T.map ∘ H.arc i) ↔
      z = 0 ∨ ∃ q, Z.matching q = i ∧ z = (‖z‖ : ℂ) * Complex.exp ((b q : ℂ) * Complex.I) := by
  rw [mem_ball_zero_iff] at hz
  rcases eq_or_ne z 0 with rfl | h0
  · simp only [mul_zero, true_or, iff_true]
    refine ⟨1, ?_⟩
    rw [comp_apply, (H.arc_spec.1 i).2.1, T.map_puncture, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  -- the direction before the turn
  obtain ⟨α, hα, hαz⟩ := intermediate_value_Icc (by linarith [Real.two_pi_pos])
    T.continuous_turn.continuousOn (show clockwise z ∈ Icc (T.turn (-(2 * π))) (T.turn 0) by
      rw [T.turn_full, T.turn_zero]; exact Ioc_subset_Icc_self (clockwise_mem z))
  have hα' : α ∈ Ioc (-(2 * π)) 0 := ⟨hα.1.lt_of_ne fun h => by
    rw [← h, T.turn_full] at hαz
    exact (clockwise_mem z).1.ne hαz, hα.2⟩
  set w : ℂ := ((‖z‖ / 2 : ℝ) : ℂ) * Complex.exp (α * Complex.I) with hw
  have hwn : ‖w‖ = ‖z‖ / 2 := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hwc : clockwise w = α := clockwise_polar (by positivity) hα'
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hwn ▸ by positivity)
  have hmap : T.map (H.endChart.symm w) = H.endChart.symm (((1 / 2 : ℝ) : ℂ) * z) := by
    rw [T.map_symm (by linarith), hwn, hwc, hαz]
    conv_rhs => rw [← norm_mul_exp_clockwise z]
    congr 1
    push_cast
    ring
  rw [← hmap, range_comp, T.map.injective.mem_set_image,
    H.arc_rays i w (mem_ball_zero_iff.2 (by linarith)), or_iff_right hw0, or_iff_right h0]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [eq_polar_iff hw0 (H.angle_spec.2 q), eq_polar_iff h0 (T.direction_mem q), hwc, ← hαz,
    ← T.turn_angle q, T.strictMono_turn.injective.eq_iff]

/-- Where a turned arc meets a circle off the chart it is the arc itself. -/
theorem eventuallyEq_arc {i : Fin (2 * k)} {s : Circle} {y : H.Surface}
    (hy : y ∉ H.endChart.source) (h : T.map (H.arc i s) = y) :
    H.arc i s = y ∧ T.map ∘ H.arc i =ᶠ[𝓝 s] H.arc i := by
  have hs : H.arc i s = y := T.map.injective (h.trans (T.map_of_notMem hy).symm)
  refine ⟨hs, eventually_of_mem (((H.arc_spec.1 i).1.continuous.continuousAt).preimage_mem_nhds
    ((isClosed_moved H).isOpen_compl.mem_nhds fun h' => hy ?_)) fun t ht => T.fixed _ ht⟩
  exact moved_subset H (hs ▸ h')

/-- **The diagram with turned ends.** -/
def diagram (hb : StrictAnti b) : AnalyticBorderedDiagram Z where
  Surface := H.Surface
  topology := H.topology
  chartedSpace := H.chartedSpace
  riemannSurface := H.riemannSurface
  compactSpace := H.compactSpace
  connectedSpace := H.connectedSpace
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec
  puncture := H.puncture
  endChart := H.shrunkChart half_mem.1.ne'
  endChart_spec := (BorderedGlue.shrinkTo H half_mem).endChart_spec
  angle := b
  angle_spec := ⟨hb, T.direction_mem⟩
  beta := H.beta
  alpha := H.alpha
  arc i := T.map ∘ H.arc i
  circle_spec := (BorderedGlue.shrinkTo H half_mem).circle_spec
  arc_spec := by
    refine ⟨fun i => ⟨T.map.isEmbedding.comp (H.arc_spec.1 i).1, ?_, fun s hs => ?_, fun i' => ?_⟩,
      fun i i' hi => ?_⟩
    · rw [comp_apply, (H.arc_spec.1 i).2.1, T.map_puncture]
    · obtain ⟨he, h1, hsm, -⟩ := H.arc_spec.1 i
      have hp : H.arc i s ≠ H.puncture := fun h => hs (he.injective (h.trans h1.symm))
      obtain ⟨hc, hv⟩ := hsm s hs
      have hm := T.contMDiffAt hp
      refine ⟨hm.comp s hc, ?_⟩
      rw [velocity_comp_of_contMDiffAt hc (hm.mdifferentiableAt (by simp))]
      exact fun h => hv ((fun (L : ℂ →L[ℝ] ℂ) (hd : L.det ≠ 0) =>
        (L.toContinuousLinearEquivOfDetNeZero hd).injective) _ (T.positive _ hp).ne'
          (h.trans (map_zero _).symm))
    · rw [range_comp, ← T.image_of_disjoint (H.circle_spec.2.1 i').2,
        disjoint_image_iff T.map.injective]
      exact (H.arc_spec.1 i).2.2.2 i'
    · rw [range_comp, range_comp, ← image_inter T.map.injective, H.arc_spec.2 i i' hi,
        image_singleton, T.map_puncture]
  arc_rays i z hz := by
    rw [H.shrunkChart_symm_apply]
    exact T.symm_mem_range_iff i hz
  transverse := by
    refine ⟨H.transverse.1, fun i j s t h => ?_⟩
    obtain ⟨h1, h2⟩ := T.eventuallyEq_arc
      (disjoint_left.1 (H.circle_spec.1 j).2 (mem_range_self t)) h
    rw [velocity_congr_of_eventuallyEq h2]
    exact H.transverse.2 i j s t h1
  connected := by
    refine ⟨?_, H.connected.2⟩
    have h : ({H.puncture} ∪ (⋃ i, range (H.alpha i)) ∪ ⋃ i, range (T.map ∘ H.arc i))ᶜ =
        T.map '' H.alphaSetᶜ := by
      rw [image_compl_eq T.map.bijective, AnalyticBorderedDiagram.alphaSet, image_union,
        image_union, image_singleton, T.map_puncture, image_iUnion, image_iUnion]
      simp only [range_comp, T.image_of_disjoint (H.circle_spec.2.1 _).2]
    rw [h]
    exact H.connected.1.image _ T.map.continuous.continuousOn

/-- **The homeomorphism identifies the diagram with the turned one.** -/
def endMatch (hb : StrictAnti b) : EndMatch H (T.diagram hb) where
  map := T.map
  contMDiffOn := T.contMDiffOn
  contMDiffOn_symm := T.contMDiffOn_symm
  positive := T.positive
  map_puncture := T.map_puncture
  map_end q := by
    have hray : ∀ r ∈ Icc (0 : ℝ) (1 / 2),
        T.map (H.endChart.symm (r * Complex.exp (H.angle q * Complex.I))) =
          H.endChart.symm (r * Complex.exp (b q * Complex.I)) := fun r hr => by
      rw [T.map_polar r hr _ (Ioo_subset_Icc_self (H.angle_spec.2 q)), T.turn_angle]
    have hnew : ∀ r : ℝ, (T.diagram hb).endChart.symm
        (r * Complex.exp ((T.diagram hb).angle q * Complex.I)) =
          H.endChart.symm ((r / 2 : ℝ) * Complex.exp (b q * Complex.I)) := fun r => by
      refine (H.shrunkChart_symm_apply half_mem.1.ne' _).trans (congrArg H.endChart.symm ?_)
      rw [← mul_assoc]
      congr 1
      push_cast
      ring
    filter_upwards [FloerTheory.BorderedMoves.endDisc_mem_nhds (H := H) half_mem] with a ha
    constructor
    · rintro ⟨r, hr, he⟩
      refine ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, T.map.injective ?_⟩
      exact (hray _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans ((hnew r).symm.trans he)
    · rintro ⟨r, hr, rfl⟩
      have hr2 : r < 1 / 2 := by
        obtain ⟨z, hz, he⟩ := ha
        have hn : ‖(r : ℂ) * Complex.exp (H.angle q * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
        have ht := H.endChart_spec.2.2.1
        have h := H.endChart.symm.injOn (ht.ge (ball_subset_ball (by norm_num) hz))
          (ht.ge (mem_ball_zero_iff.2 (hn.trans_lt hr.2))) he
        rw [← hn, ← h]
        exact mem_ball_zero_iff.1 hz
      refine ⟨2 * r, ⟨by linarith [hr.1], by linarith⟩, (hnew _).trans ?_⟩
      rw [mul_div_cancel_left₀ r two_ne_zero]
      exact (hray r ⟨hr.1.le, hr2.le⟩).symm
  alphaPerm := Equiv.refl _
  betaPerm := Equiv.refl _
  alpha_image i := T.image_of_disjoint (H.circle_spec.2.1 i).2
  beta_image j := T.image_of_disjoint (H.circle_spec.1 j).2
  arc_image _ := (range_comp _ _).symm

end EndTurn

end FurtherProofs.BorderedInvariance

end
