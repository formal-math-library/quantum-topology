/-
The regions beside the circle in the middle of the neck.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckCircles

/-!
# Regions outside the cores

Between the two cores there is only the annulus of radii between `3/16` and `1/3` of the left
chart.  So a point outside both cores and off the lower circles is joined to a neck mark off the
lower circles and off every set inside the cores; on a capped piece a point outside the right core
is joined to the basepoint off its lower circles and off every set inside this core.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_mark_of_notMem_cores`: the neck marks.
* `FloerTheory.BorderedUniqueness.Cap.basepoint_mem_of_notMem_rightCore`: the basepoint.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The left core lies on the left side and the right core in the right part. -/
theorem cores_subset_parts : leftCore L H ⊆ leftPart L H ∧ rightCore L H ⊆ rightPart L H :=
  ⟨image_mono fun _ hy => notMem_disc_of_ball (by norm_num) hy,
    image_mono fun _ hy => notMem_disc_of_ball (by norm_num) hy⟩

/-- The cores are compact. -/
theorem isCompact_cores : IsCompact (leftCore L H) ∧ IsCompact (rightCore L H) :=
  ⟨(isSplitPiece_cappedBased L H 0).isCompact_left, (isSplitPiece_cappedBased L H 0).isCompact⟩

/-- The left side outside the disc of radius `3/16` misses the right core. -/
theorem disjoint_rightCore :
    Disjoint (rightCore L H) (left L H '' (L.endChart.symm '' closedBall 0 (3 / 16))ᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, he⟩
  obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
    (mem_left_of_notMem L H (by norm_num) hx)
    (mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))).1 he
  have h3 : 3 / 16 < ‖z‖ :=
    not_le.1 fun h => hx ((symm_mem_disc_iff L hz1 (by norm_num)).2 h)
  refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
  linarith

/-- A point of the neck of radius strictly between `3/16` and `1/3` is in neither core. -/
theorem neckAt_notMem_cores {r : ℝ} (hr : r ∈ Ioo (3 / 16 : ℝ) (1 / 3)) (θ : ℝ) :
    neckAt L H r θ ∉ leftCore L H ∧ neckAt L H r θ ∉ rightCore L H := by
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  refine ⟨?_, fun h => disjoint_left.1 (disjoint_rightCore L H) h ⟨_, fun h' => ?_, rfl⟩⟩
  · rintro ⟨x, hx, he⟩
    have := (left L H).injOn
      (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
      (neckAt_mem L H (r := r) (θ := θ) ⟨by linarith [hr.1], by linarith [hr.2]⟩) he
    exact hx ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2), this.symm⟩
  · rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h'
    linarith [hr.1]

/-- A point outside both cores is in the annulus between them. -/
theorem exists_neckAt_of_notMem_cores {p : GluedSurface L H} (hC : p ∉ leftCore L H)
    (hK : p ∉ rightCore L H) :
    ∃ r ∈ Ioo (3 / 16 : ℝ) (1 / 3), ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt L H r θ = p := by
  rcases exists_of_notMem_rightCore L H (fun h => hK (interior_subset h)) with
    ⟨x, hx, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
  · exact absurd ⟨x, fun h => hx (image_mono (ball_subset_ball (by norm_num)) h), rfl⟩ hC
  refine ⟨r, ⟨hr.1.lt_of_ne ?_, not_le.1 fun h => hC ⟨_, ?_, rfl⟩⟩, θ, hθ, rfl⟩
  · rintro rfl
    refine hK ?_
    have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ 3 / 16 by norm_num)
    rw [neckAt, left_symm_eq_right L H (by rw [hn]; norm_num) (by rw [hn]; norm_num)]
    refine ⟨_, ?_, rfl⟩
    rintro ⟨z, hz, he⟩
    have hn' : ‖1 / (16 * (((3 / 16 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ = 1 / 3 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
      norm_num
    rw [H.endChart.symm.injOn (mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
      (mem_endChart_target H (hn'.trans_lt (by norm_num))) he, mem_ball_zero_iff, hn'] at hz
    exact lt_irrefl _ hz
  · rintro ⟨z, hz, he⟩
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    rw [L.endChart.symm.injOn (mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
      (mem_endChart_target L (hn.trans_lt (by linarith [hr.2]))) he, mem_ball_zero_iff, hn] at hz
    linarith

/-- **Between the cores** a point off the lower circles is joined to a neck mark off them and off
any set inside the cores. -/
theorem exists_mark_of_notMem_cores {X : Set (GluedSurface L H)}
    (hX : X ⊆ leftCore L H ∪ rightCore L H) {p : GluedSurface L H} (hC : p ∉ leftCore L H)
    (hK : p ∉ rightCore L H) (hp : p ∉ circleSet (lowerCircle L H)) :
    ∃ z ∈ neckMarks L H, z ∈ connectedComponentIn (circleSet (lowerCircle L H) ∪ X)ᶜ p := by
  obtain ⟨r, hr, θ, hθ, rfl⟩ := exists_neckAt_of_notMem_cores L H hC hK
  have hXr : ∀ s ∈ Ioo (3 / 16 : ℝ) (1 / 3), ∀ φ, neckAt L H s φ ∉ X := fun s hs φ h =>
    (hX h).elim (neckAt_notMem_cores L H hs φ).1 (neckAt_notMem_cores L H hs φ).2
  obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
    (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q hq => hp (mem_iUnion.2
      ⟨.inr (W.reverse.matching q), (range_gluedArcCircle L H _).symm ▸
        (mem_gluedArc_iff L H _ _).2 (.inr (.inr ⟨q, rfl, r,
          ⟨by linarith [hr.1], by linarith [hr.2]⟩, hq ▸ rfl⟩))⟩)
  have hI : uIcc r (1 / 4) ⊆ Ioo (3 / 16 : ℝ) (1 / 3) :=
    ordConnected_Ioo.uIcc_subset hr ⟨by norm_num, by norm_num⟩
  have hmem : neckAt L H (1 / 4) (f (1 / 4)) ∈
      connectedComponentIn (circleSet (lowerCircle L H) ∪ X)ᶜ (neckAt L H r θ) :=
    (isPreconnected_uIcc.image (fun s => neckAt L H s (f s)) ((continuousOn_neckAt L H hf).mono
      fun s hs => ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩)).subset_connectedComponentIn
      ⟨r, left_mem_uIcc, by simp only [hfr]⟩
      (fun _ ⟨s, hs, hse⟩ => hse ▸ fun h => h.elim
        (neckAt_notMem_lower L H ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩ (hfs s).1
          (hfs s).2) (hXr s (hI hs) _))
      ⟨1 / 4, right_mem_uIcc, rfl⟩
  obtain ⟨z, hz, hzc⟩ := exists_mark_of_angle L H (fun s => hXr _ ⟨by norm_num, by norm_num⟩ s)
    (hfs (1 / 4)).1 (hfs (1 / 4)).2
  rw [← connectedComponentIn_eq hmem] at hzc
  exact ⟨z, hz, hzc⟩

/-- **Outside the right core** a point off the lower circles of a capped piece is joined to the
basepoint off them and off any set inside the core. -/
theorem basepoint_mem_of_notMem_rightCore (i : Fin 2) {X : Set (GluedSurface L H)}
    (hX : X ⊆ rightCore L H) {p : GluedSurface L H} (hK : p ∉ rightCore L H)
    (hp : p ∈ (circleSet (cappedBased L H i).lower ∪ X)ᶜ) :
    gluedBasepoint L H ∈ connectedComponentIn (circleSet (cappedBased L H i).lower ∪ X)ᶜ p := by
  refine basepoint_mem_connectedComponentIn L H i (ρ := 3 / 16) ⟨by norm_num, by norm_num⟩
    ((disjoint_rightCore L H).mono_left hX) ?_ hp
  by_cases hC : p ∈ leftCore L H
  · obtain ⟨x, hx, rfl⟩ := hC
    exact ⟨x, notMem_disc_of_ball (by norm_num) hx, rfl⟩
  · obtain ⟨r, hr, θ, -, rfl⟩ := exists_neckAt_of_notMem_cores L H hC hK
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    refine ⟨_, fun h => ?_, rfl⟩
    rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h
    linarith [hr.1]

end FloerTheory.BorderedUniqueness.Cap

end
