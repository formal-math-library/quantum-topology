/-
A capped piece is a split piece of the glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based

/-!
# Capped pieces are split pieces

On the core of the right piece the capped piece and the glued diagram have the same circles.  A
point outside the two cores and off the glued curves moves inside its sector of the neck to one of
the points there.  Outside the right core the left piece is connected off the glued lower circles,
so off the glued arc of the capped piece, and holds no upper circle of it: there is only the
region of the basepoint.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.mem_baseRegion_cappedBased`: outside the right core there is
  only the region of the basepoint.
* `FloerTheory.BorderedUniqueness.Cap.isSplitPiece_cappedBased`: capped pieces are split pieces.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- A point of the chart is in a closed disc exactly when its radius is at most that of the
disc. -/
theorem symm_mem_disc_iff {m : ℕ} {Z : PointedMatchedCircle m} (G : AnalyticBorderedDiagram Z)
    {z : ℂ} (hz : ‖z‖ < 1) {ρ : ℝ} (hρ : ρ < 1) :
    G.endChart.symm z ∈ G.endChart.symm '' closedBall 0 ρ ↔ ‖z‖ ≤ ρ :=
  ⟨fun ⟨_, hw, he⟩ => G.endChart.symm.injOn
      (mem_endChart_target G ((mem_closedBall_zero_iff.1 hw).trans_lt hρ))
      (mem_endChart_target G hz) he ▸ mem_closedBall_zero_iff.1 hw,
    fun h => ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩⟩

/-- A point outside a closed disc of radius `1/16` or more is in the left piece. -/
theorem mem_left_of_notMem {ρ : ℝ} (hρ : 1 / 16 ≤ ρ) {x : L.Surface}
    (hx : x ∉ L.endChart.symm '' closedBall 0 ρ) : x ∈ (left L H).source := by
  rw [left_source]
  exact fun h => hx (image_mono (closedBall_subset_closedBall hρ) h)

/-- A point outside a closed disc of radius `1/16` or more is in the right piece. -/
theorem mem_right_of_notMem {ρ : ℝ} (hρ : 1 / 16 ≤ ρ) {y : H.Surface}
    (hy : y ∉ H.endChart.symm '' closedBall 0 ρ) : y ∈ (right L H).source := by
  rw [right_source]
  exact fun h => hy (image_mono (closedBall_subset_closedBall hρ) h)

/-- A point outside an open disc of radius above `1/16` is outside a closed one of that radius. -/
theorem notMem_disc_of_ball {m : ℕ} {Z : PointedMatchedCircle m} {G : AnalyticBorderedDiagram Z}
    {ρ ρ' : ℝ} (h : ρ < ρ') {x : G.Surface} (hx : x ∉ G.endChart.symm '' ball 0 ρ') :
    x ∉ G.endChart.symm '' closedBall 0 ρ :=
  fun h' => hx (image_mono (closedBall_subset_ball h) h')

/-- The right piece outside the closed disc of radius `1/3` is in the interior of the core. -/
theorem right_mem_interior_rightCore {y : H.Surface}
    (hy : y ∉ H.endChart.symm '' closedBall 0 (1 / 3)) :
    right L H y ∈ interior (rightCore L H) := by
  refine interior_maximal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    ((right L H).isOpen_image_of_subset_source
      (isCompact_disc H (by norm_num)).isClosed.isOpen_compl
      fun x hx => mem_right_of_notMem L H (by norm_num) hx) ⟨y, hy, rfl⟩

/-- The left piece outside the closed disc of radius `1/3` is in the interior of its core. -/
theorem left_mem_interior_leftCore {x : L.Surface}
    (hx : x ∉ L.endChart.symm '' closedBall 0 (1 / 3)) :
    left L H x ∈ interior (leftCore L H) := by
  refine interior_maximal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    ((left L H).isOpen_image_of_subset_source (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
      fun y hy => mem_left_of_notMem L H (by norm_num) hy) ⟨x, hx, rfl⟩

/-- A point outside the interior of the right core is outside the disc of radius `1/2` of the
left piece, or in the neck at a radius of at least `3/16`. -/
theorem exists_of_notMem_rightCore {p : GluedSurface L H} (hp : p ∉ interior (rightCore L H)) :
    (∃ x ∉ L.endChart.symm '' ball 0 (1 / 2), left L H x = p) ∨
      ∃ r ∈ Ico (3 / 16 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt L H r θ = p := by
  rcases exists_outer_or_neck L H p with h | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
  · exact .inl h
  · exact absurd (right_mem_interior_rightCore L H (notMem_disc_of_ball (by norm_num) hy)) hp
  refine .inr ⟨r, ⟨not_lt.1 fun h => hp ?_, hr.2⟩, θ, hθ, rfl⟩
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  rw [neckAt, left_symm_eq_right L H (by rw [hn]; linarith [hr.1]) (by rw [hn]; linarith [hr.2])]
  refine right_mem_interior_rightCore L H fun h' => ?_
  have hn' : ‖1 / (16 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ = 1 / (16 * r) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
  have h1 : 1 / (16 * r) < 1 := by rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
  rw [symm_mem_disc_iff H (hn'.trans_lt h1) (by norm_num), hn',
    div_le_iff₀ (by linarith [hr.1])] at h'
  linarith

/-- In the neck there are no upper circles. -/
theorem neckAt_notMem_upper {r : ℝ} (hr : r ∈ Ioc (1 / 8 : ℝ) (1 / 2)) (θ : ℝ) :
    neckAt L H r θ ∉ circleSet (upperCircle L H) := by
  rw [neckAt, left_mem_upper_iff L H (neckAt_mem L H ⟨by linarith [hr.1], by linarith [hr.2]⟩)]
  intro h
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
  refine beta_notMem L j s (hs ▸ L.endChart.map_target (mem_endChart_target L ?_))
  rw [norm_neckAt (by linarith [hr.1])]
  linarith [hr.2]

/-- The complement of the circles of the glued diagram. -/
theorem offCurves_gluedBased :
    offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) =
      (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ := by
  rw [← circleSet_comp (lowerCircle L H) (lowerIndex L H),
    ← circleSet_comp (upperCircle L H) (upperIndex L H)]
  rfl

/-- At the radius `1/4` a point between the curves of the neck is joined to a mark off the lower
circles and off any set that misses that radius. -/
theorem exists_mark_of_angle {X : Set (GluedSurface L H)} (hX : ∀ s, neckAt L H (1 / 4) s ∉ X)
    {θ : ℝ} (hθ : θ ∈ Ioc (-(2 * π)) 0) (h : ∀ q, θ ≠ neckAngle L H q (1 / 4)) :
    ∃ z ∈ neckMarks L H, z ∈ connectedComponentIn
      (circleSet (lowerCircle L H) ∪ X)ᶜ (neckAt L H (1 / 4) θ) := by
  set a : Fin (4 * 1) → ℝ := fun q => neckAngle L H q (1 / 4) with ha
  have hanti : StrictAnti a := neckAngle_strictAnti L H (1 / 4)
  have hmem : ∀ q, a q ∈ Ioo (-(2 * π)) 0 := fun q => neckAngle_mem L H q _
  have hcont : ContinuousOn (fun s => neckAt L H (1 / 4) s) univ :=
    (left L H).continuousOn.comp (L.endChart.continuousOn_symm.comp (by fun_prop) fun s _ =>
      mem_endChart_target L ((norm_neckAt (by norm_num)).trans_lt (by norm_num)))
      fun s _ => neckAt_mem L H ⟨by norm_num, by norm_num⟩
  have hzero : (0 : ℝ) ∈ Ioc (-(2 * π)) 0 := ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
  have hseg : ∀ u : ℝ, neckAt L H (1 / 4) u ∈ neckMarks L H →
      (∀ s ∈ uIcc θ u, neckAt L H (1 / 4) s ∉ circleSet (lowerCircle L H)) →
      ∃ z ∈ neckMarks L H, z ∈ connectedComponentIn
        (circleSet (lowerCircle L H) ∪ X)ᶜ (neckAt L H (1 / 4) θ) :=
    fun u hu hs => ⟨_, hu, (isPreconnected_uIcc.image _
      (hcont.mono (subset_univ _))).subset_connectedComponentIn ⟨θ, left_mem_uIcc, rfl⟩
        (fun _ ⟨s, hsu, hse⟩ => hse ▸ fun h => h.elim (hs s hsu) (hX s))
        ⟨u, right_mem_uIcc, rfl⟩⟩
  have hoff : ∀ s ∈ Ioc (-(2 * π)) 0, (∀ q, s ≠ a q) →
      neckAt L H (1 / 4) s ∉ circleSet (lowerCircle L H) := fun s hs hq =>
    neckAt_notMem_lower L H ⟨by norm_num, by norm_num⟩ hs hq
  have hbase : gluedBasepoint L H ∈ neckMarks L H := mem_insert _ _
  by_cases htop : a 0 < θ
  · refine hseg 0 hbase fun s hs => ?_
    rw [uIcc_of_le hθ.2] at hs
    exact hoff s ⟨hθ.1.trans_le hs.1, hs.2⟩ fun q hq => by
      linarith [hanti.antitone (Fin.zero_le q), hs.1]
  by_cases hbot : θ < a (3 : Fin 4)
  · have he : neckAt L H (1 / 4) (-(2 * π)) = gluedBasepoint L H := by
      rw [gluedBasepoint, neckAt, neckAt]
      simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    refine hseg (-(2 * π)) (he ▸ hbase) fun s hs => ?_
    rw [uIcc_of_ge hθ.1.le] at hs
    rcases hs.1.eq_or_lt with rfl | hs1
    · rw [he]
      exact (isPreconnected_compl_lowerCircle L H).2
    · refine hoff s ⟨hs1, hs.2.trans hθ.2⟩ fun q hq => ?_
      have : a (3 : Fin 4) ≤ a q := hanti.antitone (show (q : ℕ) ≤ 3 by omega)
      linarith [hs.2]
  obtain ⟨q, hq⟩ : ∃ q : Fin 3, θ ∈ Ioo (a q.succ) (a q.castSucc) := by
    have h0 : θ < a 0 := lt_of_le_of_ne (not_lt.1 htop) (h _)
    have h3 : a (3 : Fin 4) < θ := lt_of_le_of_ne (not_lt.1 hbot) fun e => h _ e.symm
    rcases (h (1 : Fin 4)).lt_or_gt with h1 | h1
    · rcases (h (2 : Fin 4)).lt_or_gt with h2 | h2
      · exact ⟨2, h3, h2⟩
      · exact ⟨1, h2, h1⟩
    · exact ⟨0, h1, h0⟩
  refine hseg _ (mem_insert_of_mem _ ⟨q, rfl⟩) fun s hs => ?_
  have hI : s ∈ Ioo (a q.succ) (a q.castSucc) := ordConnected_Ioo.uIcc_subset hq
    ⟨by linarith [hanti q.castSucc_lt_succ], by linarith [hanti q.castSucc_lt_succ]⟩ hs
  refine hoff s ⟨(hmem _).1.trans hI.1, (hI.2.trans (hmem _).2).le⟩ fun q' hq' => ?_
  rcases le_or_gt (q' : ℕ) q with hle | hlt
  · linarith [hanti.antitone (show q' ≤ q.castSucc from hle), hI.2]
  · linarith [hanti.antitone (show q.succ ≤ q' from hlt), hI.1]

/-- Off the glued curves and outside the two cores there are only the regions of the marks. -/
theorem mem_markedRegions_neckMarks {p : GluedSurface L H}
    (hp : p ∈ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper))
    (hK : p ∉ interior (rightCore L H)) (hC : p ∉ interior (leftCore L H)) :
    p ∈ markedRegions (gluedBased L H) (neckMarks L H) := by
  refine mem_iUnion₂.2 ?_
  rw [offCurves_gluedBased] at hp ⊢
  rcases exists_of_notMem_rightCore L H hK with ⟨x, hx, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
  · exact absurd (left_mem_interior_leftCore L H (notMem_disc_of_ball (by norm_num) hx)) hC
  have hr3 : r ≤ 1 / 3 := by
    refine not_lt.1 fun h => hC (left_mem_interior_leftCore L H fun h' => ?_)
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h'
    linarith
  have hr8 : (1 / 8 : ℝ) < r := by linarith [hr.1]
  obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
    (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q hq => hp (.inl (mem_iUnion.2
      ⟨.inr (W.reverse.matching q), (range_gluedArcCircle L H _).symm ▸
        (mem_gluedArc_iff L H _ _).2 (.inr (.inr ⟨q, rfl, r, ⟨hr8, hr.2⟩, hq ▸ rfl⟩))⟩))
  have hI : uIcc r (1 / 4) ⊆ Ioc (1 / 8 : ℝ) (1 / 2) := ordConnected_Ioc.uIcc_subset
    ⟨hr8, hr.2.le⟩ ⟨by norm_num, by norm_num⟩
  have hmem : neckAt L H (1 / 4) (f (1 / 4)) ∈ connectedComponentIn
      (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ (neckAt L H r θ) :=
    (isPreconnected_uIcc.image (fun s => neckAt L H s (f s)) ((continuousOn_neckAt L H hf).mono
      fun s hs => ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩)).subset_connectedComponentIn
      ⟨r, left_mem_uIcc, by simp only [hfr]⟩
      (fun _ ⟨s, hs, hse⟩ => hse ▸ fun h => h.elim
        (neckAt_notMem_lower L H (hI hs) (hfs s).1 (hfs s).2) (neckAt_notMem_upper L H (hI hs) _))
      ⟨1 / 4, right_mem_uIcc, rfl⟩
  obtain ⟨z, hz, hzc⟩ := exists_mark_of_angle L H
    (fun s => neckAt_notMem_upper L H ⟨by norm_num, by norm_num⟩ s) (hfs (1 / 4)).1 (hfs (1 / 4)).2
  rw [← connectedComponentIn_eq hmem] at hzc
  exact ⟨z, hz, connectedComponentIn_eq hzc ▸ mem_connectedComponentIn hp⟩

/-- Outside a disc of radius between `1/8` and `1/4` of the left piece and off sets that miss this
part, the points off the lower circles of a capped piece are joined to the basepoint. -/
theorem basepoint_mem_connectedComponentIn {ρ : ℝ} (hρ : ρ ∈ Ico (1 / 8 : ℝ) (1 / 4))
    {X : Set (GluedSurface L H)}
    (hX : Disjoint X (left L H '' (L.endChart.symm '' closedBall 0 ρ)ᶜ)) {p : GluedSurface L H}
    (hpO : p ∈ left L H '' (L.endChart.symm '' closedBall 0 ρ)ᶜ)
    (hp : p ∈ (circleSet (cappedBased L H i).lower ∪ X)ᶜ) :
    gluedBasepoint L H ∈ connectedComponentIn (circleSet (cappedBased L H i).lower ∪ X)ᶜ p := by
  set O : Set (GluedSurface L H) := left L H '' (L.endChart.symm '' closedBall 0 ρ)ᶜ
  have hρ16 : (1 / 16 : ℝ) ≤ ρ := by linarith [hρ.1]
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by linarith [hρ.2])).isClosed.isOpen_compl
    fun x hx => mem_left_of_notMem L H hρ16 hx
  have hneckO : ∀ r ∈ Ioc ρ (1 / 2), ∀ θ : ℝ, neckAt L H r θ ∈ O := fun r hr θ => by
    have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1, hρ.1])
    refine ⟨_, fun h => ?_, rfl⟩
    rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by linarith [hρ.2]), hn] at h
    linarith [hr.1]
  -- the part off the glued lower circles is connected
  set U := O \ circleSet (lowerCircle L H) with hU
  set P := left L H '' ((L.endChart.symm '' ball 0 (1 / 2))ᶜ \ L.alphaSet)
  have hP : IsPreconnected P := by
    refine (isPreconnected_outside L (alphaSet_radial L) ?_).image _
      ((left L H).continuousOn.mono fun x hx => mem_piece L H hx.1)
    rw [union_eq_right.2 (singleton_subset_iff.2 (.inl (.inl rfl)))]
    exact L.connected.1.isPreconnected
  have hPU : P ⊆ U := fun _ ⟨x, hx, he⟩ => he ▸
    ⟨⟨x, notMem_disc_of_ball (by linarith [hρ.2]) hx.1, rfl⟩,
      fun h => hx.2 ((left_mem_lower_iff L H hx.1).1 h)⟩
  have hjoin : ∀ q ∈ U, ∃ T ⊆ U, IsPreconnected T ∧ q ∈ T ∧ P ⊆ T := by
    rintro _ ⟨⟨x, hx, rfl⟩, hq⟩
    by_cases hd : x ∈ L.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hd
      rw [mem_ball_zero_iff] at hz
      have hz5 : ρ < ‖z‖ :=
        not_le.1 fun h => hx ((symm_mem_disc_iff L (by linarith) (by linarith [hρ.2])).2 h)
      obtain ⟨θ, hθ, he⟩ := exists_neck_angle L H ‖z‖ (Complex.arg z)
      have he' : neckAt L H ‖z‖ θ = left L H (L.endChart.symm z) := by
        rw [he, neckAt, Complex.norm_mul_exp_arg_mul_I]
      rw [← he'] at hq ⊢
      obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
        (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q' hq' => hq (mem_iUnion.2
          ⟨.inr (W.reverse.matching q'), (range_gluedArcCircle L H _).symm ▸
            (mem_gluedArc_iff L H _ _).2
              (.inr (.inr ⟨q', rfl, ‖z‖, ⟨by linarith [hρ.1], hz⟩, hq' ▸ rfl⟩))⟩)
      set Q := (fun s => neckAt L H s (f s)) '' Icc ‖z‖ (1 / 2)
      have hQ : Q ⊆ U := fun _ ⟨s, hs, hse⟩ => hse ▸
        ⟨hneckO s ⟨hz5.trans_le hs.1, hs.2⟩ _, neckAt_notMem_lower L H
          ⟨by linarith [hs.1, hρ.1], hs.2⟩ (hfs s).1 (hfs s).2⟩
      have hend : neckAt L H (1 / 2) (f (1 / 2)) ∈ P := ⟨_, ⟨halfPoint_notMem L _, fun h =>
        neckAt_notMem_lower L H ⟨by norm_num, le_rfl⟩ (hfs _).1 (hfs _).2
          ((left_mem_lower_iff L H (halfPoint_notMem L _)).2 h)⟩, rfl⟩
      exact ⟨Q ∪ P, union_subset hQ hPU, IsPreconnected.union _
        ⟨1 / 2, right_mem_Icc.2 hz.le, rfl⟩ hend
        (isPreconnected_Icc.image _ ((continuousOn_neckAt L H hf).mono fun s hs =>
          ⟨by linarith [hs.1, hρ.1], by linarith [hs.2]⟩)) hP,
        .inl ⟨‖z‖, left_mem_Icc.2 hz.le, by simp only [hfr]⟩, subset_union_right⟩
    · exact ⟨P, hPU, hP, ⟨x, ⟨hd, fun h => hq ((left_mem_lower_iff L H hd).2 h)⟩, rfl⟩,
        subset_rfl⟩
  have hzero : (0 : ℝ) ∈ Ioc (-(2 * π)) 0 := ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
  have hhalf : neckAt L H (1 / 2) 0 ∈ P := ⟨_, ⟨halfPoint_notMem L 0, fun h =>
    neckAt_notMem_lower L H ⟨by norm_num, le_rfl⟩ hzero (fun q => (neckAngle_mem L H q _).2.ne')
      ((left_mem_lower_iff L H (halfPoint_notMem L 0)).2 h)⟩, rfl⟩
  have hUc : IsPreconnected U := isPreconnected_of_forall (neckAt L H (1 / 2) 0) fun q hq => by
    obtain ⟨T, hT, hTc, hqT, hPT⟩ := hjoin q hq
    exact ⟨T, hT, hPT hhalf, hqT, hTc⟩
  -- it is dense in the part off the circles of the capped piece
  set S := O ∩ (circleSet (cappedBased L H i).lower ∪ X)ᶜ
  have hUS : U ⊆ S := fun q hq => ⟨hq.1, fun h => h.elim
    (fun h => hq.2
      ((iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _) h))
    fun h => disjoint_left.1 hX h hq.1⟩
  have hS : IsPreconnected S := hUc.subset_closure hUS
    fun q hq => (dense_compl_lower L H).open_subset_closure_inter hO hq.1
  have hw : gluedBasepoint L H ∈ S := hUS ⟨hneckO _ ⟨hρ.2, by norm_num⟩ 0,
    (isPreconnected_compl_lowerCircle L H).2⟩
  exact hS.subset_connectedComponentIn ⟨hpO, hp⟩ inter_subset_right hw

/-- **Outside the right core there is only the region of the basepoint of a capped piece.** -/
theorem mem_baseRegion_cappedBased {p : GluedSurface L H}
    (hp : p ∈ offCurves (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper))
    (hK : p ∉ interior (rightCore L H)) : p ∈ (cappedBased L H i).baseRegion := by
  have hpO : p ∈ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ := by
    rcases exists_of_notMem_rightCore L H hK with ⟨x, hx, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · exact ⟨x, notMem_disc_of_ball (by norm_num) hx, rfl⟩
    · have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
      refine ⟨_, fun h => ?_, rfl⟩
      rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h
      linarith [hr.1]
  have hX : Disjoint (circleSet (cappedBased L H i).upper)
      (left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ) := by
    refine disjoint_left.2 ?_
    rintro q hq ⟨x, hx, rfl⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hq
    exact right_ne_left L H (beta_notMem H j s) (mem_left_of_notMem L H (by norm_num) hx) hs.symm
  have h := basepoint_mem_connectedComponentIn L H i ⟨by norm_num, by norm_num⟩ hX hpO hp
  exact mem_iUnion.2 ⟨0, connectedComponentIn_eq h ▸ mem_connectedComponentIn hp⟩

/-- A neck mark is a point at the radius `1/4` off the glued curves. -/
theorem exists_of_mem_neckMarks {z : GluedSurface L H} (hz : z ∈ neckMarks L H) :
    ∃ θ, neckAt L H (1 / 4) θ = z ∧
      z ∈ (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ := by
  have hoff : ∀ θ ∈ Ioc (-(2 * π)) 0, (∀ q, θ ≠ neckAngle L H q (1 / 4)) →
      neckAt L H (1 / 4) θ ∈ (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ :=
    fun θ hθ hq h => h.elim (neckAt_notMem_lower L H ⟨by norm_num, by norm_num⟩ hθ hq)
      (neckAt_notMem_upper L H ⟨by norm_num, by norm_num⟩ θ)
  rcases hz with rfl | ⟨q, rfl⟩
  · exact ⟨0, rfl, hoff 0 ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
      fun q => (neckAngle_mem L H q _).2.ne'⟩
  have hanti := neckAngle_strictAnti L H (1 / 4)
  have hlt := hanti q.castSucc_lt_succ
  simp only at hlt
  have h1 := neckAngle_mem L H q.succ (1 / 4)
  have h2 := neckAngle_mem L H q.castSucc (1 / 4)
  refine ⟨_, rfl, hoff _ ⟨by linarith [h1.1], by linarith [h2.2]⟩ fun q' hq' => ?_⟩
  rcases le_or_gt (q' : ℕ) q with hle | hgt
  · linarith [hanti.antitone (show q' ≤ q.castSucc from hle)]
  · linarith [hanti.antitone (show q.succ ≤ q' from hgt)]

/-- **A capped piece is a split piece of the glued diagram.** -/
theorem isSplitPiece_cappedBased :
    IsSplitPiece (cappedBased L H i) (gluedBased L H) (inclusion L H) (rightCore L H)
      (leftCore L H) (neckMarks L H) (pieceLower L H i) (pieceUpper L H) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  isCompact := ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((right L H).continuousOn.mono fun y hy =>
      mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))
  subset_source := image_mono fun y hy => notMem_disc_of_ball (by norm_num) hy
  isCompact_left := ((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((left L H).continuousOn.mono fun x hx =>
      mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
  disjoint := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, he⟩
    obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
      (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
      (mem_right_of_notMem L H (by norm_num) hy)).1 he
    have h3 : 1 / 3 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith
  lower_core k := (image_id _).trans
    (congrArg₂ (· ∩ ·) (congrArg range (lower_pieceLower L H i k).symm) (image_id _).symm)
  upper_subset k := by
    rintro _ ⟨s, rfl⟩
    exact right_mem_interior_rightCore L H (notMem_disc H (beta_notMem H k s)
      (closedBall_subset_ball (by norm_num)))
  upper_eq k := (image_id _).trans (congrArg range (upper_pieceUpper L H (.inr k)).symm)
  upper_left k := by
    refine (congrArg range (upper_pieceUpper L H (.inl k))).trans_subset ?_
    rintro _ ⟨s, rfl⟩
    exact left_mem_interior_leftCore L H (notMem_disc L (beta_notMem L k s)
      (closedBall_subset_ball (by norm_num)))
  neck_subset z hz := by
    obtain ⟨-, -, h⟩ := exists_of_mem_neckMarks L H hz
    rw [offCurves_gluedBased]
    exact h
  neck_disjoint := by
    refine disjoint_left.2 fun z hz h => ?_
    obtain ⟨θ, rfl, -⟩ := exists_of_mem_neckMarks L H hz
    have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have hmem := neckAt_mem L H (r := 1 / 4) (θ := θ) ⟨by norm_num, by norm_num⟩
    rcases h with h | h
    · obtain ⟨-, hb, rfl⟩ := h
      obtain ⟨y, hy, he⟩ := interior_subset hb
      obtain ⟨w, -, hw, hzw, rfl⟩ := (left_eq_right_iff L H hmem
        (mem_right_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hy))).1 he.symm
      rw [← L.endChart.symm.injOn (mem_endChart_target L (hn.trans_lt (by norm_num)))
        (mem_endChart_target L hw) hzw] at hy
      refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
      norm_num
    · obtain ⟨x, hx, he⟩ := interior_subset h
      have := (left L H).injOn
        (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx)) hmem he
      exact hx ⟨_, mem_ball_zero_iff.2 (hn.trans_lt (by norm_num)), this.symm⟩
  neck_of_notMem p hp h := mem_markedRegions_neckMarks L H hp
    (fun hK => h (.inl ⟨p, hK, rfl⟩)) fun hC => h (.inr hC)
  base_of_notMem _ hp hK := mem_baseRegion_cappedBased L H i hp hK

end FloerTheory.BorderedUniqueness.Cap

end
