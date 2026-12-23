/-
Stages with base points: a segment from the collar on the side of the diagram.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Crossing

/-!
# Based stages and their regions

On the side of the diagram the direction of the basepoint leaves the collar along a segment,
which the lower circles miss and, when it is short, the free circles too.  Its end and the base
point of the cap are the base points.  A region without either is on the side of the diagram off
the segment, so fingers between two faces of such regions keep all this, and at the end these
regions are discs.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.IsBased`: the based stages.
* `FloerTheory.BorderedUniqueness.Nice.IsPolygonal`: regions without base points are discs.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.exists_isBased`: such a stage exists.
* `FloerTheory.BorderedUniqueness.Nice.IsBased.exists_isPolygonal`: fingers make discs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The point at the radius `t` in the direction of the basepoint. -/
def segPoint (t : ℝ) : Capped H := right cap H (H.endChart.symm (t : ℂ))

/-- The segment from the collar to the radius `ρ`, without its end on the collar. -/
def baseSegment (ρ : ℝ) : Set (Capped H) := segPoint H '' Ioc (1 / 2) ρ

/-- Where the algorithm works: the side of the diagram off the segment. -/
def workSet (ρ : ℝ) : Set (Capped H) := outer H \ baseSegment H ρ

/-- The base points of a based stage. -/
def stageBase (ρ : ℝ) : Fin 2 → Capped H := ![segPoint H ρ, gluedBasepoint cap H]

/-- A real point beyond the radius `1/2` is outside the closed disc. -/
theorem symm_real_notMem {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    H.endChart.symm (t : ℂ) ∈ (H.endChart.symm '' Metric.closedBall 0 (1 / 2))ᶜ := by
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have hts := mem_endChart_target H (z := (t : ℂ)) (hn.trans_lt ht.2)
  rw [mem_compl_iff, mem_disc_iff H (H.endChart.map_target hts) (by norm_num),
    H.endChart.right_inv hts, hn]
  exact not_le.2 ht.1

/-- In the direction of the basepoint no point from the radius `1/2` on is on a lower circle. -/
theorem segPoint_notMem_lower {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    segPoint H t ∉ circleSet (lowerCircle cap H) := by
  intro h
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have hb : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hn.trans_lt ht.2)
  have hA := (right_mem_lower_iff cap H fun ⟨w, hw, he⟩ => by
    rw [mem_ball_zero_iff] at hw
    rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num)))
      (mem_endChart_target H (hn.trans_lt ht.2)) he, hn] at hw
    exact (not_lt.2 ht.1) hw).1 h
  obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H hb
    (Complex.ofReal_ne_zero.2 (by linarith [ht.1]))).1 (.inl hA)
  rw [hn] at hq
  refine (H.angle_spec.2 q).2.ne (eq_of_exp_eq' (Ioo_subset_Ioc_self (H.angle_spec.2 q))
    ⟨neg_lt_zero.2 Real.two_pi_pos, le_rfl⟩ ?_)
  have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [ht.1] : t ≠ 0))
    ((mul_one _).trans hq).symm
  simpa using this

/-- The segment is on the side of the diagram, off the lower circles. -/
theorem segPoint_mem {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    segPoint H t ∈ outer H \ circleSet (lowerCircle cap H) :=
  ⟨⟨_, symm_real_notMem H ht, rfl⟩, segPoint_notMem_lower H ⟨ht.1.le, ht.2⟩⟩

/-- The segment is on the side of the diagram. -/
theorem baseSegment_subset {ρ : ℝ} (hρ : ρ < 1) : baseSegment H ρ ⊆ outer H :=
  image_subset_iff.2 fun _ ht => (segPoint_mem H ⟨ht.1, ht.2.trans_lt hρ⟩).1

/-- The segment with its ends is continuous. -/
theorem continuousOn_segPoint {ρ : ℝ} (hρ : ρ < 1) :
    ContinuousOn (segPoint H) (Icc (1 / 2) ρ) := by
  have hn : ∀ t ∈ Icc (1 / 2) ρ, ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  refine (right cap H).continuousOn.comp (H.endChart.continuousOn_symm.comp
    (Continuous.continuousOn (by fun_prop)) fun t ht => ?_) fun t ht => ?_
  · exact mem_endChart_target H ((hn t ht).trans_lt (ht.2.trans_lt hρ))
  · rw [right_source, symm_notMem_disc_iff H
      (mem_ball_zero_iff.2 ((hn t ht).trans_lt (ht.2.trans_lt hρ))), hn t ht]
    linarith [ht.1]

/-- The working set is open. -/
theorem isOpen_workSet {ρ : ℝ} (hρ : ρ < 1) : IsOpen (workSet H ρ) := by
  have h : workSet H ρ = outer H \ segPoint H '' Icc (1 / 2) ρ := by
    ext z
    refine ⟨fun hz => ⟨hz.1, ?_⟩, 
      fun hz => ⟨hz.1, fun h => hz.2 (image_mono Ioc_subset_Icc_self h)⟩⟩
    rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h'
    · refine collar_notMem_outer H 1 ?_
      simpa [collar, halfCircle, segPoint] using hz.1
    · exact hz.2 ⟨t, ⟨h', ht.2⟩, rfl⟩
  rw [h]
  exact (isOpen_outer H).sdiff (isCompact_Icc.image_of_continuousOn
    (continuousOn_segPoint H hρ)).isClosed

/-- Off the working set the side of the diagram is the segment. -/
theorem outer_diff_workSet {ρ : ℝ} (hρ : ρ < 1) : outer H \ workSet H ρ = baseSegment H ρ :=
  sdiff_sdiff_cancel_left (baseSegment_subset H hρ)

/-- The closed capped surface is of type `(m, 0)`, `m` the number of curves of a family. -/
theorem isSurfaceOfType_capped : Canon.IsSurfaceOfType (curveCount H) 0 (Capped H) :=
  Surface.IsOfType.isSurfaceOfType_other
    (T := { carrier := (cappedFrame H).Closed, orientation := (cappedFrame H).orientation })
    (isOfType_gluedSurface cap H)

variable {H} {T : Type*} [TopologicalSpace T]

/-- A based stage: free circles with all crossings, off a segment from the collar. -/
structure IsBased (b : Fin H.genus → Circle → Capped H) (Θ : C(outer H, T)) (ρ : ℝ) : Prop where
  /-- The free circles make a stage. -/
  isFreeSystem : IsFreeSystem b Θ
  /-- All curves have crossings. -/
  isCrossed : IsCrossed b
  /-- The radius of the end of the segment. -/
  radius_mem : ρ ∈ Ioo (1 / 2 : ℝ) 1
  /-- The free circles miss the segment. -/
  disjoint_segment : ∀ j, Disjoint (baseSegment H ρ) (range (b j))

/-- The regions without base points are discs. -/
def IsPolygonal (b : Fin H.genus → Circle → Capped H) (ρ : ℝ) : Prop :=
  ∀ R : (stageSystem b (stageBase H ρ)).Region,
    (∀ l, stageBase H ρ l ∉ (stageSystem b (stageBase H ρ)).regionSet R) →
      Nonempty ((stageSystem b (stageBase H ρ)).regionSet R ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)

variable {b : Fin H.genus → Circle → Capped H} {Θ : C(outer H, T)} {ρ : ℝ}

/-- A short segment misses the free circles of a stage with all crossings. -/
theorem IsFreeSystem.exists_isBased (hb : IsFreeSystem b Θ) (hc : IsCrossed b) :
    ∃ ρ, IsBased b Θ ρ := by
  have hK : IsCompact (⋃ j, range (b j)) :=
    isCompact_iUnion fun j => isCompact_range (hb.isSmoothEmbedding j).isEmbedding.continuous
  have hhalf : segPoint H (1 / 2) ∉ ⋃ j, range (b j) := by
    rintro hm
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hm
    refine collar_notMem_outer H 1 ?_
    have h := ht ▸ hb.mem_outer j t
    simpa [collar, halfCircle, segPoint] using h
  have hcont := continuousOn_segPoint H (ρ := 3 / 4) (by norm_num)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont _ ⟨le_rfl, by norm_num⟩).preimage_mem_nhdsWithin
      (hK.isClosed.isOpen_compl.mem_nhds hhalf))
  refine ⟨min (3 / 4) (1 / 2 + ε / 2), hb, hc, ⟨lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun j => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hj
  refine hεs ⟨?_, ht.1.le, ht.2.trans (min_le_left _ _)⟩ (mem_iUnion.2 ⟨j, hj⟩)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2.trans (min_le_right _ _)]

namespace IsBased

variable (h : IsBased b Θ ρ)
include h

/-- The segment is off the curves. -/
theorem segment_subset_complement {k : ℕ} (w : Fin k → Capped H) :
    baseSegment H ρ ⊆ (stageSystem b w).complement := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := id hz
  rintro (ha | hb')
  · rw [alphaUnion_stageSystem] at ha
    exact (segPoint_mem H ⟨ht.1, ht.2.trans_lt h.radius_mem.2⟩).2 ha
  · rw [betaUnion_stageSystem] at hb'
    rcases hb' with ⟨u, hu⟩ | hb'
    · exact collar_notMem_outer H u (hu ▸ baseSegment_subset H h.radius_mem.2 hz)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hb'
      exact Set.disjoint_left.1 (h.disjoint_segment j) hz hj

/-- The curves on the side of the diagram are in the working set. -/
theorem diff_subset_complement {k : ℕ} (w : Fin k → Capped H) :
    outer H \ workSet H ρ ⊆ (stageSystem b w).complement :=
  (outer_diff_workSet H h.radius_mem.2).subset.trans (h.segment_subset_complement w)

/-- The base points are off the curves. -/
theorem stageBase_mem (l : Fin 2) :
    stageBase H ρ l ∈ (stageSystem b (stageBase H ρ)).complement := by
  fin_cases l
  · exact h.segment_subset_complement _ ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩
  · exact h.isFreeSystem.gluedBasepoint_mem_complement _

/-- A region without base points is in the working set. -/
theorem regionSet_subset_workSet {R : (stageSystem b (stageBase H ρ)).Region}
    (hR : ∀ l, stageBase H ρ l ∉ (stageSystem b (stageBase H ρ)).regionSet R) :
    (stageSystem b (stageBase H ρ)).regionSet R ⊆ workSet H ρ := by
  obtain ⟨⟨z, hz⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have hmem : z ∈ (stageSystem b (stageBase H ρ)).regionSet R := mem_regionSet.2 ⟨hz, hzR⟩
  have ho : z ∈ outer H := by
    by_contra hno
    have hcap : z ∈ capSide H := fun hzc => hzc.elim hno fun ⟨u, hu⟩ =>
      ((mem_complement_iff false).1 hz).1 (by
        show z ∈ (stageSystem b (stageBase H ρ)).betaUnion
        rw [betaUnion_stageSystem]
        exact .inl ⟨u, hu⟩)
    refine hR 1 (subset_regionSet_of_isPreconnected (isPreconnected_capSide_diff H) ?_ ?_ hmem
      (gluedBasepoint_mem H))
    · exact (h.isFreeSystem.capSide_inter_complement _).symm.subset.trans inter_subset_right
    · exact (h.isFreeSystem.capSide_inter_complement _).subset ⟨hcap, hz⟩
  refine fun y hy => ⟨regionSet_subset_outer hmem ho hy, fun hys => hR 0 ?_⟩
  exact subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
      ((continuousOn_segPoint H h.radius_mem.2).mono Ioc_subset_Icc_self))
    (h.segment_subset_complement _) hys hy ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩

/-- Every curve of a based stage has a crossing. -/
theorem times_nonempty {k : ℕ} {w : Fin k → Capped H}
    (G : (stageSystem b w).CurveFrame (cappedFrame H).orientation) (a : Bool)
    (i : Fin (curveCount H)) : (G.times a i).Nonempty := by
  suffices hp : ∃ p ∈ (stageSystem b w).circle a i, p ∈ (stageSystem b w).crossings by
    obtain ⟨p, hp, hpc⟩ := hp
    rw [← G.range_core a i] at hp
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t, hpc⟩
  cases a
  · show ∃ p ∈ range (upperFamily b i), p ∈ (stageSystem b w).crossings
    obtain ⟨x, hx⟩ : ∃ x, upperIndex cap H i = x := ⟨_, rfl⟩
    simp only [upperFamily, hx]
    have hcross : ∀ p, p ∈ circleSet (lowerCircle cap H) →
        p ∈ range (collar H) ∪ ⋃ j, range (b j) → p ∈ (stageSystem b w).crossings :=
      fun p hl hu => ⟨(alphaUnion_stageSystem w).symm ▸ hl, (betaUnion_stageSystem w).symm ▸ hu⟩
    rcases x with x | j
    · -- the collar meets the arcs
      obtain ⟨hr, hnot⟩ := rayPoint_half_mem H 0
      have hu : (Circle.exp (H.angle 0) : ℂ) / 2 =
          ((1 / 2 : ℝ) : ℂ) * Complex.exp ((H.angle 0 : ℂ) * Complex.I) := by
        rw [Circle.coe_exp]; push_cast; ring
      have he : collar H (Circle.exp (H.angle 0)) = right cap H (rayPoint H 0 (1 / 2)) := by
        simp only [collar, halfCircle, rayPoint, hu]
      refine ⟨_, mem_range_self _, hcross _ (mem_iUnion.2 ⟨.inr (torusCircle.matching 0), ?_⟩)
        (.inl (mem_range_self (Circle.exp (H.angle 0))))⟩
      show _ ∈ range (gluedArcCircle cap H _)
      rw [range_gluedArcCircle, mem_gluedArc_iff]
      exact .inr (.inl ⟨_, ⟨hr, hnot⟩, he.symm⟩)
    · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
      exact ⟨p, hp, hcross p hl (.inr (mem_iUnion.2 ⟨j, hp⟩))⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i
    refine ⟨p, hp, mem_iUnion.2 ⟨i, hp⟩, ?_⟩
    rw [betaUnion_stageSystem]
    exact .inr (mem_iUnion.2 ⟨j, hj⟩)

/-- A finger in the working set gives a based stage. -/
theorem of_fingered {b' : Fin H.genus → Circle → Capped H}
    {c : (stageSystem b (stageBase H ρ)).FingerChart (cappedFrame H).orientation}
    (hb' : IsFreeSystem b' Θ) (hf : c.IsFingered (stageSystem b' (stageBase H ρ)))
    (hc : outer H \ workSet H ρ ⊆ (stageSystem b' (stageBase H ρ)).complement) :
    IsBased b' Θ ρ := by
  refine ⟨hb', ⟨fun i => ?_, fun j => ?_⟩, h.radius_mem, fun j => Set.disjoint_left.2 ?_⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i
    exact ⟨p, hp, j, IsFreeSystem.mem_range_of_fingered hf
      (mem_iUnion.2 ⟨lowerIndex cap H i, hp⟩) hj⟩
  · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
    exact ⟨p, IsFreeSystem.mem_range_of_fingered hf hl hp, hl⟩
  · intro z hz hzj
    have := hc ((outer_diff_workSet H h.radius_mem.2).symm.subset hz)
    refine ((mem_complement_iff false).1 this).1 ?_
    show z ∈ (stageSystem b' (stageBase H ρ)).betaUnion
    rw [betaUnion_stageSystem]
    exact .inr (mem_iUnion.2 ⟨j, hzj⟩)

end IsBased

/-- **Fingers make every region without base points a disc.** -/
theorem IsBased.exists_isPolygonal (h : IsBased b Θ ρ) :
    ∃ b', IsBased b' Θ ρ ∧ IsPolygonal b' ρ := by
  suffices key : ∀ n, ∀ b, IsBased b Θ ρ →
      ∀ G : (stageSystem b (stageBase H ρ)).CurveFrame (cappedFrame H).orientation,
        G.faceCount - Nat.card (stageSystem b (stageBase H ρ)).Region = n →
        ∃ b', IsBased b' Θ ρ ∧ IsPolygonal b' ρ by
    obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase H ρ)
    exact key _ b h G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b h G hn
  have hm : 0 < curveCount H := by
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 H.genus)
  have hne := h.times_nonempty G
  by_cases hbad : ∀ d d', dartRegion G.isTransverse d = dartRegion G.isTransverse d' →
      (∀ l, stageBase H ρ l ∉
        (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse d)) → G.SameFace d d'
  · refine ⟨b, h, fun R hR => ?_⟩
    let w₁ : Fin 1 → Capped H := fun _ => segPoint H ρ
    let G₁ : (stageSystem b w₁).CurveFrame (cappedFrame H).orientation :=
      ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
    refine G₁.nonempty_homeomorph_ball_of_sameFace (isSurfaceOfType_capped H) rfl hm
      (fun z hz => ⟨0, ?_⟩) hne fun d d' hd hd' => hbad d d' (hd.trans hd'.symm) (hd ▸ hR)
    rw [alphaUnion_stageSystem] at hz ⊢
    exact (isPreconnected_compl_lowerCircle cap H).1.subset_connectedComponentIn hz Subset.rfl
      (segPoint_mem H h.radius_mem).2
  push Not at hbad
  obtain ⟨t₀, a₀, hR₀, hfree, hta₀⟩ := hbad
  set R := dartRegion G.isTransverse t₀ with hRdef
  have hRU := h.regionSet_subset_workSet hfree
  obtain ⟨i, j₀, u, v, hi, hu, hv⟩ :=
    h.isFreeSystem.exists_free_side G (hRU.trans sdiff_subset)
  obtain ⟨t, ht⟩ := G.exists_onEdge hu (hne false i) v
  have htR : dartRegion G.isTransverse t = R := G.sideMem_unique ht.dartRegion hv
  obtain ⟨a, haR, hta⟩ : ∃ a, dartRegion G.isTransverse a = R ∧ ¬G.SameFace t a := by
    by_cases hh : G.SameFace t t₀
    · exact ⟨a₀, hR₀.symm, fun hh' => hta₀ (hh.symm.trans hh')⟩
    · exact ⟨t₀, rfl, hh⟩
  obtain ⟨j, u', v', ha⟩ : ∃ j u' v', G.OnEdge true j u' v' a := by
    obtain ⟨j, t₁, σ, v₁, hd⟩ := G.exists_dartAt true a
    obtain ⟨x, hx, hpos⟩ := (((CurveFrame.tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
      (CurveFrame.eventually_sgn_mul_pos σ)).exists
    exact ⟨j, _, v₁, hx hpos⟩
  have hw := h.stageBase_mem
  obtain ⟨b', c, u₁, u₂, hb', hf, -, -, hu₁, hu₂, hcurve, ⟨FF⟩⟩ :=
    h.isFreeSystem.exists_finger G hw (isOpen_workSet H h.radius_mem.2) sdiff_subset
      (h.diff_subset_complement _) hi hu ha.1 hv (haR ▸ ha.dartRegion) hRU
  have h' := h.of_fingered hb' hf hcurve
  have hle := FF.faceCount_le (ht.congr hu₁) (ha.congr hu₂) hta
  have : Finite (stageSystem b' (stageBase H ρ)).Region := by
    have : Finite (stageSystem b' (stageBase H ρ)).crossings :=
      FF.frame.finite_crossings.to_subtype
    exact Finite.of_surjective _
      (FF.frame.exists_dartRegion_eq_of_crossed hm (h'.times_nonempty FF.frame))
  have hlt := FF.card_region_lt hf
  have hle' := FF.frame.card_region_le_faceCount hm (h'.times_nonempty FF.frame)
  exact ih _ (by omega) b' h' FF.frame rfl

end FloerTheory.BorderedUniqueness.Nice
