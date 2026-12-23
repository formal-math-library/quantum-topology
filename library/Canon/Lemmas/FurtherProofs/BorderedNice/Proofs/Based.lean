/-
Stages with base points: a segment from the collar on the side of the diagram.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Crossing

/-!
# Based stages and their regions

On the side of the diagram the direction of the basepoint leaves the collar along a segment,
which the lower circles miss and, when it is short, the free circles too.  Its end and one point of
every region on the side of the cap are the base points.  A region without any is on the side of
the diagram off the segment, so fingers between two faces of such regions keep all this, and at the
end these regions are discs.

## Main definitions

* `FurtherProofs.BorderedNice.IsBased`: the based stages.
* `FurtherProofs.BorderedNice.IsPolygonal`: regions without base points are discs.

## Main results

* `FurtherProofs.BorderedNice.IsFreeSystem.exists_isBased`: such a stage exists.
* `FurtherProofs.BorderedNice.IsBased.exists_isPolygonal`: fingers make discs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- The point at the radius `t` in the direction of the basepoint. -/
def segPoint (t : ℝ) : Capped C H := right C H (H.endChart.symm (t : ℂ))

/-- The segment from the collar to the radius `ρ`, without its end on the collar. -/
def baseSegment (ρ : ℝ) : Set (Capped C H) := segPoint C H '' Ioc (1 / 2) ρ

/-- Where the algorithm works: the side of the diagram off the segment. -/
def workSet (ρ : ℝ) : Set (Capped C H) := outer C H \ baseSegment C H ρ

/-- The base points of a based stage: the end of the segment and points on the side of the cap. -/
def stageBase {n : ℕ} (ρ : ℝ) (w : Fin n → Capped C H) : Fin (n + 1) → Capped C H :=
  Fin.cons (segPoint C H ρ) w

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
    segPoint C H t ∉ circleSet (lowerCircle C H) := by
  intro h
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have hb : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hn.trans_lt ht.2)
  have hA := (right_mem_lower_iff C H fun ⟨w, hw, he⟩ => by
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
    segPoint C H t ∈ outer C H \ circleSet (lowerCircle C H) :=
  ⟨⟨_, symm_real_notMem H ht, rfl⟩, segPoint_notMem_lower C H ⟨ht.1.le, ht.2⟩⟩

/-- The segment is on the side of the diagram. -/
theorem baseSegment_subset {ρ : ℝ} (hρ : ρ < 1) : baseSegment C H ρ ⊆ outer C H :=
  image_subset_iff.2 fun _ ht => (segPoint_mem C H ⟨ht.1, ht.2.trans_lt hρ⟩).1

/-- The segment with its ends is continuous. -/
theorem continuousOn_segPoint {ρ : ℝ} (hρ : ρ < 1) :
    ContinuousOn (segPoint C H) (Icc (1 / 2) ρ) := by
  have hn : ∀ t ∈ Icc (1 / 2) ρ, ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  refine (right C H).continuousOn.comp (H.endChart.continuousOn_symm.comp
    (Continuous.continuousOn (by fun_prop)) fun t ht => ?_) fun t ht => ?_
  · exact mem_endChart_target H ((hn t ht).trans_lt (ht.2.trans_lt hρ))
  · rw [right_source, symm_notMem_disc_iff H
      (mem_ball_zero_iff.2 ((hn t ht).trans_lt (ht.2.trans_lt hρ))), hn t ht]
    linarith [ht.1]

/-- The working set is open. -/
theorem isOpen_workSet {ρ : ℝ} (hρ : ρ < 1) : IsOpen (workSet C H ρ) := by
  have h : workSet C H ρ = outer C H \ segPoint C H '' Icc (1 / 2) ρ := by
    ext z
    refine ⟨fun hz => ⟨hz.1, ?_⟩,
      fun hz => ⟨hz.1, fun h => hz.2 (image_mono Ioc_subset_Icc_self h)⟩⟩
    rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h'
    · refine collar_notMem_outer C H 1 ?_
      simpa [collar, halfCircle, segPoint] using hz.1
    · exact hz.2 ⟨t, ⟨h', ht.2⟩, rfl⟩
  rw [h]
  exact (isOpen_outer C H).sdiff (isCompact_Icc.image_of_continuousOn
    (continuousOn_segPoint C H hρ)).isClosed

/-- Off the working set the side of the diagram is the segment. -/
theorem outer_diff_workSet {ρ : ℝ} (hρ : ρ < 1) : outer C H \ workSet C H ρ = baseSegment C H ρ :=
  sdiff_sdiff_cancel_left (baseSegment_subset C H hρ)

/-- The closed capped surface is of type `(m, 0)`, `m` the number of curves of a family. -/
theorem isSurfaceOfType_capped : Canon.IsSurfaceOfType (curveCount C H) 0 (Capped C H) :=
  Surface.IsOfType.isSurfaceOfType_other
    (T := { carrier := (cappedFrame C H).Closed, orientation := (cappedFrame C H).orientation })
    (isOfType_gluedSurface C H)

variable {C H} {γ : Fin C.genus → Circle → Capped C H}

/-- The side of the cap off the curves. -/
def capCell (γ : Fin C.genus → Circle → Capped C H) : Set (Capped C H) :=
  capSide C H \ (circleSet (lowerCircle C H) ∪ ⋃ l, range (γ l))

/-- Base points on the side of the cap: each region there has one. -/
structure IsCapBase {n : ℕ} (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H) :
    Prop where
  /-- They are on the side of the cap, off the curves. -/
  mem : ∀ l, w l ∈ capCell γ
  /-- Each region there has one. -/
  exists_mem : ∀ z ∈ capCell γ, ∃ l, w l ∈ connectedComponentIn (capCell γ) z

/-- A based stage: free circles with all crossings, off a segment from the collar, with base points
on the side of the cap. -/
structure IsBased {n : ℕ} (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ b : Fin H.genus → Circle → Capped C H) (ρ : ℝ) : Prop where
  /-- The free circles make a stage. -/
  isFreeSystem : IsFreeSystem γ b₀ b
  /-- All curves have crossings. -/
  isCrossed : IsCrossed b
  /-- The base points on the side of the cap. -/
  isCapBase : IsCapBase γ w
  /-- The radius of the end of the segment. -/
  radius_mem : ρ ∈ Ioo (1 / 2 : ℝ) 1
  /-- The free circles miss the segment. -/
  disjoint_segment : ∀ j, Disjoint (baseSegment C H ρ) (range (b j))

/-- The regions without base points are discs. -/
def IsPolygonal {n : ℕ} (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b : Fin H.genus → Circle → Capped C H) (ρ : ℝ) : Prop :=
  ∀ R : (stageSystem γ b (stageBase C H ρ w)).Region,
    (∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R) →
      Nonempty ((stageSystem γ b (stageBase C H ρ w)).regionSet R ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)

variable {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

namespace IsFreeSystem

variable (hb : IsFreeSystem γ b₀ b)
include hb

/-- A short segment misses the free circles of a stage. -/
theorem exists_radius :
    ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1, ∀ j, Disjoint (baseSegment C H ρ) (range (b j)) := by
  have hK : IsCompact (⋃ j, range (b j)) :=
    isCompact_iUnion fun j => isCompact_range (hb.isSmoothEmbedding j).isEmbedding.continuous
  have hhalf : segPoint C H (1 / 2) ∉ ⋃ j, range (b j) := by
    rintro hm
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hm
    refine collar_notMem_outer C H 1 ?_
    have h := ht ▸ hb.mem_outer j t
    simpa [collar, halfCircle, segPoint] using h
  have hcont := continuousOn_segPoint C H (ρ := 3 / 4) (by norm_num)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont _ ⟨le_rfl, by norm_num⟩).preimage_mem_nhdsWithin
      (hK.isClosed.isOpen_compl.mem_nhds hhalf))
  refine ⟨min (3 / 4) (1 / 2 + ε / 2), ⟨lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun j => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hj
  refine hεs ⟨?_, ht.1.le, ht.2.trans (min_le_left _ _)⟩ (mem_iUnion.2 ⟨j, hj⟩)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2.trans (min_le_right _ _)]

/-- Every curve of a stage with all crossings has a crossing. -/
theorem times_nonempty (hc : IsCrossed b) {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) (a : Bool)
    (i : Fin (curveCount C H)) : (G.times a i).Nonempty := by
  suffices hp : ∃ p ∈ (stageSystem γ b w).circle a i, p ∈ (stageSystem γ b w).crossings by
    obtain ⟨p, hp, hpc⟩ := hp
    rw [← G.range_core a i] at hp
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t, hpc⟩
  have hcross : ∀ p, p ∈ circleSet (lowerCircle C H) →
      p ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) → p ∈ (stageSystem γ b w).crossings :=
    fun p hl hu => ⟨(alphaUnion_stageSystem w).symm ▸ hl, (betaUnion_stageSystem w).symm ▸ hu⟩
  cases a
  · show ∃ p ∈ range (upperFamily γ b i), p ∈ (stageSystem γ b w).crossings
    unfold upperFamily
    rcases upperIndex C H i with l | j
    · obtain ⟨t, ht⟩ := hb.isCapSystem.exists_crossing l
      exact ⟨_, mem_range_self t, hcross _ ht (.inl (mem_iUnion.2 ⟨l, mem_range_self t⟩))⟩
    · obtain ⟨p, hp, hl⟩ := hc.free j
      exact ⟨p, hp, hcross p hl (.inr (mem_iUnion.2 ⟨j, hp⟩))⟩
  · show ∃ p ∈ range (lowerFamily C H i), p ∈ (stageSystem γ b w).crossings
    by_cases hi : ∀ j, lowerIndex C H i ≠ .inl (.inl j)
    · obtain ⟨p, hp, j, hj⟩ := hc.lower i hi
      exact ⟨p, hp, hcross p (mem_iUnion.2 ⟨_, hp⟩) (.inr (mem_iUnion.2 ⟨j, hj⟩))⟩
    · push Not at hi
      obtain ⟨j, hj⟩ := hi
      obtain ⟨l, t, ht⟩ := hb.isCapSystem.exists_alpha j
      refine ⟨γ l t, ?_, hcross _ (mem_iUnion.2 ⟨_, ht⟩)
        (.inl (mem_iUnion.2 ⟨l, mem_range_self t⟩))⟩
      rwa [lowerFamily, hj]

/-- The regions of a stage with all crossings are finitely many. -/
theorem finite_region (hc : IsCrossed b) {n : ℕ} (w : Fin n → Capped C H) :
    Finite (stageSystem γ b w).Region := by
  obtain ⟨G⟩ := hb.exists_frame w
  have : Finite (stageSystem γ b w).crossings := G.finite_crossings.to_subtype
  exact Finite.of_surjective _ (G.exists_dartRegion_eq_of_crossed
    (Nat.add_pos_right _ (Nat.add_pos_left hb.isCapSystem.pos _)) (hb.times_nonempty hc G))

/-- A region that meets the side of the cap is in it. -/
theorem regionSet_subset_capCell {n : ℕ} {w : Fin n → Capped C H}
    {R : (stageSystem γ b w).Region} {z : Capped C H} (hz : z ∈ (stageSystem γ b w).regionSet R)
    (hzo : z ∉ outer C H) : (stageSystem γ b w).regionSet R ⊆ capCell γ := by
  intro y hy
  have hyc := regionSet_subset_complement R hy
  have hyo : y ∉ outer C H := fun h => hzo (regionSet_subset_outer hb.isCapSystem hy h hz)
  rw [capCell, ← hb.capSide_inter_complement w]
  refine ⟨fun h => h.elim hyo fun hcol => ?_, hyc⟩
  exact ((mem_complement_iff false).1 hyc).1 ((betaUnion_stageSystem w).symm.subset
    (.inl (hb.isCapSystem.range_collar_subset hcol)))

/-- **Base points on the side of the cap.** -/
theorem exists_isCapBase (hc : IsCrossed b) :
    ∃ (n : ℕ) (w : Fin n → Capped C H), IsCapBase γ w := by
  let w₀ : Fin 0 → Capped C H := fun l => l.elim0
  have := hb.finite_region hc w₀
  set A : Set (stageSystem γ b w₀).Region :=
    {R | ∃ z ∈ (stageSystem γ b w₀).regionSet R, z ∉ outer C H}
  choose f hf hfo using fun R : A => R.2
  have hfin : Finite A := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨n, fun l => f (e.symm l), fun l => ?_, fun z hz => ?_⟩
  · exact hb.regionSet_subset_capCell (hf _) (hfo _) (hf _)
  have hzc : z ∈ (stageSystem γ b w₀).complement :=
    ((hb.capSide_inter_complement w₀).symm.subset hz).2
  have hzo : z ∉ outer C H := fun h => hz.1 (.inl h)
  set R : (stageSystem γ b w₀).Region := ConnectedComponents.mk ⟨z, hzc⟩
  have hzR : z ∈ (stageSystem γ b w₀).regionSet R := mem_regionSet.2 ⟨hzc, rfl⟩
  refine ⟨e ⟨R, z, hzR, hzo⟩, ?_⟩
  have hpre : IsPreconnected ((stageSystem γ b w₀).regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hzR]
    exact isPreconnected_connectedComponentIn
  refine hpre.subset_connectedComponentIn hzR (hb.regionSet_subset_capCell hzR hzo) ?_
  rw [e.symm_apply_apply]
  exact hf ⟨R, z, hzR, hzo⟩

/-- Every stage with all crossings is based. -/
theorem exists_isBased (hc : IsCrossed b) :
    ∃ (n : ℕ) (w : Fin n → Capped C H) (ρ : ℝ), IsBased γ w b₀ b ρ := by
  obtain ⟨ρ, hρ, hd⟩ := hb.exists_radius
  obtain ⟨n, w, hw⟩ := hb.exists_isCapBase hc
  exact ⟨n, w, ρ, hb, hc, hw, hρ, hd⟩

end IsFreeSystem

variable {n : ℕ} {w : Fin n → Capped C H}

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
include h

/-- There are curves. -/
theorem curveCount_pos : 0 < curveCount C H :=
  Nat.add_pos_right _ (Nat.add_pos_left h.isFreeSystem.isCapSystem.pos _)

/-- The end of the segment is on the side of the diagram. -/
theorem segPoint_mem_outer : segPoint C H ρ ∈ outer C H :=
  baseSegment_subset C H h.radius_mem.2 ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩

/-- The segment is off the curves. -/
theorem segment_subset_complement {m : ℕ} (x : Fin m → Capped C H) :
    baseSegment C H ρ ⊆ (stageSystem γ b x).complement := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := id hz
  rintro (ha | hb')
  · rw [alphaUnion_stageSystem] at ha
    exact (segPoint_mem C H ⟨ht.1, ht.2.trans_lt h.radius_mem.2⟩).2 ha
  · rw [betaUnion_stageSystem] at hb'
    rcases hb' with hb' | hb'
    · obtain ⟨l, u, hu⟩ := mem_iUnion.1 hb'
      exact h.isFreeSystem.isCapSystem.notMem_outer l u
        (hu ▸ baseSegment_subset C H h.radius_mem.2 hz)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hb'
      exact Set.disjoint_left.1 (h.disjoint_segment j) hz hj

/-- The curves on the side of the diagram are in the working set. -/
theorem diff_subset_complement {m : ℕ} (x : Fin m → Capped C H) :
    outer C H \ workSet C H ρ ⊆ (stageSystem γ b x).complement :=
  (outer_diff_workSet C H h.radius_mem.2).subset.trans (h.segment_subset_complement x)

/-- The base points are off the curves. -/
theorem stageBase_mem (l : Fin (n + 1)) :
    stageBase C H ρ w l ∈ (stageSystem γ b (stageBase C H ρ w)).complement := by
  cases l using Fin.cases with
  | zero => exact h.segment_subset_complement _ ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩
  | succ l =>
    exact ((h.isFreeSystem.capSide_inter_complement _).symm.subset (h.isCapBase.mem l)).2

/-- A region without base points is in the working set. -/
theorem regionSet_subset_workSet {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    (hR : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R) :
    (stageSystem γ b (stageBase C H ρ w)).regionSet R ⊆ workSet C H ρ := by
  obtain ⟨⟨z, hz⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have hmem : z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := mem_regionSet.2 ⟨hz, hzR⟩
  have ho : z ∈ outer C H := by
    by_contra hno
    have hsub := h.isFreeSystem.regionSet_subset_capCell hmem hno
    obtain ⟨l, hl⟩ := h.isCapBase.exists_mem z (hsub hmem)
    refine hR l.succ (subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn ?_
      (mem_connectedComponentIn (hsub hmem)) hmem hl)
    exact (connectedComponentIn_subset _ _).trans
      ((h.isFreeSystem.capSide_inter_complement _).symm.subset.trans inter_subset_right)
  refine fun y hy => ⟨regionSet_subset_outer h.isFreeSystem.isCapSystem hmem ho hy,
    fun hys => hR 0 ?_⟩
  exact subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
      ((continuousOn_segPoint C H h.radius_mem.2).mono Ioc_subset_Icc_self))
    (h.segment_subset_complement _) hys hy ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩

/-- Every curve of a based stage has a crossing. -/
theorem times_nonempty {m : ℕ} {x : Fin m → Capped C H}
    (G : (stageSystem γ b x).CurveFrame (cappedFrame C H).orientation) (a : Bool)
    (i : Fin (curveCount C H)) : (G.times a i).Nonempty :=
  h.isFreeSystem.times_nonempty h.isCrossed G a i

/-- A finger in the working set gives a based stage. -/
theorem of_fingered {b' : Fin H.genus → Circle → Capped C H}
    {c : (stageSystem γ b (stageBase C H ρ w)).FingerChart (cappedFrame C H).orientation}
    (hb' : IsFreeSystem γ b₀ b') (hf : c.IsFingered (stageSystem γ b' (stageBase C H ρ w)))
    (hc : outer C H \ workSet C H ρ ⊆ (stageSystem γ b' (stageBase C H ρ w)).complement) :
    IsBased γ w b₀ b' ρ := by
  refine ⟨hb', ⟨fun i hi => ?_, fun j => ?_⟩, h.isCapBase, h.radius_mem,
    fun j => Set.disjoint_left.2 ?_⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i hi
    exact ⟨p, hp, j, IsFreeSystem.mem_range_of_fingered hf
      (mem_iUnion.2 ⟨lowerIndex C H i, hp⟩) hj⟩
  · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
    exact ⟨p, IsFreeSystem.mem_range_of_fingered hf hl hp, hl⟩
  · intro z hz hzj
    have := hc ((outer_diff_workSet C H h.radius_mem.2).symm.subset hz)
    refine ((mem_complement_iff false).1 this).1 ?_
    show z ∈ (stageSystem γ b' (stageBase C H ρ w)).betaUnion
    rw [betaUnion_stageSystem]
    exact .inr (mem_iUnion.2 ⟨j, hzj⟩)

end IsBased

/-- **Fingers make every region without base points a disc.** -/
theorem IsBased.exists_isPolygonal (h : IsBased γ w b₀ b ρ) :
    ∃ b', IsBased γ w b₀ b' ρ ∧ IsPolygonal γ w b' ρ := by
  suffices key : ∀ n, ∀ b, IsBased γ w b₀ b ρ →
      ∀ G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        G.faceCount - Nat.card (stageSystem γ b (stageBase C H ρ w)).Region = n →
        ∃ b', IsBased γ w b₀ b' ρ ∧ IsPolygonal γ w b' ρ by
    obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase C H ρ w)
    exact key _ b h G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b h G hn
  have hm := h.curveCount_pos
  have hne := h.times_nonempty G
  by_cases hbad : ∀ d d', dartRegion G.isTransverse d = dartRegion G.isTransverse d' →
      (∀ l, stageBase C H ρ w l ∉
        (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d)) →
      G.SameFace d d'
  · refine ⟨b, h, fun R hR => ?_⟩
    let w₁ : Fin 1 → Capped C H := fun _ => segPoint C H ρ
    let G₁ : (stageSystem γ b w₁).CurveFrame (cappedFrame C H).orientation :=
      ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
    refine G₁.nonempty_homeomorph_ball_of_sameFace (isSurfaceOfType_capped C H) rfl hm
      (fun z hz => ⟨0, ?_⟩) hne fun d d' hd hd' => hbad d d' (hd.trans hd'.symm) (hd ▸ hR)
    rw [alphaUnion_stageSystem] at hz ⊢
    exact (isPreconnected_compl_lowerCircle C H).1.subset_connectedComponentIn hz Subset.rfl
      (segPoint_mem C H h.radius_mem).2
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
    h.isFreeSystem.exists_finger G hw (isOpen_workSet C H h.radius_mem.2) sdiff_subset
      (h.diff_subset_complement _) hi hu ha.1 hv (haR ▸ ha.dartRegion) hRU
  have h' := h.of_fingered hb' hf hcurve
  have hle := FF.faceCount_le (ht.congr hu₁) (ha.congr hu₂) hta
  have : Finite (stageSystem γ b' (stageBase C H ρ w)).Region := by
    have : Finite (stageSystem γ b' (stageBase C H ρ w)).crossings :=
      FF.frame.finite_crossings.to_subtype
    exact Finite.of_surjective _
      (FF.frame.exists_dartRegion_eq_of_crossed hm (h'.times_nonempty FF.frame))
  have hlt := FF.card_region_lt hf
  have hle' := FF.frame.card_region_le_faceCount hm (h'.times_nonempty FF.frame)
  exact ih _ (by omega) b' h' FF.frame rfl

end FurtherProofs.BorderedNice
