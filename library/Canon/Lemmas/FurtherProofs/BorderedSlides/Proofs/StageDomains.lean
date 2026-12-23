/-
The positive domains of the diagram of a stage on the map of the stage.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.UnmarkedFaces
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# Domains on the map of a stage

The values at the darts of a positive domain of the bordered diagram of a based stage are a domain
on the map of the stage.  When the regions without base points are discs, every domain on the map
comes from exactly one positive domain that is zero on the curves.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isDomain_dartValue`: a positive domain on the map.
* `FurtherProofs.BorderedNice.IsBased.bijOn_dartValue`: the domains on the map.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice.IsBased

open BorderedSlides (IsDomain cornerSum dartSign)

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}
  (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
  {f : h.isFreeSystem.bordered.Surface → ℤ}

omit h in
/-- The alternating sum round a crossing of the map, with the sign of the dart. -/
theorem cornerSum_eq (v : (stageSystem γ b (stageBase C H ρ w)).Dart → ℤ)
    (d : (stageSystem γ b (stageBase C H ρ w)).Dart) :
    cornerSum (M := G.toSquareMap) v d = dartSign (M := G.toSquareMap) d *
      (v (d.1, 0) - v (d.1, 1) + v (d.1, 2) - v (d.1, 3)) := by
  obtain ⟨p, j⟩ := d
  have h0 : v (p, j) - v (p, flipSide true j) - v (p, flipSide false j) +
      v (p, flipSide true (flipSide false j)) = (if decide (j.val % 2 = 1) then -1 else 1) *
        (v (p, 0) - v (p, 1) + v (p, 2) - v (p, 3)) := by
    fin_cases j <;> simp [flipSide] <;> ring
  exact h0

/-- The direction of the basepoint goes to the segment. -/
theorem side_mem_baseSegment {a : h.isFreeSystem.bordered.Surface}
    (ha : a ∈ h.isFreeSystem.bordered.baseRay) :
    a ≠ h.isFreeSystem.bordered.puncture ∧ h.side a ∈ baseSegment C H ρ := by
  obtain ⟨s, hs, rfl⟩ := ha
  have hr := h.sideRadius_mem
  have hrρ : h.sideRadius ≤ ρ := min_le_right _ _
  have hr0 : 0 < h.sideRadius := by linarith [hr.1]
  have hκr : h.sideRadius * ((h.sideRadius - 1 / 2) / h.sideRadius) = h.sideRadius - 1 / 2 := by
    field_simp
  have hκ0 : 0 < (h.sideRadius - 1 / 2) / h.sideRadius := div_pos (by linarith [hr.1]) hr0
  have hz : (h.isFreeSystem.bordered.endChart.symm (s : ℂ) : H.Surface) =
      H.endChart.symm (((s / 2 : ℝ) : ℂ) * 1) := by
    refine (H.shrunkChart_symm_apply (r := 1 / 2) (by norm_num) _).trans (congrArg _ ?_)
    push_cast
    ring
  refine ⟨fun e => ?_, 1 / 2 + s / 2 * ((h.sideRadius - 1 / 2) / h.sideRadius), ⟨?_, ?_⟩, ?_⟩
  · have h0 := congrArg H.endChart (hz.symm.trans e)
    rw [H.endChart.right_inv (mem_endChart_target H (by
      rw [mul_one, Complex.norm_real, Real.norm_of_nonneg] <;> linarith [hs.1, hs.2])), mul_one,
      show H.endChart h.isFreeSystem.bordered.puncture = 0 from H.endChart_spec.2.1] at h0
    exact (half_pos hs.1).ne' (Complex.ofReal_eq_zero.1 h0)
  · nlinarith [hs.1, mul_pos hs.1 hκ0]
  · nlinarith [hs.2, hr.1, mul_lt_mul_of_pos_right hs.2 hκ0]
  · refine Eq.trans ?_ (congrArg h.side hz).symm
    refine Eq.trans ?_ (sideMap_polar C H hr ⟨by linarith [hs.1], by linarith [hs.2, hr.1]⟩
      norm_one).symm
    rw [mul_one]
    rfl

include h in
/-- A region that meets the segment contains it. -/
theorem baseSegment_subset_regionSet {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    {z : Capped C H} (hz : z ∈ baseSegment C H ρ)
    (hzR : z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R) :
    baseSegment C H ρ ⊆ (stageSystem γ b (stageBase C H ρ w)).regionSet R :=
  subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
    ((continuousOn_segPoint C H h.radius_mem.2).mono Ioc_subset_Icc_self))
    (h.segment_subset_complement _) hz hzR

section

variable (hf : ∀ a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
    ∀ b' ∈ connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a, f b' = f a)
include hf

/-- A function on the regions that vanishes at the basepoint vanishes at the base points. -/
theorem sideValue_stageBase (hbase : ∀ a ∈ h.isFreeSystem.bordered.baseRay, f a = 0)
    (l : Fin (m + 1)) : h.sideValue f (stageBase C H ρ w l) = 0 := by
  cases l using Fin.cases with
  | succ l => exact if_neg fun ho => (h.isCapBase.mem l).1 (.inl ho)
  | zero =>
    have ha : h.isFreeSystem.bordered.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈
        h.isFreeSystem.bordered.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨hne, hseg⟩ := h.side_mem_baseSegment ha
    have h0 : stageBase C H ρ w 0 ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (ConnectedComponents.mk ⟨_, h.stageBase_mem 0⟩) := mem_regionSet.2 ⟨h.stageBase_mem 0, rfl⟩
    rw [h.sideValue_eq hf h0 (h.baseSegment_subset_regionSet ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ h0
      hseg), h.sideValue_side f hne]
    exact hbase _ ha

/-- The value at a marked dart is zero. -/
theorem dartValue_of_marked (hbase : ∀ a ∈ h.isFreeSystem.bordered.baseRay, f a = 0)
    {d : (stageSystem γ b (stageBase C H ρ w)).Dart} (hd : G.toSquareMap.marked d) :
    h.dartValue G f d = 0 := by
  obtain ⟨l, hl⟩ := hd
  rw [h.dartValue_eq G hf hl]
  exact h.sideValue_stageBase hf hbase l

end

/-- The darts at the points of a generator. -/
theorem indicator_dartsAt (x : Set h.isFreeSystem.bordered.Surface)
    {d : (stageSystem γ b (stageBase C H ρ w)).Dart} (hd : (d.1 : Capped C H) ∈ outer C H) :
    (h.dartsAt x).indicator 1 d = (x.indicator 1 (h.side.symm d.1) : ℤ) := by
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr (and_iff_right hd) rfl rfl

/-- **A positive domain on the map.** -/
theorem isDomain_dartValue {x y : h.isFreeSystem.bordered.Generator}
    (hf : Boundedness.IsPositiveDomain h.isFreeSystem.bordered x y f) :
    IsDomain (M := G.toSquareMap) (stageCurves G).free (h.dartsAt x.1) (h.dartsAt y.1)
      (h.dartValue G f) where
  sA d := h.dartValue_congr G hf.eq_on_regions (CurveFrame.dartRegion_edgeStep true d)
  sB d := h.dartValue_congr G hf.eq_on_regions (CurveFrame.dartRegion_edgeStep false d)
  marked d hd := h.dartValue_of_marked G hf.eq_on_regions hf.baseRay hd
  nonneg d := by
    have hz := regionSet_subset_complement _
      (mem_regionSet.2 ⟨_, rfl⟩ : _ ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse d))
    rw [dartValue, sideValue]
    split_ifs with ho
    exacts [hf.nonneg _ (h.side_symm_notMem hz ho), le_rfl]
  corner d hd := by
    rw [cornerSum_eq, (h.hasCornerJumps_iff G hf.eq_on_regions x y).1 hf.corners d.1 hd,
      h.indicator_dartsAt _ hd, h.indicator_dartsAt _ hd]

section

variable {v : (stageSystem γ b (stageBase C H ρ w)).Dart → ℤ}
  (hv : ∀ d d', dartRegion G.isTransverse d = dartRegion G.isTransverse d' → v d = v d')
include hv

/-- A function on the darts that has one value on each region and vanishes on the side of the cap
is the one of a function on the diagram. -/
theorem exists_dartValue_eq (hcap : ∀ d, ¬ (stageSystem γ b (stageBase C H ρ w)).regionSet
      (dartRegion G.isTransverse d) ⊆ outer C H → v d = 0) :
    ∃ f : h.isFreeSystem.bordered.Surface → ℤ,
      (∀ a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet, f a = 0) ∧
      (∀ a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
        ∀ b' ∈ connectedComponentIn
          (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a, f b' = f a) ∧
      h.dartValue G f = v := by
  classical
  choose e he using G.exists_dartRegion_eq_of_crossed h.curveCount_pos (h.times_nonempty G)
  have hval : ∀ {d d' R}, dartRegion G.isTransverse d = R → dartRegion G.isTransverse d' = R →
      v d = v d' := fun hd hd' => hv _ _ (hd.trans hd'.symm)
  let f : h.isFreeSystem.bordered.Surface → ℤ := fun y =>
    if hy : y ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet then
      v (e (ConnectedComponents.mk ⟨h.side y, (h.side_mem_complement_iff (h.ne_puncture hy)).2 hy⟩))
    else 0
  have hf : ∀ {y}, y ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet →
      ∀ d, h.side y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse d) → f y = v d := fun {y} hy d hd => by
    rw [show f y = _ from dif_pos hy]
    exact hv _ _ ((he _).trans (eq_of_mem_regionSet (mem_regionSet.2 ⟨_, rfl⟩) hd))
  refine ⟨f, fun a ha => dif_neg (not_not.2 ha), fun a ha b' hb' => ?_, funext fun d => ?_⟩
  · have hoff := connectedComponentIn_subset
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a
    have hac := (h.side_mem_complement_iff (h.ne_puncture ha)).2 ha
    have hsa : h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse (e (ConnectedComponents.mk ⟨_, hac⟩))) :=
      (he _).symm ▸ mem_regionSet.2 ⟨hac, rfl⟩
    rw [hf ha _ hsa, hf (hoff hb') _ (subset_regionSet_of_isPreconnected
      (isPreconnected_connectedComponentIn.image _ (h.side.continuousOn.mono fun y hy =>
        h.ne_puncture (hoff hy))) ?_ (mem_image_of_mem _ (mem_connectedComponentIn ha)) hsa
      (mem_image_of_mem _ hb'))]
    rintro _ ⟨y, hy, rfl⟩
    exact (h.side_mem_complement_iff (h.ne_puncture (hoff hy))).2 (hoff hy)
  · have hz : _ ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d) :=
      mem_regionSet.2 ⟨_, rfl⟩
    rw [dartValue, sideValue]
    split_ifs with ho
    · refine hf (h.side_symm_notMem (regionSet_subset_complement _ hz) ho) d ?_
      rwa [h.side.right_inv ho]
    · exact (hcap d fun hsub => ho (hsub hz)).symm

end

/-- Every region of the diagram has a dart. -/
theorem exists_dart {a : h.isFreeSystem.bordered.Surface}
    (ha : a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet) :
    ∃ d, h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
      (dartRegion G.isTransverse d) := by
  have hac := (h.side_mem_complement_iff (h.ne_puncture ha)).2 ha
  obtain ⟨d, hd⟩ := G.exists_dartRegion_eq_of_crossed h.curveCount_pos (h.times_nonempty G)
    (ConnectedComponents.mk ⟨_, hac⟩)
  exact ⟨d, hd ▸ mem_regionSet.2 ⟨hac, rfl⟩⟩

/-- **The domains on the map.**  When the regions without base points are discs, the positive
domains of the diagram are the domains of the map. -/
theorem bijOn_dartValue (hp : IsPolygonal γ w b ρ) (x y : h.isFreeSystem.bordered.Generator) :
    BijOn (h.dartValue G)
      {f | (∀ a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet, f a = 0) ∧
        Boundedness.IsPositiveDomain h.isFreeSystem.bordered x y f}
      {v | IsDomain (M := G.toSquareMap) (stageCurves G).free (h.dartsAt x.1)
        (h.dartsAt y.1) v} := by
  refine ⟨fun f hf => h.isDomain_dartValue G hf.2, fun f hf f' hf' e => funext fun a => ?_,
    fun v hv => ?_⟩
  · by_cases ha : a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet
    · rw [hf.1 a ha, hf'.1 a ha]
    · obtain ⟨d, hd⟩ := h.exists_dart G ha
      rw [← h.sideValue_side f (h.ne_puncture ha), ← h.sideValue_side f' (h.ne_puncture ha),
        ← h.dartValue_eq G hf.2.eq_on_regions hd, ← h.dartValue_eq G hf'.2.eq_on_regions hd, e]
  · replace hv : IsDomain (M := G.toSquareMap) (stageCurves G).free (h.dartsAt x.1)
      (h.dartsAt y.1) v := hv
    have hreg : ∀ d d', dartRegion G.isTransverse d = dartRegion G.isTransverse d' →
        v d = v d' := by
      intro d d' hdd
      by_cases hm : G.toSquareMap.marked d
      · rw [hv.marked d hm, hv.marked d' (by obtain ⟨l, hl⟩ := hm; exact ⟨l, hdd ▸ hl⟩)]
      · refine ((G.sameFace_of_isDisc (hp _ fun l hl => hm ⟨l, hl⟩) hdd.symm).mem_iff
          (T := {z | v d = v z}) fun a z hz => ?_).1 rfl
        cases a
        exacts [hz.trans (hv.sB z).symm, hz.trans (hv.sA z).symm]
    obtain ⟨f, h0, hf, rfl⟩ := h.exists_dartValue_eq G hreg fun d hd => hv.marked d (by
      by_contra hm
      exact hd ((h.regionSet_subset_workSet fun l hl => hm ⟨l, hl⟩).trans sdiff_subset))
    refine ⟨f, ⟨h0, hf, fun a ha => ?_, fun a ha => ?_, ?_⟩, rfl⟩
    · obtain ⟨d, hd⟩ := h.exists_dart G ha
      rw [← h.sideValue_side f (h.ne_puncture ha), ← h.dartValue_eq G hf hd]
      exact hv.nonneg d
    · by_cases hac : a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet
      · exact h0 a hac
      obtain ⟨d, hd⟩ := h.exists_dart G hac
      rw [← h.sideValue_side f (h.ne_puncture hac), ← h.dartValue_eq G hf hd]
      exact hv.marked d ⟨0, h.baseSegment_subset_regionSet (h.side_mem_baseSegment ha).2 hd
        ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩⟩
    · refine (h.hasCornerJumps_iff G hf x y).2 fun p hp => ?_
      have hs : dartSign (M := G.toSquareMap) (p, 0) = 1 := rfl
      have hc := hv.corner (p, 0) hp
      rwa [cornerSum_eq, h.indicator_dartsAt _ hp, h.indicator_dartsAt _ hp, hs, one_mul,
        one_mul] at hc

end FurtherProofs.BorderedNice.IsBased
