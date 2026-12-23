/-
The index of a positive domain of the diagram of a stage on the map of the stage.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageSectors

/-!
# The index on the map of a stage

In a based stage whose regions without base points are bigons and squares the Euler measure of such
a region in the bordered diagram is a quarter of the number of its darts if it is a bigon, and else
zero: the corners of the region are its darts off the collar, and the darts on the collar stand for
the corners at the puncture.

## Main results

* `FurtherProofs.BorderedNice.IsBased.four_mul_regionMeasure`: the measure of a region.
* `FurtherProofs.BorderedNice.IsBased.four_mul_embeddedIndex`: the index.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

open BorderedSlides (bigonDarts dartSum weight)

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}

/-- A face whose edges commute has four darts, those of a bigon counted twice. -/
theorem ncard_add_ncard_bigonDarts (M : SquareMap) {x : M.Dart} {F : Set M.Dart}
    (hc : M.sA (M.sB x) = M.sB (M.sA x)) (hF : F = {x, M.sA x, M.sB x, M.sA (M.sB x)}) :
    F.ncard + (bigonDarts M ∩ F).ncard = 4 := by
  have h01 : x ≠ M.sA x := (M.sA_ne_self x).symm
  by_cases h12 : M.sA x = M.sB x
  · have hF' : F = {x, M.sA x} := by
      rw [hF, ← h12, M.sA_sA]
      ext y
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    have hb : bigonDarts M ∩ F = F := inter_eq_right.2 fun y hy => by
      rw [hF'] at hy
      rcases hy with rfl | rfl
      · exact h12
      · show M.sA (M.sA x) = M.sB (M.sA x)
        rw [M.sA_sA, h12, M.sB_sB]
    rw [hb, hF', ncard_pair h01]
  · have h02 : x ≠ M.sB x := (M.sB_ne_self x).symm
    have h03 : x ≠ M.sA (M.sB x) := fun e => h12 (by conv_lhs => rw [e, M.sA_sA])
    have h13 : M.sA x ≠ M.sA (M.sB x) := M.sA_injective.ne h02
    have h23 : M.sB x ≠ M.sA (M.sB x) := (M.sA_ne_self _).symm
    have hb : bigonDarts M ∩ F = ∅ := eq_empty_of_forall_notMem fun y ⟨hy, hyF⟩ => by
      replace hy : M.sA y = M.sB y := hy
      rw [hF] at hyF
      rcases hyF with rfl | rfl | rfl | rfl
      · exact h12 hy
      · rw [M.sA_sA, ← hc] at hy
        exact h03 hy
      · rw [M.sB_sB] at hy
        exact h03 hy.symm
      · rw [M.sA_sA, hc, M.sB_sB] at hy
        exact h12 hy.symm
    rw [hb, hF, ncard_empty, ncard_insert_of_notMem (by simp [h01, h02, h03]),
      ncard_insert_of_notMem (by simp [h12, h13]), ncard_pair h23]

/-- A point of the collar on a lower circle is at the direction of an end. -/
theorem exists_end_of_collar {u : Circle} (hu : collar C H u ∈ circleSet (lowerCircle C H)) :
    ∃ q, collar C H u = collar C H (Circle.exp (H.angle q)) := by
  have hn : ‖(u : ℂ) / 2‖ = 1 / 2 := by rw [norm_div, Circle.norm_coe]; norm_num
  obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H
    (z := (u : ℂ) / 2) (mem_ball_zero_iff.2 (hn.trans_lt (by norm_num)))
    (norm_pos_iff.1 (hn ▸ one_half_pos))).1
      (.inl ((right_mem_lower_iff C H (halfCircle_spec H u).2.2).1 hu))
  refine ⟨q, congrArg _ (Circle.ext ?_)⟩
  rw [hn] at hq
  rw [Circle.coe_exp]
  push_cast at hq
  linear_combination 2 * hq

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)

/-- A region of the diagram is a region of the stage. -/
theorem mem_component_iff {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    {a : h.isFreeSystem.bordered.Surface}
    (ha : a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)
    (hR : h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R)
    {y : h.isFreeSystem.bordered.Surface} (hy : y ≠ h.isFreeSystem.bordered.puncture) :
    y ∈ connectedComponentIn
        (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ↔
      h.side y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
  refine ⟨fun hya => (h.side_mem_regionSet_iff ha hya).2 hR, fun hyR => ?_⟩
  have hRo : (stageSystem γ b (stageBase C H ρ w)).regionSet R ⊆ h.side.target :=
    regionSet_subset_outer h.isFreeSystem.isCapSystem hR (h.side.map_source (h.ne_puncture ha))
  have hpre : IsPreconnected ((stageSystem γ b (stageBase C H ρ w)).regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hR]
    exact isPreconnected_connectedComponentIn
  rw [← h.side.left_inv hy]
  refine (hpre.image h.side.symm (h.side.continuousOn_symm.mono hRo)).subset_connectedComponentIn
    ⟨_, hR, h.side.left_inv (h.ne_puncture ha)⟩ ?_ (mem_image_of_mem _ hyR)
  rintro _ ⟨z, hz, rfl⟩
  exact h.side_symm_notMem (regionSet_subset_complement _ hz) (hRo hz)

section

variable {R : (stageSystem γ b (stageBase C H ρ w)).Region} {a : h.isFreeSystem.bordered.Surface}
  (ha : a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)
  (hR : h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R)
  (hun : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R)
include ha hR

/-- The corners of a region are its darts on the side of the diagram. -/
theorem cornerCount_component :
    FloerAnalysis.cornerCount (fun _ : Fin 1 => h.isFreeSystem.bordered.alphaSet)
        (fun _ : Fin 1 => h.isFreeSystem.bordered.betaSet)
        (connectedComponentIn
          (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a) =
      {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∈ outer C H}.ncard := by
  have hfin : Finite (stageSystem γ b (stageBase C H ρ w)).Dart := G.toSquareMap.finite
  refine FloerTheory.BorderedNice.cornerCount_of_hasCorners
    (fun p hp => h.isFreeSystem.bordered.exists_isCrossingChart hp)
    ⟨a, by rwa [offCurves_eq], by rw [offCurves_eq]⟩
    (hasCorners_of_darts G.isTransverse (f := h.side) (fun y hy => h.side_mem_alphaUnion_iff hy)
      (fun y hy => h.side_mem_betaUnion_iff hy) (fun y hy => (h.side_mem_crossings hy).1)
      (fun y hy => h.mem_component_iff ha hR hy) ?_)
  exact (Set.toFinite _).cast_ncard_eq.symm

include hun

open Classical in
/-- The darts of an unmarked region on the collar stand for its corners at the puncture. -/
theorem card_sectors :
    (Finset.univ.filter fun q : Fin (4 * k) => h.isFreeSystem.bordered.sectorPoint q.castSucc ∈
        connectedComponentIn
          (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a).card +
      (Finset.univ.filter fun q : Fin (4 * k) => h.isFreeSystem.bordered.sectorPoint q.succ ∈
        connectedComponentIn
          (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a).card =
      {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∉ outer C H}.ncard := by
  choose e hp hpar hmem hcap using h.exists_collar_dart G
  have hiff : ∀ q v, h.isFreeSystem.bordered.sectorPoint (cond v q.succ q.castSucc) ∈
      connectedComponentIn
        (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ↔
        dartRegion G.isTransverse (e q v) = R := fun q v => by
    rw [h.mem_component_iff ha hR
      (h.ne_puncture (h.isFreeSystem.bordered.sectorPoint_notMem _))]
    exact ⟨fun hs => eq_of_mem_regionSet (hmem q v) hs, fun he => he ▸ hmem q v⟩
  have hinj : Function.Injective fun x : Fin (4 * k) × Bool => e x.1 x.2 := by
    rintro ⟨q, v⟩ ⟨q', v'⟩ he
    replace he : e q v = e q' v' := he
    have h1 : q = q' := collar_end_injective (C := C) (H := H)
      ((hp q v).symm.trans ((congrArg (fun d => (d.1 : Capped C H)) he).trans (hp q' v')))
    have h2 : v = v' :=
      (hpar q v).symm.trans ((congrArg G.toSquareMap.parity he).trans (hpar q' v'))
    rw [h1, h2]
  have himage : {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
      dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∉ outer C H} =
        (fun x : Fin (4 * k) × Bool => e x.1 x.2) ''
          {x | dartRegion G.isTransverse (e x.1 x.2) = R} := by
    ext d
    constructor
    · rintro ⟨hd, ho⟩
      obtain ⟨u, hu⟩ :=
        h.mem_collar_of_unmarked G (hd.symm ▸ hun) ((h.crossing_mem_cap_iff d.1).2 ho)
      obtain ⟨q, hq⟩ := exists_end_of_collar (C := C) (H := H) (u := u)
        ((alphaUnion_stageSystem _).subset (hu ▸ d.1.2.1))
      rcases eq_or_opposite G (d := e q (G.toSquareMap.parity d)) (d' := d)
        (Subtype.ext ((hp q _).trans (hq.symm.trans hu))) (hpar q _).symm with he | he
      · exact ⟨(q, G.toSquareMap.parity d), (congrArg _ he.symm).trans hd, he.symm⟩
      · obtain ⟨l, hl⟩ := h.marked_of_not_subset G (he.symm ▸ hcap q (G.toSquareMap.parity d))
        exact absurd (hd ▸ hl) (hun l)
    · rintro ⟨⟨q, v⟩, hx, rfl⟩
      exact ⟨hx, (hp q v).symm ▸ collar_notMem_outer C H _⟩
  rw [himage, ncard_image_of_injective _ hinj, ncard_eq_toFinset_card', toFinset_ofPred,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool, ← hiff, ← hiff, add_comm]
  rfl

variable (hp : IsPolygonal γ w b ρ)
  (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
include hp hhalf

omit ha hR in
include h in
/-- An unmarked region has four darts, those of a bigon counted twice. -/
theorem ncard_region : {d | dartRegion G.isTransverse d = R}.ncard +
    (bigonDarts G.toSquareMap ∩ {d | dartRegion G.isTransverse d = R}).ncard = 4 := by
  set M := G.toSquareMap
  obtain ⟨x, hx⟩ := G.exists_dartRegion_eq_of_isDisc (hp R hun) (h.times_nonempty G)
  have hcomm := sA_sB_eq_of_half_le_two M (hhalf x fun ⟨l, hl⟩ => hun l (hx ▸ hl))
  refine ncard_add_ncard_bigonDarts M hcomm (ext fun y => ⟨fun hy => ?_, ?_⟩)
  · refine ((G.sameFace_of_isDisc (hx.symm ▸ hp R hun) (hy.trans hx.symm)).mem_iff
      (T := {x, M.sA x, M.sB x, M.sA (M.sB x)}) fun c z hz => ?_).1 (.inl rfl)
    cases c
    · show M.sB z ∈ ({x, M.sA x, M.sB x, M.sA (M.sB x)} : Set M.Dart)
      rcases hz with rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr hcomm.symm))
      · exact .inl (M.sB_sB x)
      · exact .inr (.inl (by rw [hcomm, M.sB_sB]))
    · show M.sA z ∈ ({x, M.sA x, M.sB x, M.sA (M.sB x)} : Set M.Dart)
      rcases hz with rfl | rfl | rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inl (M.sA_sA x)
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inr (.inl (M.sA_sA _)))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [hx, (CurveFrame.dartRegion_edgeStep _ _).trans hx,
      (CurveFrame.dartRegion_edgeStep _ _).trans hx,
      (CurveFrame.dartRegion_edgeStep _ _).trans ((CurveFrame.dartRegion_edgeStep _ _).trans hx)]

/-- **The Euler measure of a region** without base points: a quarter of its darts if it is a bigon,
else zero. -/
theorem four_mul_regionMeasure :
    4 * FloerTheory.BorderedNice.regionMeasure h.isFreeSystem.bordered (connectedComponentIn
        (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a) =
      (bigonDarts G.toSquareMap ∩ {d | dartRegion G.isTransverse d = R}).ncard := by
  classical
  have hfin : Finite (stageSystem γ b (stageBase C H ρ w)).Dart := G.toSquareMap.finite
  have hsource : connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ⊆ h.side.source :=
    fun y hy => h.ne_puncture (connectedComponentIn_subset _ _ hy)
  have himage : h.side '' connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a =
        (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (h.mem_component_iff ha hR (hsource hy)).1 hy
    · have hzo : z ∈ h.side.target := regionSet_subset_outer h.isFreeSystem.isCapSystem hR
        (h.side.map_source (h.ne_puncture ha)) hz
      exact ⟨h.side.symm z, (h.mem_component_iff ha hR (h.side.map_target hzo)).2
        (by rwa [h.side.right_inv hzo]), h.side.right_inv hzo⟩
  have hdisc : Nonempty (connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ≃ₜ
        ball (0 : ℂ) 1) :=
    ⟨(h.side.homeomorphOfImageSubsetSource hsource himage).trans ((hp R hun).some.trans
      ((Homeomorph.unitBall.symm.trans
        Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans Homeomorph.unitBall))⟩
  have hsplit : {d | dartRegion G.isTransverse d = R}.ncard =
      {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∈ outer C H}.ncard +
      {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
        dartRegion G.isTransverse d = R ∧ (d.1 : Capped C H) ∉ outer C H}.ncard := by
    rw [← ncard_union_eq (Set.disjoint_left.2 fun d hd hd' => hd'.2 hd.2)]
    refine congrArg ncard (ext fun d => ?_)
    simp only [mem_union, mem_ofPred_eq, ← and_or_left, em, and_true]
  have h4 := h.ncard_region G hun hp hhalf
  rw [hsplit, ← h.cornerCount_component G ha hR, ← h.card_sectors G ha hR hun] at h4
  have h4' := congrArg (Nat.cast : ℕ → ℚ) h4
  push_cast at h4'
  rw [FloerTheory.BorderedNice.regionMeasure,
    FloerAnalysis.Cells.eulerCharacteristic_of_homeomorph_ball hdisc]
  push_cast
  linarith

end

section

variable {f : h.isFreeSystem.bordered.Surface → ℤ}
  (hf : ∀ a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
    ∀ b' ∈ connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a, f b' = f a)
  (hbase : ∀ a ∈ h.isFreeSystem.bordered.baseRay, f a = 0) (hp : IsPolygonal γ w b ρ)
  (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
include hf hbase hp hhalf

/-- **The Euler measure** of a function on the regions that vanishes at the basepoint. -/
theorem four_mul_eulerMeasure : 4 * h.isFreeSystem.bordered.eulerMeasure f =
    (dartSum (bigonDarts G.toSquareMap) (h.dartValue G f) : ℤ) := by
  classical
  have hfin : Finite (stageSystem γ b (stageBase C H ρ w)).Dart := G.toSquareMap.finite
  let z : (stageSystem γ b (stageBase C H ρ w)).Dart → Capped C H := fun d =>
    (dartChart G.isTransverse d.1).chart.symm (quadrant d.2)
  have hz : ∀ d, z d ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
      (dartRegion G.isTransverse d) := fun d => mem_regionSet.2 ⟨_, rfl⟩
  have hs : {d : (stageSystem γ b (stageBase C H ρ w)).Dart |
      d ∈ bigonDarts G.toSquareMap ∧ z d ∈ outer C H}.Finite := Set.toFinite _
  have hsum := Strips.Adjunction.sum_regions hf hs.toFinset (fun d => h.side.symm (z d))
    (fun _ => 1) fun d hd => h.side_symm_notMem (regionSet_subset_complement _ (hz d))
      (hs.mem_toFinset.1 hd).2
  have hval : ∑ d ∈ hs.toFinset, 1 * f (h.side.symm (z d)) =
      dartSum (bigonDarts G.toSquareMap) (h.dartValue G f) := by
    rw [dartSum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) fun d hd => ?_
    · exact (Set.Finite.mem_toFinset _).2 (hs.mem_toFinset.1 hd).1
    · obtain ⟨hd, hd'⟩ := Finset.mem_sdiff.1 hd
      exact if_neg fun ho => hd' (hs.mem_toFinset.2 ⟨(Set.Finite.mem_toFinset _).1 hd, ho⟩)
    · rw [one_mul]
      exact (if_pos (hs.mem_toFinset.1 hd).2).symm
  rw [← hval, ← hsum, FloerTheory.BorderedNice.eulerMeasure_eq_sum hf, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Set.Finite.mem_toFinset] at hR
  obtain ⟨a, ha, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component hR
  have hne : (connectedComponentIn
    (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a).Nonempty :=
      ⟨a, mem_connectedComponentIn ha⟩
  rw [show FloerAnalysis.regionValue f _ = f a from
    (dif_pos hne).trans (hf a ha _ hne.some_mem)]
  by_cases h0 : f a = 0
  · rw [h0, Int.cast_zero, zero_mul, mul_zero, zero_mul, Int.cast_zero]
  have hac := (h.side_mem_complement_iff (h.ne_puncture ha)).2 ha
  have haR : h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
    (ConnectedComponents.mk ⟨_, hac⟩) := mem_regionSet.2 ⟨hac, rfl⟩
  have hun : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet
      (ConnectedComponents.mk ⟨_, hac⟩) := fun l hl => h0 (by
    rw [← h.sideValue_side f (h.ne_puncture ha), h.sideValue_eq hf haR hl,
      h.sideValue_stageBase hf hbase])
  rw [mul_left_comm, h.four_mul_regionMeasure G ha haR hun hp hhalf, Int.cast_mul,
    Finset.sum_const, nsmul_one, Int.cast_natCast, ncard_eq_toFinset_card _ (toFinite _)]
  congr 3
  ext d
  have hmem : ∀ ho : z d ∈ outer C H, h.side.symm (z d) ∈ connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ↔
        dartRegion G.isTransverse d = ConnectedComponents.mk ⟨_, hac⟩ := fun ho => by
    rw [h.mem_component_iff ha haR (h.side.map_target ho), h.side.right_inv ho]
    exact ⟨fun hd => eq_of_mem_regionSet (hz d) hd, fun hd => hd ▸ hz d⟩
  rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hd, hdR⟩
    have ho : z d ∈ outer C H := regionSet_subset_outer h.isFreeSystem.isCapSystem haR
      (h.side.map_source (h.ne_puncture ha)) (hdR ▸ hz d)
    exact ⟨⟨hd, ho⟩, (hmem ho).2 hdR⟩
  · rintro ⟨⟨hd, ho⟩, hdR⟩
    exact ⟨hd, (hmem ho).1 hdR⟩

include hf in
omit hbase hp hhalf in
/-- The point measures at a generator, from the darts at its points. -/
theorem four_mul_pointMeasure (x : h.isFreeSystem.bordered.Generator) :
    4 * ∑ᶠ a ∈ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => h.isFreeSystem.bordered.alphaSet)
        (fun _ : Fin 1 => h.isFreeSystem.bordered.betaSet) f a =
      (dartSum (M := G.toSquareMap) (h.dartsAt x.1) (h.dartValue G f) : ℤ) := by
  classical
  have hfin : Finite (stageSystem γ b (stageBase C H ρ w)).Dart := G.toSquareMap.finite
  have hx : x.1.Finite := (BorderedFloer.finite_crossings (H := h.isFreeSystem.bordered)).subset
    fun q hq => ⟨(x.2.1 hq).1.1, (x.2.1 hq).2⟩
  have hd : (h.dartsAt x.1).Finite := Set.toFinite _
  have hsum : dartSum (M := G.toSquareMap) (h.dartsAt x.1) (h.dartValue G f) =
      ∑ d ∈ hd.toFinset, h.dartValue G f d := finsum_mem_eq_finite_toFinset_sum _ hd
  rw [finsum_mem_eq_finite_toFinset_sum _ hx, hsum,
    ← Finset.sum_fiberwise_of_maps_to (t := hx.toFinset) (g := fun d => h.side.symm d.1)
      fun d hdx => hx.mem_toFinset.2 (hd.mem_toFinset.1 hdx).2, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hne, hqc⟩ := h.side_mem_crossings (q := q)
    ⟨(x.2.1 (hx.mem_toFinset.1 hq)).1.1, (x.2.1 (hx.mem_toFinset.1 hq)).2⟩
  have hback : h.side.symm (h.side q) = q := h.side.left_inv hne
  obtain ⟨Ψ, hΨ, hax, hv⟩ := h.exists_quarters G hf ⟨_, hqc⟩ (h.side.map_source hne)
  have hc := FloerAnalysis.CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source
    hΨ.map_self hax
  rw [EmbeddedDomain.pointMeasureAt_eq _ hf (hback ▸ hc)
    (q := FloerAnalysis.quadrantPoint (FloerAnalysis.CornerChart.onUniv Ψ))
    fun j => ⟨_, FloerAnalysis.CornerChart.middle_mem_sector j, rfl⟩,
    mul_div_cancel₀ _ (by norm_num : (4 : ℚ) ≠ 0)]
  congr 1
  refine (Finset.sum_congr rfl fun j _ => hv j).trans ?_
  refine Finset.sum_nbij (fun j => (⟨_, hqc⟩, j)) (fun j _ => ?_)
    (fun j _ j' _ e => congrArg Prod.snd e) (fun d hdq => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨hd.mem_toFinset.2 ⟨h.side.map_source hne,
      hback.symm ▸ hx.mem_toFinset.1 hq⟩, hback⟩
  · obtain ⟨hdx, rfl⟩ := Finset.mem_filter.1 hdq
    exact ⟨d.2, Finset.mem_coe.2 (Finset.mem_univ _), Prod.ext
      (Subtype.ext (h.side.right_inv (hd.mem_toFinset.1 hdx).1)) rfl⟩

/-- **The index on the map**: four times the index of a domain without chords is its weight. -/
theorem four_mul_embeddedIndex (x y : h.isFreeSystem.bordered.Generator) :
    4 * h.isFreeSystem.bordered.embeddedIndex x y f [] =
      (weight (M := G.toSquareMap) (h.dartsAt x.1) (h.dartsAt y.1) (h.dartValue G f) : ℤ) := by
  rw [FloerTheory.BorderedPairing.embeddedIndex_nil, mul_add, mul_add,
    h.four_mul_eulerMeasure G hf hbase hp hhalf, h.four_mul_pointMeasure G hf,
    h.four_mul_pointMeasure G hf, weight, Int.cast_add, Int.cast_add]

end

end IsBased

end FurtherProofs.BorderedNice
