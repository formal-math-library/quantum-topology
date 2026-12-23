/-
The algorithm on the maps of based stages.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.DartClosure
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.FingerAlgorithm
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Moves

/-!
# The algorithm on the maps of based stages

In the map of a polygonal based stage every face is reached from a marked one crossing free
circles only, or lower circles only, and each side of a circle of the cap meets a marked face.  So
fingers of the free circles lead to a stage whose unmarked faces are bigons and squares.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_marked_side`,
  `FurtherProofs.BorderedNice.IsBased.isCovered_swap`,
  `FurtherProofs.BorderedNice.IsBased.isCoveredAcross`: what the algorithm needs.
* `FurtherProofs.BorderedNice.IsBased.exists_half_le_two`: the algorithm.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.SquareMap
open Sutured.Nice (LineMap IsWorst EndsOutside HasFinger Improvement BetaFinger swapMap
  exists_finger_or_band exists_slide exists_outside hasFinger_of_middle sameFace_swapMap)

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b : Fin H.genus → Circle → Capped C H}

/-- The start of the segment is the first point of the collar. -/
theorem segPoint_half : segPoint C H (1 / 2) = collar C H 1 := by
  simp [collar, halfCircle, segPoint]

/-- Within the radius `1/2` the direction of the basepoint is on the side of the cap. -/
theorem segPoint_mem_capSide {t : ℝ} (ht : t ∈ Ioo (1 / 16 : ℝ) (1 / 2)) :
    segPoint C H t ∈ capSide C H := by
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have hlt : ‖(t : ℂ)‖ < 1 := by linarith [ht.2]
  have hsrc : H.endChart.symm (t : ℂ) ∈ (right C H).source := by
    rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 hlt), hn]
    exact ht.1
  rintro (ho | ⟨u, hu⟩)
  · exact (right_mem_outer_iff C H hsrc).1 ho
      ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans ht.2.le), rfl⟩
  · have he := (right C H).injOn (mem_piece' C H (halfCircle_spec H u).2.2) hsrc hu
    have h2 := congrArg H.endChart he
    rw [(halfCircle_spec H u).2.1, H.endChart.right_inv (mem_endChart_target H hlt)] at h2
    have := norm_half u
    rw [h2, hn] at this
    linarith [ht.2]

variable (h : IsBased γ w b₀ b ρ)

include h in
/-- Being on a circle of the cap is constant along an upper circle. -/
theorem IsBased.mem_cap_iff {i : Fin (curveCount C H)} {p q : Capped C H}
    (hp : p ∈ (stageSystem γ b (stageBase C H ρ w)).beta i)
    (hq : q ∈ (stageSystem γ b (stageBase C H ρ w)).beta i) :
    p ∈ ⋃ l, range (γ l) ↔ q ∈ ⋃ l, range (γ l) := by
  suffices key : ∀ {p q}, p ∈ range (upperFamily γ b i) → q ∈ range (upperFamily γ b i) →
      p ∈ ⋃ l, range (γ l) → q ∈ ⋃ l, range (γ l) from ⟨key hp hq, key hq hp⟩
  intro p q hp hq hc
  simp only [upperFamily] at hp hq
  rcases hx : upperIndex C H i with x | j <;> rw [hx] at hp hq
  · exact mem_iUnion.2 ⟨x, hq⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hc
    exact absurd hp (Set.disjoint_left.1 (h.isFreeSystem.disjoint_cap l j) hl)

variable (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)

include h in
/-- The complement of the curves is dense. -/
theorem IsBased.closure_complement_eq :
    closure (stageSystem γ b (stageBase C H ρ w)).complement = univ :=
  closure_complement (fun i => ⟨_, (lowerFamily_isSmoothEmbedding i).isEmbedding, rfl⟩)
    fun i => ⟨_, (h.isFreeSystem.upperFamily_isSmoothEmbedding i).isEmbedding, rfl⟩

include h in
/-- A region on the side of the cap has a base point. -/
theorem IsBased.exists_base_mem_cap {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    {z : Capped C H} (hz : z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R)
    (hzo : z ∉ outer C H) :
    ∃ l, stageBase C H ρ w l ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
  by_contra hR
  exact hzo (h.regionSet_subset_workSet (not_exists.1 hR) hz).1

include h in
/-- Every point of the closure of the side of the cap is in the closure of a region there. -/
theorem IsBased.exists_capRegion {p : Capped C H} (hp : p ∈ closure (capSide C H)) :
    ∃ R : (stageSystem γ b (stageBase C H ρ w)).Region,
      p ∈ closure ((stageSystem γ b (stageBase C H ρ w)).regionSet R) ∧
        ∃ z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R, z ∉ outer C H := by
  have := h.isFreeSystem.finite_region h.isCrossed (stageBase C H ρ w)
  set X : Set (stageSystem γ b (stageBase C H ρ w)).Region :=
    {R | ∃ z ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R, z ∉ outer C H}
  have hsub : capSide C H ∩ (stageSystem γ b (stageBase C H ρ w)).complement ⊆
      ⋃ R ∈ X, (stageSystem γ b (stageBase C H ρ w)).regionSet R := fun z hz =>
    mem_iUnion₂.2 ⟨ConnectedComponents.mk ⟨z, hz.2⟩,
      ⟨z, mem_regionSet.2 ⟨hz.2, rfl⟩, fun ho => hz.1 (.inl ho)⟩, mem_regionSet.2 ⟨hz.2, rfl⟩⟩
  have hcl : p ∈ closure (⋃ R ∈ X, (stageSystem γ b (stageBase C H ρ w)).regionSet R) := by
    refine closure_mono hsub (closure_minimal (fun z hz => ?_) isClosed_closure hp)
    exact (isOpen_capSide C H).inter_closure ⟨hz, h.closure_complement_eq.symm ▸ mem_univ z⟩
  rw [(toFinite X).closure_biUnion] at hcl
  obtain ⟨R, hR, hpR⟩ := mem_iUnion₂.1 hcl
  exact ⟨R, hpR, hR⟩

include h in
/-- Each side of a circle of the cap meets a marked face. -/
theorem IsBased.exists_marked_side (x : (stageSystem γ b (stageBase C H ρ w)).Dart)
    (hx : (x.1 : Capped C H) ∈ ⋃ l, range (γ l)) :
    ∃ y ∈ G.toSquareMap.side x, G.toSquareMap.marked y := by
  by_cases hxc : (x.1 : Capped C H) ∈ capSide C H
  · obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 (mem_closure_regionSet_dartRegion G.isTransverse x) _
      (isOpen_capSide C H) hxc
    exact ⟨x, G.mem_side_toSquareMap_iff.2 rfl, h.exists_base_mem_cap hzR fun ho => hz (.inl ho)⟩
  obtain ⟨i, t₀, σ, v, hd⟩ := G.exists_dartAt false x
  have hci : collar C H 1 ∈ (stageSystem γ b (stageBase C H ρ w)).beta i := by
    have hxi : (x.1 : Capped C H) ∈ range (upperFamily γ b i) := hd.1 ▸ G.core_mem_circle false i t₀
    show collar C H 1 ∈ range (upperFamily γ b i)
    simp only [upperFamily] at hxi ⊢
    obtain ⟨l₀, hl₀, hl⟩ := h.isFreeSystem.isCapSystem.exists_collar
    rcases hidx : upperIndex C H i with l | j <;> rw [hidx] at hxi
    · obtain rfl : l = l₀ := by
        by_contra hne
        obtain ⟨t, ht⟩ := hxi
        exact hxc (ht ▸ hl l hne t)
      exact hl₀ ▸ mem_range_self _
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      exact absurd hxi (Set.disjoint_left.1 (h.isFreeSystem.disjoint_cap l j) hl)
  obtain ⟨u, hu'⟩ := (G.range_core false i).symm.subset hci
  have hu : u ∉ G.times false i := fun ht => by
    have ht' : G.core false i u ∈ (stageSystem γ b (stageBase C H ρ w)).alphaUnion := ht.1
    rw [show G.core false i u = collar C H 1 from hu', ← segPoint_half,
      alphaUnion_stageSystem] at ht'
    exact segPoint_notMem_lower C H ⟨le_rfl, by norm_num⟩ ht'
  obtain ⟨d, hed⟩ := G.exists_onEdge hu (h.times_nonempty G false i) v
  refine ⟨d, G.mem_side_toSquareMap_iff.2 (hed.sideOf_eq.trans hd.sideOf_eq.symm), ?_⟩
  by_contra hm
  set R := dartRegion G.isTransverse d
  have hbase : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R :=
    fun l hl => hm ⟨l, hl⟩
  obtain ⟨R₀, hR₀, -⟩ := Sutured.Nice.exists_regionSet_eq (h.stageBase_mem 0)
  have hseg : collar C H 1 ∈ closure ((stageSystem γ b (stageBase C H ρ w)).regionSet R₀) := by
    rw [← segPoint_half]
    refine closure_mono (subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
      ((continuousOn_segPoint C H h.radius_mem.2).mono Ioc_subset_Icc_self))
      (h.segment_subset_complement _) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hR₀) ?_
    refine ((continuousOn_segPoint C H h.radius_mem.2) _ ⟨le_rfl, h.radius_mem.1.le⟩).mono
      Ioc_subset_Icc_self |>.mem_closure_image ?_
    rw [closure_Ioc h.radius_mem.1.ne]
    exact ⟨le_rfl, h.radius_mem.1.le⟩
  have hcl : collar C H 1 ∈ closure (capSide C H) := by
    rw [← segPoint_half]
    have hc : ContinuousWithinAt (segPoint C H) (Ioo (1 / 16) (1 / 2)) (1 / 2) := by
      refine ContinuousAt.continuousWithinAt ?_
      have hn : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_real]; norm_num
      refine ContinuousAt.comp (g := right C H)
        (f := fun s : ℝ => H.endChart.symm (s : ℂ)) ((right C H).continuousAt ?_)
        ((H.endChart.continuousAt_symm (mem_endChart_target H hn)).comp
          (f := fun s : ℝ => (s : ℂ))
          Complex.continuous_ofReal.continuousAt)
      rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 hn), Complex.norm_real]
      norm_num
    refine closure_mono (?_ : segPoint C H '' Ioo (1 / 16) (1 / 2) ⊆ capSide C H)
      (hc.mem_closure_image ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact segPoint_mem_capSide hs
    rw [closure_Ioo (by norm_num)]
    constructor <;> norm_num
  obtain ⟨Rc, hcap, z, hz, hzo⟩ := h.exists_capRegion hcl
  obtain ⟨l, hl⟩ := h.exists_base_mem_cap hz hzo
  obtain ⟨v₀, hv₀⟩ := G.exists_sideMem_of_mem_closure hu (hu'.symm ▸ hseg)
  obtain ⟨v₁, hv₁⟩ := G.exists_sideMem_of_mem_closure hu (hu'.symm ▸ hcap)
  have h0 : v₀ = !v := Bool.eq_not.2 fun e =>
    hbase 0 ((show R = R₀ from G.sideMem_unique hed.dartRegion (e ▸ hv₀)) ▸ hR₀)
  have h1 : v₁ = !v := Bool.eq_not.2 fun e =>
    hbase l ((show R = Rc from G.sideMem_unique hed.dartRegion (e ▸ hv₁)) ▸ hl)
  obtain rfl := G.sideMem_unique (h0 ▸ hv₀) (h1 ▸ hv₁)
  exact hzo (regionSet_subset_outer h.isFreeSystem.isCapSystem hR₀ h.segPoint_mem_outer hz)

include h in
/-- If the regions without base points are discs, a set of darts closed along edges and across
free circles holds a based dart. -/
theorem IsBased.exists_based_dart_free (hp : IsPolygonal γ w b ρ)
    (X : Set (stageSystem γ b (stageBase C H ρ w)).Dart) (hX : X.Nonempty)
    (hstep : ∀ a, ∀ d ∈ X, G.edgeStep a d ∈ X)
    (hflip : ∀ d ∈ X, (d.1 : Capped C H) ∉ ⋃ l, range (γ l) →
      (stageSystem γ b (stageBase C H ρ w)).flipDart false d ∈ X) :
    ∃ d ∈ X, G.toSquareMap.marked d := by
  set A : Set (Capped C H) := circleSet (lowerCircle C H) ∪ ⋃ l, range (γ l) with hA
  have := h.isFreeSystem.finite_region h.isCrossed (stageBase C H ρ w)
  by_contra hcon
  have hcon' : ∀ d ∈ X, ∀ l, stageBase C H ρ w l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d) :=
    fun d hd l hl => hcon ⟨d, hd, l, hl⟩
  have hAc : (stageSystem γ b (stageBase C H ρ w)).complement ⊆ Aᶜ := fun z hz => by
    rintro (hl | hc)
    · exact hz (.inl ((alphaUnion_stageSystem _).symm ▸ hl))
    · exact hz (.inr ((betaUnion_stageSystem _).symm ▸ .inl hc))
  have hpart : ∀ z ∉ A, ∃ l, stageBase C H ρ w l ∈ connectedComponentIn Aᶜ z := by
    intro z hz
    rw [mem_union, not_or] at hz
    by_cases ho : z ∈ outer C H
    · refine ⟨0, (isPreconnected_outer_diff C H).subset_connectedComponentIn ⟨ho, hz.1⟩ ?_
        (segPoint_mem C H h.radius_mem)⟩
      rintro y ⟨hy, hyl⟩ (hl | hc)
      exacts [hyl hl, Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hc hy]
    · obtain ⟨l, hl⟩ := h.isCapBase.exists_mem z ⟨fun hc => hc.elim ho fun hc =>
        hz.2 (h.isFreeSystem.isCapSystem.range_collar_subset hc), fun hA => hA.elim hz.1 hz.2⟩
      exact ⟨l.succ, connectedComponentIn_mono _ (fun y hy => hy.2) hl⟩
  obtain ⟨R, ⟨d, hd, rfl⟩, l, hl⟩ := exists_base_mem_of_closed h.closure_complement_eq hAc
    h.stageBase_mem hpart (dartRegion G.isTransverse '' X) (hX.image _) (by
      rintro _ ⟨d, hd, rfl⟩ R' ⟨y, ⟨hy, hy'⟩, hya⟩
      by_cases hyc : y ∈ (stageSystem γ b (stageBase C H ρ w)).complement
      · exact ⟨d, hd, eq_of_mem_regionSet (G.mem_regionSet_of_mem_closure hyc hy)
          (G.mem_regionSet_of_mem_closure hyc hy')⟩
      obtain ⟨i, u, rfl⟩ := G.exists_core_eq (a := false) <| by
        refine (not_not.1 hyc).resolve_left fun hl => hya (.inl ?_)
        exact (alphaUnion_stageSystem (stageBase C H ρ w)).subset hl
      have hu : u ∉ G.times false i := fun ht =>
        hya (.inl ((alphaUnion_stageSystem (stageBase C H ρ w)).subset ht.1))
      obtain ⟨v, hv⟩ := G.exists_sideMem_of_mem_closure hu hy
      obtain ⟨v', hv'⟩ := G.exists_sideMem_of_mem_closure hu hy'
      obtain ⟨d', hd', hface⟩ := G.exists_sameFace_onEdge (hp _ (hcon' d hd)) hu hv
      have hd'X : d' ∈ X := (hface.mem_iff hstep).1 hd
      by_cases hvv : v' = v
      · exact ⟨d, hd, G.sideMem_unique hv (hvv ▸ hv')⟩
      · obtain rfl : v' = !v := Bool.eq_not.2 hvv
        refine ⟨_, hflip d' hd'X fun hc => hya (.inr ?_),
          G.sideMem_unique hd'.flip_side.dartRegion hv'⟩
        obtain ⟨-, x, σ, -, -, hx⟩ := hd'
        exact (h.mem_cap_iff (hx.1 ▸ G.core_mem_circle false i x)
          (G.core_mem_circle false i u)).1 hc)
  exact hcon' d hd l hl

include h in
/-- Each part off the upper circles has a base point. -/
theorem IsBased.exists_base_free {z : Capped C H}
    (hz : z ∉ (stageSystem γ b (stageBase C H ρ w)).betaUnion) :
    ∃ l, stageBase C H ρ w l ∈
      connectedComponentIn (stageSystem γ b (stageBase C H ρ w)).betaUnionᶜ z := by
  by_cases ho : z ∈ outer C H
  · refine ⟨0, h.isFreeSystem.isPreconnected.subset_connectedComponentIn ⟨ho, fun hb => ?_⟩ ?_
      ⟨h.segPoint_mem_outer, fun hb => ?_⟩⟩
    · exact hz ((betaUnion_stageSystem _).symm ▸ .inr hb)
    · rintro y ⟨hy, hyb⟩ hy'
      rw [betaUnion_stageSystem] at hy'
      exact hy'.elim (fun hc => Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hc hy)
        hyb
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      exact Set.disjoint_left.1 (h.disjoint_segment j) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hj
  · have : LocallyConnectedSpace (Capped C H) := ChartedSpace.locallyConnectedSpace ℂ _
    have hopen : IsOpen (connectedComponentIn (capSide C H \ ⋃ l, range (γ l)) z) :=
      ((isOpen_capSide C H).sdiff (isCompact_iUnion fun l => isCompact_range
        (h.isFreeSystem.isCapSystem.isSmoothEmbedding l).isEmbedding.continuous).isClosed)
        |>.connectedComponentIn
    have hzc : z ∈ capSide C H \ ⋃ l, range (γ l) := by
      have hzg : z ∉ ⋃ l, range (γ l) := fun hc => hz ((betaUnion_stageSystem _).symm ▸ .inl hc)
      exact ⟨fun hc => hc.elim ho fun hc =>
        hzg (h.isFreeSystem.isCapSystem.range_collar_subset hc), hzg⟩
    obtain ⟨y, hyz, hy⟩ := mem_closure_iff.1 (h.closure_complement_eq.symm ▸ mem_univ z) _ hopen
      (mem_connectedComponentIn hzc)
    have hsub := connectedComponentIn_subset _ _ hyz
    have hyc : y ∈ capCell γ := (h.isFreeSystem.capSide_inter_complement _).subset ⟨hsub.1, hy⟩
    obtain ⟨l, hl⟩ := h.isCapBase.exists_mem y hyc
    refine ⟨l.succ, ?_⟩
    have hle : ∀ x ∈ capSide C H \ ⋃ l, range (γ l),
        x ∈ (stageSystem γ b (stageBase C H ρ w)).betaUnionᶜ := fun x hx hb => by
      rw [betaUnion_stageSystem] at hb
      refine hb.elim hx.2 fun hb => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      exact Set.disjoint_left.1 (h.isFreeSystem.disjoint_capSide j) hx.1 hj
    rw [connectedComponentIn_eq (connectedComponentIn_mono z hle hyz)]
    exact connectedComponentIn_mono y (fun x hx => hle x ⟨hx.1, fun hc => hx.2 (.inr hc)⟩) hl

include h in
/-- The map is covered across the lower circles alone. -/
theorem IsBased.isCovered_swap (hp : IsPolygonal γ w b ρ) : (swapMap G.toSquareMap).IsCovered := by
  by_contra hn
  obtain ⟨x, hx⟩ := not_forall.1 hn
  set X : Set (stageSystem γ b (stageBase C H ρ w)).Dart :=
    {d | ¬ ∃ k, (swapMap G.toSquareMap).Reach k d}
  have := h.isFreeSystem.finite_region h.isCrossed (stageBase C H ρ w)
  obtain ⟨d, hd, hm⟩ := G.exists_based_dart false h.closure_complement_eq hp h.stageBase_mem
    (fun z hz => h.exists_base_free hz) X ⟨x, hx⟩
    (fun a d hd ⟨k, hk⟩ => hd ⟨k, hk.face <| by
      cases a
      exacts [.inl (G.involutive_edgeStep false d).symm, .inr (G.involutive_edgeStep true d).symm]⟩)
    fun d hd ⟨k, hk⟩ => hd ⟨k + 1, by
      have h1 := hk.cross
      rwa [show (swapMap G.toSquareMap).fB
          ((stageSystem γ b (stageBase C H ρ w)).flipDart (!false) d) = d
        from G.toSquareMap.fA_fA d] at h1⟩
  exact hd ⟨0, .marked hm⟩

include h in
/-- The map is covered across the free circles alone. -/
theorem IsBased.isCoveredAcross (hp : IsPolygonal γ w b ρ) : (lineMap G).IsCoveredAcross := by
  by_contra hn
  obtain ⟨x, hx⟩ := not_forall.1 hn
  set X : Set (stageSystem γ b (stageBase C H ρ w)).Dart := {d | ¬ ∃ k, (lineMap G).ReachAcross k d}
  have hface : ∀ a, ∀ d, G.toSquareMap.SameFace (G.edgeStep a d) d := fun a d =>
    Relation.ReflTransGen.single <| by
      cases a
      exacts [.inr (G.involutive_edgeStep false d).symm, .inl (G.involutive_edgeStep true d).symm]
  obtain ⟨d, hd, hm⟩ := h.exists_based_dart_free G hp X ⟨x, hx⟩
    (fun a d hd ⟨k, hk⟩ => hd ⟨k, hk.face (hface a d)⟩)
    fun d hd hc ⟨k, hk⟩ => hd ⟨k + 1, by
      have h1 := hk.crossB (L := lineMap G) hc
      rwa [show (lineMap G).toMap.fB
          ((stageSystem γ b (stageBase C H ρ w)).flipDart false d) = d
        from G.toSquareMap.fB_fB d] at h1⟩
  exact hd ⟨0, .marked hm⟩

/-- What the algorithm needs holds for the maps of polygonal based stages. -/
theorem isFingerClass_isModelled : IsFingerClass (IsModelled γ w b₀ ρ) where
  poke hL _ _ h hs free := hL.poke h hs free
  isCoveredAcross := fun ⟨_, h, hp, G, ⟨g⟩⟩ => g.isCoveredAcross (h.isCoveredAcross G hp)
  isCovered_swap := fun ⟨_, h, hp, G, ⟨g⟩⟩ => g.swap.isCovered (h.isCovered_swap G hp)
  fixedA := fun ⟨_, _, _, _, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    exact (g.fixedA d).2 trivial
  fixedB_fB := fun ⟨_, _, _, _, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    rw [g.fB, g.fixedB, g.fixedB]
    exact Iff.rfl
  fixedB_sB := fun ⟨_, h, _, G, ⟨g⟩⟩ x => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    rw [g.sB, g.fixedB, g.fixedB]
    obtain ⟨i, hi, hi'⟩ := FarFloer.Sutured.exists_circle_edgeStep G false d
    exact h.mem_cap_iff hi' hi
  side := fun ⟨_, h, _, G, ⟨g⟩⟩ x hx => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
    obtain ⟨y, hy, hm⟩ := g.marked_side (h.exists_marked_side G d ((g.fixedB d).1 hx))
    exact ⟨y, hy, .inl hm⟩

/-- **The algorithm.**  Fingers lead to a polygonal based stage with only bigons and squares off the
marked faces of its map. -/
theorem IsBased.exists_half_le_two {b : Fin H.genus → Circle → Capped C H}
    (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ) :
    ∃ b', IsBased γ w b₀ b' ρ ∧ IsPolygonal γ w b' ρ ∧
      ∃ G : (stageSystem γ b' (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
        ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2 := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase C H ρ w)
  obtain ⟨L, ⟨b', h', hp', G', ⟨g⟩⟩, hL⟩ := BorderedNice.exists_half_le_two
    (isFingerClass_isModelled (γ := γ) (w := w) (b₀ := b₀) (ρ := ρ)) (L := lineMap G)
      ⟨b, h, hp, G, ⟨LineMap.Iso.refl _⟩⟩
  exact ⟨b', h', hp', G', fun x hx =>
    (g.half_eq x).symm.trans_le (hL (g.toEquiv x) (mt (g.marked x).1 hx))⟩

end FurtherProofs.BorderedNice
