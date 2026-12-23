/-
The algorithm on the maps of based stages.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Algorithm
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Moves

/-!
# The algorithm on the maps of based stages

In the map of a polygonal based stage every face is reached from a marked one crossing free
circles only, or lower circles only, and each side of the collar meets a marked face.  So fingers
and slides of the free circles lead to a stage whose unmarked faces are bigons and squares.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsBased.exists_marked_side`,
  `FloerTheory.BorderedUniqueness.Nice.IsBased.isCovered_swap`,
  `FloerTheory.BorderedUniqueness.Nice.IsBased.isCoveredAcross`: what the algorithm needs.
* `FloerTheory.BorderedUniqueness.Nice.IsBased.exists_half_le_two`: the algorithm.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.SquareMap
open Sutured.Nice (LineMap IsWorst EndsOutside HasFinger Improvement BetaFinger swapMap
  exists_finger_or_band exists_slide exists_outside hasFinger_of_middle sameFace_swapMap)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {Θ : C(outer H, T)} {ρ : ℝ} {b : Fin H.genus → Circle → Capped H}

/-- The start of the segment is the first point of the collar. -/
theorem segPoint_half : segPoint H (1 / 2) = collar H 1 := by
  simp [collar, halfCircle, segPoint]

/-- Within the radius `1/2` the direction of the basepoint is on the side of the cap. -/
theorem segPoint_mem_capSide {t : ℝ} (ht : t ∈ Ioo (1 / 16 : ℝ) (1 / 2)) :
    segPoint H t ∈ capSide H := by
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have hlt : ‖(t : ℂ)‖ < 1 := by linarith [ht.2]
  have hsrc : H.endChart.symm (t : ℂ) ∈ (right cap H).source := by
    rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 hlt), hn]
    exact ht.1
  rintro (ho | ⟨u, hu⟩)
  · exact (right_mem_outer_iff H hsrc).1 ho
      ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans ht.2.le), rfl⟩
  · have he := (right cap H).injOn (mem_piece' cap H (halfCircle_spec H u).2.2) hsrc hu
    have h2 := congrArg H.endChart he
    rw [(halfCircle_spec H u).2.1, H.endChart.right_inv (mem_endChart_target H hlt)] at h2
    have := norm_half u
    rw [h2, hn] at this
    linarith [ht.2]

variable (h : IsBased b Θ ρ)

include h in
/-- Being on the collar is constant along an upper circle. -/
theorem IsBased.mem_collar_iff {i : Fin (curveCount H)} {p q : Capped H}
    (hp : p ∈ (stageSystem b (stageBase H ρ)).beta i)
    (hq : q ∈ (stageSystem b (stageBase H ρ)).beta i) :
    p ∈ range (collar H) ↔ q ∈ range (collar H) := by
  suffices key : ∀ {p q}, p ∈ range (upperFamily b i) → q ∈ range (upperFamily b i) →
      p ∈ range (collar H) → q ∈ range (collar H) from ⟨key hp hq, key hq hp⟩
  intro p q hp hq hc
  simp only [upperFamily] at hp hq
  rcases hx : upperIndex cap H i with x | j <;> rw [hx] at hp hq
  · exact hq
  · exact absurd hp (Set.disjoint_left.1 (h.isFreeSystem.disjoint_collar j) hc)

variable (G : (stageSystem b (stageBase H ρ)).CurveFrame (cappedFrame H).orientation)

include h in
/-- The complement of the curves is dense. -/
theorem IsBased.closure_complement_eq :
    closure (stageSystem b (stageBase H ρ)).complement = univ :=
  closure_complement (fun i => ⟨_, (lowerFamily_isSmoothEmbedding i).isEmbedding, rfl⟩)
    fun i => ⟨_, (h.isFreeSystem.upperFamily_isSmoothEmbedding i).isEmbedding, rfl⟩

include h in
/-- Each side of the collar meets a marked face. -/
theorem IsBased.exists_marked_side (x : (stageSystem b (stageBase H ρ)).Dart)
    (hx : (x.1 : Capped H) ∈ range (collar H)) :
    ∃ y ∈ G.toSquareMap.side x, G.toSquareMap.marked y := by
  obtain ⟨i, t₀, σ, v, hd⟩ := G.exists_dartAt false x
  have hxi : (x.1 : Capped H) ∈ (stageSystem b (stageBase H ρ)).beta i :=
    hd.1 ▸ G.core_mem_circle false i t₀
  have hci : collar H 1 ∈ (stageSystem b (stageBase H ρ)).beta i := by
    change (x.1 : Capped H) ∈ range (upperFamily b i) at hxi
    show collar H 1 ∈ range (upperFamily b i)
    simp only [upperFamily] at hxi ⊢
    rcases hidx : upperIndex cap H i with z | j <;> rw [hidx] at hxi
    · exact mem_range_self _
    · exact absurd hxi (Set.disjoint_left.1 (h.isFreeSystem.disjoint_collar j) hx)
  obtain ⟨u, hu'⟩ := (G.range_core false i).symm.subset hci
  have hu : u ∉ G.times false i := fun ht => by
    have ht' : G.core false i u ∈ (stageSystem b (stageBase H ρ)).alphaUnion := ht.1
    rw [show G.core false i u = collar H 1 from hu', ← segPoint_half, alphaUnion_stageSystem] at ht'
    exact segPoint_notMem_lower H ⟨le_rfl, by norm_num⟩ ht'
  obtain ⟨d, hed⟩ := G.exists_onEdge hu (h.times_nonempty G false i) v
  refine ⟨d, G.mem_side_toSquareMap_iff.2 (hed.sideOf_eq.trans hd.sideOf_eq.symm), ?_⟩
  by_contra hm
  set R := dartRegion G.isTransverse d
  have hbase : ∀ l, stageBase H ρ l ∉ (stageSystem b (stageBase H ρ)).regionSet R := fun l hl =>
    hm ⟨l, hl⟩
  obtain ⟨R₀, hR₀, -⟩ := Sutured.Nice.exists_regionSet_eq (h.stageBase_mem 0)
  obtain ⟨Rc, hRc, -⟩ := Sutured.Nice.exists_regionSet_eq (h.stageBase_mem 1)
  have hseg : collar H 1 ∈ closure ((stageSystem b (stageBase H ρ)).regionSet R₀) := by
    rw [← segPoint_half]
    refine closure_mono (subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
      ((continuousOn_segPoint H h.radius_mem.2).mono Ioc_subset_Icc_self))
      (h.segment_subset_complement _) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hR₀) ?_
    refine ((continuousOn_segPoint H h.radius_mem.2) _ ⟨le_rfl, h.radius_mem.1.le⟩).mono
      Ioc_subset_Icc_self |>.mem_closure_image ?_
    rw [closure_Ioc h.radius_mem.1.ne]
    exact ⟨le_rfl, h.radius_mem.1.le⟩
  have hcap : collar H 1 ∈ closure ((stageSystem b (stageBase H ρ)).regionSet Rc) := by
    have hcl : collar H 1 ∈ closure (capSide H) := by
      rw [← segPoint_half]
      have hc : ContinuousWithinAt (segPoint H) (Ioo (1 / 16) (1 / 2)) (1 / 2) := by
        refine ContinuousAt.continuousWithinAt ?_
        have hn : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_real]; norm_num
        refine ContinuousAt.comp (g := right cap H)
          (f := fun s : ℝ => H.endChart.symm (s : ℂ)) ((right cap H).continuousAt ?_)
          ((H.endChart.continuousAt_symm (mem_endChart_target H hn)).comp
            (f := fun s : ℝ => (s : ℂ))
            Complex.continuous_ofReal.continuousAt)
        rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 hn), Complex.norm_real]
        norm_num
      refine closure_mono (?_ : segPoint H '' Ioo (1 / 16) (1 / 2) ⊆ capSide H)
        (hc.mem_closure_image ?_)
      · rintro _ ⟨s, hs, rfl⟩
        exact segPoint_mem_capSide hs
      rw [closure_Ioo (by norm_num)]
      constructor <;> norm_num
    refine closure_minimal ?_ isClosed_closure hcl
    refine fun z hz => closure_mono (subset_regionSet_of_isPreconnected
      (isPreconnected_capSide_diff H) ?_ (gluedBasepoint_mem H) hRc) ?_
    · exact (h.isFreeSystem.capSide_inter_complement _).symm.subset.trans inter_subset_right
    · rw [← h.isFreeSystem.capSide_inter_complement (stageBase H ρ)]
      exact isOpen_capSide.inter_closure ⟨hz, h.closure_complement_eq.symm ▸ mem_univ z⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_sideMem_of_mem_closure hu (hu'.symm ▸ hseg)
  obtain ⟨v₁, hv₁⟩ := G.exists_sideMem_of_mem_closure hu (hu'.symm ▸ hcap)
  have h0 : v₀ = !v := Bool.eq_not.2 fun e =>
    hbase 0 ((show R = R₀ from G.sideMem_unique hed.dartRegion (e ▸ hv₀)) ▸ hR₀)
  have h1 : v₁ = !v := Bool.eq_not.2 fun e =>
    hbase 1 ((show R = Rc from G.sideMem_unique hed.dartRegion (e ▸ hv₁)) ▸ hRc)
  obtain rfl := G.sideMem_unique (h0 ▸ hv₀) (h1 ▸ hv₁)
  exact (gluedBasepoint_mem H).1 (.inl (regionSet_subset_outer hR₀ h.segPoint_mem_outer hRc))

include h in
/-- If the regions without base points are discs, a set of darts closed along edges and across
free circles holds a based dart. -/
theorem IsBased.exists_based_dart_free (hp : IsPolygonal b ρ)
    (X : Set (stageSystem b (stageBase H ρ)).Dart) (hX : X.Nonempty)
    (hstep : ∀ a, ∀ d ∈ X, G.edgeStep a d ∈ X)
    (hflip : ∀ d ∈ X, (d.1 : Capped H) ∉ range (collar H) →
      (stageSystem b (stageBase H ρ)).flipDart false d ∈ X) :
    ∃ d ∈ X, G.toSquareMap.marked d := by
  set A : Set (Capped H) := circleSet (lowerCircle cap H) ∪ range (collar H) with hA
  have : Finite (stageSystem b (stageBase H ρ)).Region := by
    have : Finite (stageSystem b (stageBase H ρ)).crossings := G.finite_crossings.to_subtype
    exact Finite.of_surjective _ (G.exists_dartRegion_eq_of_crossed
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 H.genus)) (h.times_nonempty G))
  by_contra hcon
  have hcon' : ∀ d ∈ X, ∀ l, stageBase H ρ l ∉
      (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse d) :=
    fun d hd l hl => hcon ⟨d, hd, l, hl⟩
  have hAc : (stageSystem b (stageBase H ρ)).complement ⊆ Aᶜ := fun z hz => by
    rintro (hl | hc)
    · exact hz (.inl ((alphaUnion_stageSystem _).symm ▸ hl))
    · exact hz (.inr ((betaUnion_stageSystem _).symm ▸ .inl hc))
  have hpart : ∀ z ∉ A, ∃ l, stageBase H ρ l ∈ connectedComponentIn Aᶜ z := by
    intro z hz
    rw [mem_union, not_or] at hz
    by_cases ho : z ∈ outer H
    · refine ⟨0, (isPreconnected_outer_diff H).subset_connectedComponentIn ⟨ho, hz.1⟩ ?_
        (segPoint_mem H h.radius_mem)⟩
      rintro y ⟨hy, hyl⟩ (hl | ⟨u, rfl⟩)
      exacts [hyl hl, collar_notMem_outer H u hy]
    · refine ⟨1, (isPreconnected_capSide_diff H).subset_connectedComponentIn
        ⟨fun hc => hc.elim ho hz.2, hz.1⟩ ?_ (gluedBasepoint_mem H)⟩
      rintro y ⟨hy, hyl⟩ (hl | hc)
      exacts [hyl hl, hy (.inr hc)]
  obtain ⟨R, ⟨d, hd, rfl⟩, l, hl⟩ := exists_base_mem_of_closed h.closure_complement_eq hAc
    h.stageBase_mem hpart (dartRegion G.isTransverse '' X) (hX.image _) (by
      rintro _ ⟨d, hd, rfl⟩ R' ⟨y, ⟨hy, hy'⟩, hya⟩
      by_cases hyc : y ∈ (stageSystem b (stageBase H ρ)).complement
      · exact ⟨d, hd, eq_of_mem_regionSet (G.mem_regionSet_of_mem_closure hyc hy)
          (G.mem_regionSet_of_mem_closure hyc hy')⟩
      obtain ⟨i, u, rfl⟩ := G.exists_core_eq (a := false) <| by
        refine (not_not.1 hyc).resolve_left fun hl => hya (.inl ?_)
        exact (alphaUnion_stageSystem (stageBase H ρ)).subset hl
      have hu : u ∉ G.times false i := fun ht =>
        hya (.inl ((alphaUnion_stageSystem (stageBase H ρ)).subset ht.1))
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
        exact (h.mem_collar_iff (hx.1 ▸ G.core_mem_circle false i x)
          (G.core_mem_circle false i u)).1 hc)
  exact hcon' d hd l hl

include h in
/-- The map is covered across the lower circles alone. -/
theorem IsBased.isCovered_swap (hp : IsPolygonal b ρ) : (swapMap G.toSquareMap).IsCovered := by
  by_contra hn
  obtain ⟨x, hx⟩ := not_forall.1 hn
  set X : Set (stageSystem b (stageBase H ρ)).Dart :=
    {d | ¬ ∃ k, (swapMap G.toSquareMap).Reach k d}
  have : Finite (stageSystem b (stageBase H ρ)).Region := by
    have : Finite (stageSystem b (stageBase H ρ)).crossings := G.finite_crossings.to_subtype
    exact Finite.of_surjective _ (G.exists_dartRegion_eq_of_crossed
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 H.genus)) (h.times_nonempty G))
  obtain ⟨d, hd, hm⟩ := G.exists_based_dart false h.closure_complement_eq hp h.stageBase_mem
    (fun z hz => (h.existsUnique_base z hz).exists) X ⟨x, hx⟩
    (fun a d hd ⟨k, hk⟩ => hd ⟨k, hk.face <| by
      cases a
      exacts [.inl (G.involutive_edgeStep false d).symm, .inr (G.involutive_edgeStep true d).symm]⟩)
    fun d hd ⟨k, hk⟩ => hd ⟨k + 1, by
      have h1 := hk.cross
      rwa [show (swapMap G.toSquareMap).fB ((stageSystem b (stageBase H ρ)).flipDart (!false) d) = d
        from G.toSquareMap.fA_fA d] at h1⟩
  exact hd ⟨0, .marked hm⟩

include h in
/-- The map is covered across the free circles alone. -/
theorem IsBased.isCoveredAcross (hp : IsPolygonal b ρ) : (lineMap G).IsCoveredAcross := by
  by_contra hn
  obtain ⟨x, hx⟩ := not_forall.1 hn
  set X : Set (stageSystem b (stageBase H ρ)).Dart := {d | ¬ ∃ k, (lineMap G).ReachAcross k d}
  have hface : ∀ a, ∀ d, G.toSquareMap.SameFace (G.edgeStep a d) d := fun a d =>
    Relation.ReflTransGen.single <| by
      cases a
      exacts [.inr (G.involutive_edgeStep false d).symm, .inl (G.involutive_edgeStep true d).symm]
  obtain ⟨d, hd, hm⟩ := h.exists_based_dart_free G hp X ⟨x, hx⟩
    (fun a d hd ⟨k, hk⟩ => hd ⟨k, hk.face (hface a d)⟩)
    fun d hd hc ⟨k, hk⟩ => hd ⟨k + 1, by
      have h1 := hk.crossB (L := lineMap G) hc
      rwa [show (lineMap G).toMap.fB ((stageSystem b (stageBase H ρ)).flipDart false d) = d from
        G.toSquareMap.fB_fB d] at h1⟩
  exact hd ⟨0, .marked hm⟩

/-- What the algorithm needs holds for the maps of polygonal based stages. -/
theorem IsModelled.properties {L : LineMap} (hL : IsModelled Θ ρ L) :
    L.IsCoveredAcross ∧ (swapMap L.toMap).IsCovered ∧
      (∀ x, L.fixedA x) ∧ (∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x) ∧
      (∀ x, L.fixedB (L.toMap.sB x) ↔ L.fixedB x) ∧
      ∀ x, L.fixedB x → ∃ y ∈ L.toMap.side x, L.toMap.marked y := by
  obtain ⟨b, h, hp, G, ⟨g⟩⟩ := hL
  refine ⟨g.isCoveredAcross (h.isCoveredAcross G hp), g.swap.isCovered (h.isCovered_swap G hp),
    fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  all_goals obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
  · exact (g.fixedA d).2 trivial
  · rw [g.fB, g.fixedB, g.fixedB]
    exact Iff.rfl
  · rw [g.sB, g.fixedB, g.fixedB]
    obtain ⟨i, hi, hi'⟩ := FarFloer.Sutured.exists_circle_edgeStep G false d
    exact h.mem_collar_iff hi' hi
  · exact g.marked_side (h.exists_marked_side G d ((g.fixedB d).1 hx))

/-- With a bad face some moves lower the complexity of a model. -/
theorem IsModelled.exists_lt {L : LineMap} (hL : IsModelled Θ ρ L)
    (hbad : ∃ x, L.toMap.IsBad x) :
    ∃ L', IsModelled Θ ρ L' ∧ L'.complexity < L.complexity := by
  classical
  obtain ⟨hcov, hswap, hA, hB, hBs, hside⟩ := hL.properties
  have hA' : ∀ x, L.fixedA (L.toMap.fA x) ↔ L.fixedA x := fun x => iff_of_true (hA _) (hA x)
  have hlt : ∀ {u} (I : Improvement L u), IsWorst L u → I.result.complexity < L.complexity :=
    fun I hu => I.complexity_lt hu hcov hA' hB hBs
  have hfinger : ∀ {u}, IsWorst L u → HasFinger L u →
      ∃ L', IsModelled Θ ρ L' ∧ L'.complexity < L.complexity := fun hu ⟨I, hI⟩ => by
    suffices key : ∀ {M}, Relation.ReflTransGen BetaFinger L M → IsModelled Θ ρ M from
      ⟨_, key hI, hlt I hu⟩
    intro M hM
    induction hM with
    | refl => exact hL
    | tail _ s ih => exact ih.finger s
  have hend : ∀ {u}, IsWorst L u → EndsOutside L u 0 →
      ∃ L', IsModelled Θ ρ L' ∧ L'.complexity < L.complexity := fun {u} hu h₀ => by
    rcases exists_finger_or_band hu h₀ with h | ⟨h3, hret⟩
    · exact hfinger hu h
    · obtain ⟨I, hI⟩ := exists_slide hu hside h3 hret
      exact ⟨_, hL.slide hI, hlt I hu⟩
  -- a worst face, left by a free edge
  obtain ⟨x, hx, hmax⟩ :=
    Set.exists_max_image {x | L.toMap.IsBad x} L.distAcross (Set.toFinite _) hbad
  obtain ⟨y, ⟨hy, hyd⟩, hmin⟩ :=
    Set.exists_min_image {y | L.toMap.IsBad y ∧ L.distAcross y = L.distAcross x}
      L.toMap.badness (Set.toFinite _) ⟨x, hx, rfl⟩
  obtain ⟨t, hyt, hc⟩ := LineMap.exists_cross hcov hA' hB hy.1
  obtain ⟨hfree, hd⟩ := hc.resolve_left fun hc => hc.1 (hA t)
  have htd : L.distAcross t = L.distAcross y := (LineMap.distAcross_congr hyt).symm
  have ht : IsWorst L t :=
    { isBad := hyt.isBad_iff.1 hy
      dist_le := fun z hz => by rw [htd, hyd]; exact hmax z hz
      badness_le := fun z hz hzd => by
        rw [hyt.badness_eq]
        exact hmin z ⟨hz, by rw [hzd, htd, hyd]⟩
      free := hfree
      dist_fB := hd.trans htd.symm }
  obtain ⟨j, hj, h⟩ := exists_outside ht hswap
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hend ht h
  by_cases hjn : j + 1 < L.toMap.half t
  · exact hfinger ht (hasFinger_of_middle ht hj0 hjn h)
  · obtain rfl : j = L.toMap.half t - 1 := by omega
    exact hend (ht.sB hBs) h.sB

/-- **The algorithm.**  Some polygonal based stage has only bigons and squares off the marked
faces of its map. -/
theorem IsBased.exists_half_le_two {b : Fin H.genus → Circle → Capped H} (h : IsBased b Θ ρ)
    (hp : IsPolygonal b ρ) :
    ∃ b', IsBased b' Θ ρ ∧ IsPolygonal b' ρ ∧
      ∃ G : (stageSystem b' (stageBase H ρ)).CurveFrame (cappedFrame H).orientation,
        ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2 := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase H ρ)
  suffices key : ∀ c, ∀ L, IsModelled Θ ρ L → L.complexity = c →
      ∃ L', IsModelled Θ ρ L' ∧ ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 by
    obtain ⟨L, ⟨b', h', hp', G', ⟨g⟩⟩, hL⟩ := key _ (lineMap G)
      ⟨b, h, hp, G, ⟨LineMap.Iso.refl _⟩⟩ rfl
    refine ⟨b', h', hp', G', fun x hx => ?_⟩
    exact (g.half_eq x).symm.trans_le (hL (g.toEquiv x) (mt (g.marked x).1 hx))
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro L hL hc
    by_cases hbad : ∃ x, L.toMap.IsBad x
    · obtain ⟨L', hL', hlt⟩ := hL.exists_lt hbad
      exact ih _ (hc ▸ hlt) L' hL' rfl
    · push Not at hbad
      exact ⟨L, hL, fun x hx => not_lt.1 fun hh => hbad x ⟨hx, hh⟩⟩

end FloerTheory.BorderedUniqueness.Nice
