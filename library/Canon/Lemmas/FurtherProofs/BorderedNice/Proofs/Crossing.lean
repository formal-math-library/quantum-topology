/-
Crossing every curve by fingers of the free circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Finger

/-!
# Every curve gets a crossing

Off the lower circles, and off the free circles, the side of the diagram is connected.  So a
lower circle or a free circle without a crossing of the two borders there on a region that also
borders on the other family, and a finger between them gives it a crossing and keeps the others.

## Main results

* `FurtherProofs.BorderedNice.regionSet_subset_outer`: regions do not cross the collar.
* `FurtherProofs.BorderedNice.IsFreeSystem.exists_isCrossed`: some stage has all
  crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H}
  {b : Fin H.genus → Circle → Capped C H}

/-- A region that meets the side of the diagram is in it, as it does not meet the collar. -/
theorem regionSet_subset_outer (hγ : IsCapSystem C H γ) {n : ℕ} {w : Fin n → Capped C H}
    {R : (stageSystem γ b w).Region} {z : Capped C H}
    (hz : z ∈ (stageSystem γ b w).regionSet R) (hzo : z ∈ outer C H) :
    (stageSystem γ b w).regionSet R ⊆ outer C H := by
  have hpre : IsPreconnected ((stageSystem γ b w).regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz]
    exact isPreconnected_connectedComponentIn
  refine hpre.subset_left_of_subset_union (isOpen_outer C H) (isOpen_capSide C H)
    (Set.disjoint_left.2 fun y hy hc => hc (.inl hy)) (fun y hy => ?_) ⟨z, hz, hzo⟩
  by_cases h : y ∈ outer C H
  · exact .inl h
  refine .inr fun hy' => hy'.elim h fun hcol => ?_
  refine ((mem_complement_iff false).1 (regionSet_subset_complement R hy)).1 ?_
  show y ∈ (stageSystem γ b w).betaUnion
  rw [betaUnion_stageSystem]
  exact .inl (hγ.range_collar_subset hcol)

/-- Every lower circle but those of the cap crosses a free circle and every free circle a lower
one. -/
structure IsCrossed (b : Fin H.genus → Circle → Capped C H) : Prop where
  /-- Each lower circle off the cap has a crossing with a free circle. -/
  lower : ∀ i, (∀ j, lowerIndex C H i ≠ .inl (.inl j)) →
    ∃ p ∈ range (lowerFamily C H i), ∃ j, p ∈ range (b j)
  /-- Each free circle has a crossing with a lower circle. -/
  free : ∀ j, ∃ p ∈ range (b j), p ∈ circleSet (lowerCircle C H)

/-- The curves without such a crossing. -/
def uncrossedSet (b : Fin H.genus → Circle → Capped C H) :
    Set (Fin (curveCount C H) ⊕ Fin H.genus) :=
  {x | Sum.elim (fun i => (∀ j, lowerIndex C H i ≠ .inl (.inl j)) ∧
      ∀ p ∈ range (lowerFamily C H i), ∀ j, p ∉ range (b j))
    (fun j => Disjoint (range (b j)) (circleSet (lowerCircle C H))) x}

/-- Every lower circle but those of the cap has a point on the side of the diagram. -/
theorem exists_lower_mem_outer (i : Fin (curveCount C H))
    (hi : ∀ j, lowerIndex C H i ≠ .inl (.inl j)) :
    ∃ p ∈ range (lowerFamily C H i), p ∈ outer C H := by
  unfold lowerFamily
  rcases h : lowerIndex C H i with (a | a) | a
  · exact absurd h (hi a)
  · exact ⟨_, ⟨1, rfl⟩, _, notMem_disc H (alpha_notMem H a 1)
      (Metric.closedBall_subset_ball (by norm_num)), rfl⟩
  · obtain ⟨q, hq⟩ : ∃ q, Z.matching q = a := by
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (Z.card_fiber a ▸ (by norm_num : 0 < 2))
      exact ⟨q, (Finset.mem_filter.1 hq).2⟩
    obtain ⟨hs, -, hv, hr⟩ := rayPoint_spec H q (r := 3 / 4) ⟨by norm_num, by norm_num⟩
    have hn : ‖H.endChart (rayPoint H q (3 / 4))‖ = 3 / 4 := by
      rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      norm_num
    have hout : rayPoint H q (3 / 4) ∈ (H.endChart.symm '' Metric.closedBall 0 (1 / 2))ᶜ :=
      fun h => by
        have := (mem_disc_iff H hs (by norm_num)).1 h
        rw [hn] at this
        norm_num at this
    refine ⟨_, ?_, _, hout, rfl⟩
    show _ ∈ range (gluedArcCircle C H a)
    rw [range_gluedArcCircle, mem_gluedArc_iff]
    exact .inr (.inl ⟨_, ⟨hq ▸ hr, fun h => hout (image_mono Metric.ball_subset_closedBall h)⟩,
      rfl⟩)

namespace IsFreeSystem

variable {b₀ : Fin H.genus → Circle → Capped C H} (hb : IsFreeSystem γ b₀ b)
include hb

omit hb in
/-- A point of a free circle is on the upper family and off the collar. -/
theorem exists_index (hγ : IsCapSystem C H γ) {n : ℕ} (w : Fin n → Capped C H)
    {i : Fin (curveCount C H)} {p : Capped C H}
    (hp : p ∈ (stageSystem γ b w).circle false i) (hpo : p ∈ outer C H) :
    ∃ j, upperIndex C H i = .inr j ∧ p ∈ range (b j) := by
  change p ∈ range (upperFamily γ b i) at hp
  unfold upperFamily at hp
  obtain ⟨j | j, hj⟩ : ∃ x, upperIndex C H i = x := ⟨_, rfl⟩ <;> rw [hj] at hp
  · obtain ⟨u, rfl⟩ := hp
    exact absurd hpo (hγ.notMem_outer j u)
  · exact ⟨j, hj, hp⟩

omit hb in
/-- Near a time of a curve at a point of the side of the diagram there is a time off the
crossings at such a point. -/
theorem exists_time_outer {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) {a : Bool}
    {i : Fin (curveCount C H)} {p : Capped C H} (hp : p ∈ (stageSystem γ b w).circle a i)
    (hpo : p ∈ outer C H) : ∃ u, u ∉ G.times a i ∧ G.core a i u ∈ outer C H := by
  rw [← G.range_core a i] at hp
  obtain ⟨t, rfl⟩ := hp
  have hc : Continuous fun u : ℝ => G.core a i (t + u) :=
    ((G.continuous_band a i).comp (Continuous.prodMk_left 0)).comp (by fun_prop)
  obtain ⟨u, h1, h2⟩ := ((G.eventually_notMem_times a i t).and
    (nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds ((isOpen_outer C H).mem_nhds
      (by simpa using hpo))))).exists
  exact ⟨t + u, h1, h2⟩

omit hb in
/-- In a connected set that leaves the complement of the curves a region has a frontier point. -/
theorem exists_frontier_point {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) {X : Set (Capped C H)}
    (hX : IsPreconnected X) {R : (stageSystem γ b w).Region}
    (hRX : (stageSystem γ b w).regionSet R ⊆ X) (hne : ((stageSystem γ b w).regionSet R).Nonempty)
    (hq : ∃ q ∈ X, q ∉ (stageSystem γ b w).complement) :
    ∃ y ∈ X, y ∈ closure ((stageSystem γ b w).regionSet R) ∧
      y ∉ (stageSystem γ b w).complement := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨q, hq, hqc⟩ := hq
  by_contra! hno
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Capped C H)
  have hopen : IsOpen ((stageSystem γ b w).regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz]
    exact G.isOpen_complement.connectedComponentIn
  have hsub := hX.subset_of_closure_inter_subset hopen ⟨z, hRX hz, hz⟩ fun y hy =>
    G.mem_regionSet_of_mem_closure (hno y hy.2 hy.1) hy.1
  exact hqc (regionSet_subset_complement R (hsub hq))

/-- A region on the side of the diagram borders on a free circle off the lower ones. -/
theorem exists_free_side {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {R : (stageSystem γ b w).Region} (hRo : (stageSystem γ b w).regionSet R ⊆ outer C H) :
    ∃ (i : Fin (curveCount C H)) (j₀ : Fin H.genus) (u : ℝ) (v : Bool),
      upperIndex C H i = .inr j₀ ∧ u ∉ G.times false i ∧ G.SideMem false i u v R := by
  have hg : 0 < H.genus := Nat.add_pos_left hb.isCapSystem.pos _
  have hα : (stageSystem γ b w).alphaUnion = circleSet (lowerCircle C H) :=
    alphaUnion_stageSystem w
  have hne : ((stageSystem γ b w).regionSet R).Nonempty := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
    exact ⟨_, mem_regionSet.2 ⟨x.2, rfl⟩⟩
  have hRX : (stageSystem γ b w).regionSet R ⊆ outer C H \ circleSet (lowerCircle C H) :=
    fun z hz =>
    ⟨hRo hz, hα ▸ ((mem_complement_iff true).1 (regionSet_subset_complement R hz)).1⟩
  obtain ⟨y, ⟨hyo, hyl⟩, hycl, hyc⟩ := exists_frontier_point G (isPreconnected_outer_diff C H) hRX
    hne (by
      obtain ⟨i', -, hi'⟩ := exists_beta_eq (γ := γ) (b := b) w (⟨0, hg⟩ : Fin H.genus)
      obtain ⟨u, hu, huo⟩ := exists_time_outer G (a := false) (i := i')
        (p := b ⟨0, hg⟩ 1) (hi'.symm.subset (mem_range_self 1)) (hb.mem_outer _ 1)
      refine ⟨G.core false i' u, ⟨huo, fun hl => hu ((mem_crossings_iff false).2
        ⟨G.core_mem_circleUnion false i' u, hα.symm.subset hl⟩)⟩, fun hc =>
        ((mem_complement_iff false).1 hc).1 (G.core_mem_circleUnion false i' u)⟩)
  have hyβ : y ∈ (stageSystem γ b w).betaUnion := by
    obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
    cases a
    · exact ha
    · exact absurd (hα ▸ (show y ∈ (stageSystem γ b w).alphaUnion from ha)) hyl
  obtain ⟨i', u, rfl⟩ := G.exists_core_eq (a := false) hyβ
  have hu : u ∉ G.times false i' := fun ht =>
    hyl (hα ▸
      (((mem_crossings_iff false).1 ht).2 : G.core false i' u ∈ (stageSystem γ b w).alphaUnion))
  obtain ⟨v, hv⟩ := G.exists_sideMem_of_mem_closure hu hycl
  obtain ⟨j₀, hj₀, -⟩ := exists_index (b := b) hb.isCapSystem w (G.core_mem_circle false i' u) hyo
  exact ⟨i', j₀, u, v, hj₀, hu, hv⟩

/-- A curve without a crossing borders on a region of the side of the diagram that borders on
a curve of the other family there. -/
theorem exists_sides {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (h : (uncrossedSet b).Nonempty) :
    ∃ (i j : Fin (curveCount C H)) (j₀ : Fin H.genus) (u u' : ℝ) (v v' : Bool)
      (R : (stageSystem γ b w).Region),
      upperIndex C H i = .inr j₀ ∧ u ∉ G.times false i ∧ u' ∉ G.times true j ∧
      G.SideMem false i u v R ∧ G.SideMem true j u' v' R ∧
      (stageSystem γ b w).regionSet R ⊆ outer C H ∧
      (Sum.inl j ∈ uncrossedSet b ∨ Sum.inr j₀ ∈ uncrossedSet b) := by
  have hg : 0 < H.genus := Nat.add_pos_left hb.isCapSystem.pos _
  have hα : (stageSystem γ b w).alphaUnion = circleSet (lowerCircle C H) := alphaUnion_stageSystem w
  have hβ : ∀ y ∈ outer C H, y ∈ (stageSystem γ b w).betaUnion → y ∈ ⋃ j, range (b j) :=
      fun y hy hyb => by
    rw [betaUnion_stageSystem] at hyb
    refine hyb.resolve_left fun hu => ?_
    obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hu
    exact hb.isCapSystem.notMem_outer l u hy
  have hβ' : ∀ y, y ∈ ⋃ j, range (b j) → y ∈ (stageSystem γ b w).betaUnion := fun y hy => by
    rw [betaUnion_stageSystem]
    exact .inr hy
  -- the side of a point of the side of the diagram
  have key : ∀ (a : Bool) (i : Fin (curveCount C H)) (u : ℝ), u ∉ G.times a i →
      G.core a i u ∈ outer C H →
      ∃ v R, G.SideMem a i u v R ∧ (stageSystem γ b w).regionSet R ⊆ outer C H ∧
        ((stageSystem γ b w).regionSet R).Nonempty := by
    intro a i u hu huo
    obtain ⟨R, hR⟩ := G.exists_sideMem hu true
    have hev := hR.and ((tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band a i).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 (G.core a i u)
        (show G.band a i (u, sgn true * 0) = G.band a i (u, 0) by rw [mul_zero]))).eventually
          ((isOpen_outer C H).mem_nhds huo))
    obtain ⟨z, hz, hzo⟩ := hev.exists
    exact ⟨true, R, hR, regionSet_subset_outer hb.isCapSystem hz hzo, _, hz⟩
  obtain ⟨(i | j), hx⟩ := h
  · -- a lower circle without a free crossing
    obtain ⟨p, hp, hpo⟩ := exists_lower_mem_outer (C := C) (H := H) i hx.1
    obtain ⟨u', hu', hu'o⟩ := exists_time_outer G (a := true) hp hpo
    obtain ⟨v', R, hR, hRo, hRne⟩ := key true i u' hu' hu'o
    obtain ⟨i', j₀, u, v, hj₀, hu, hv⟩ := hb.exists_free_side G hRo
    exact ⟨i', i, j₀, u, u', v, v', R, hj₀, hu, hu', hv, hR, hRo, .inl hx⟩
  · -- a free circle without a crossing
    obtain ⟨i, hi, hi'⟩ := exists_beta_eq (γ := γ) (b := b) w j
    obtain ⟨u, hu, huo⟩ := exists_time_outer G (a := false) (i := i) (p := b j 1)
      (hi'.symm.subset (mem_range_self 1)) (hb.mem_outer _ 1)
    obtain ⟨v, R, hR, hRo, hRne⟩ := key false i u hu huo
    have hRX : (stageSystem γ b w).regionSet R ⊆ outer C H \ ⋃ j, range (b j) := fun z hz =>
      ⟨hRo hz, fun h' => ((mem_complement_iff false).1 (regionSet_subset_complement R hz)).1
        (hβ' z h')⟩
    obtain ⟨y, ⟨hyo, hyb⟩, hycl, hyc⟩ := exists_frontier_point G hb.isPreconnected hRX hRne (by
      obtain ⟨p, hp, hpo⟩ := exists_lower_mem_outer (C := C) (H := H)
        ((lowerIndex C H).symm (.inr ⟨0, by have := hb.isCapSystem.pos; omega⟩)) (by simp)
      obtain ⟨t, ht, hto⟩ := exists_time_outer G (a := true) hp hpo
      refine ⟨G.core true _ t, ⟨hto, fun hl => ht ((mem_crossings_iff true).2
        ⟨G.core_mem_circleUnion true _ t, hβ' _ hl⟩)⟩, fun hc =>
        ((mem_complement_iff true).1 hc).1 (G.core_mem_circleUnion true _ t)⟩)
    have hyα : y ∈ (stageSystem γ b w).circleUnion true := by
      obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
      cases a
      · exact absurd (hβ y hyo ha) hyb
      · exact ha
    obtain ⟨j', u', rfl⟩ := G.exists_core_eq (a := true) hyα
    have hu' : u' ∉ G.times true j' := fun ht =>
      hyb (hβ _ hyo ((mem_crossings_iff true).1 ht).2)
    obtain ⟨v', hv'⟩ := G.exists_sideMem_of_mem_closure hu' hycl
    exact ⟨i, j', j, u, u', v, v', R, hi, hu, hu', hR, hv', hRo, .inr hx⟩

omit hb in
/-- A crossing of a free circle stays after a finger. -/
theorem mem_range_of_fingered {n : ℕ} {w : Fin n → Capped C H}
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    {b' : Fin H.genus → Circle → Capped C H} (hf : c.IsFingered (stageSystem γ b' w))
    {p : Capped C H} (hp : p ∈ circleSet (lowerCircle C H)) {l : Fin H.genus}
    (hpl : p ∈ range (b l)) : p ∈ range (b' l) := by
  obtain ⟨i', hi', hbe⟩ := exists_beta_eq (γ := γ) (b := b) w l
  obtain ⟨i'', hi'', hbe'⟩ := exists_beta_eq (γ := γ) (b := b') w l
  obtain rfl : i'' = i' := (upperIndex C H).injective (hi''.trans hi'.symm)
  have hpb : p ∈ (stageSystem γ b w).beta i'' := hbe.symm ▸ hpl
  have hnc : p ∉ c.chart.source := fun hin => by
    linarith [(c.alpha_iff p hin).1 ((alphaUnion_stageSystem (γ := γ) (b := b) w).symm ▸ hp),
      (c.beta_iff p hin).1 (mem_iUnion.2 ⟨_, hpb⟩)]
  exact hbe' ▸ ((hf.eventually_beta_iff p hnc).self_of_nhds i'').2 hpb

/-- **Every curve gets a crossing** after finitely many fingers on the side of the diagram. -/
theorem exists_isCrossed : ∃ b', IsFreeSystem γ b₀ b' ∧ IsCrossed b' := by
  suffices key : ∀ n, ∀ b, IsFreeSystem γ b₀ b → (uncrossedSet b).ncard = n →
      ∃ b', IsFreeSystem γ b₀ b' ∧ IsCrossed b' from key _ b hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hb hn
  rcases (uncrossedSet b).eq_empty_or_nonempty with h | h
  · refine ⟨b, hb, ⟨fun i => ?_, fun j => ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact (Set.eq_empty_iff_forall_notMem.1 h) (.inl i) hc
    · by_contra hc
      push Not at hc
      exact (Set.eq_empty_iff_forall_notMem.1 h) (.inr j) (Set.disjoint_left.2 hc)
  let w : Fin 0 → Capped C H := fun l => l.elim0
  obtain ⟨G⟩ := hb.exists_frame w
  obtain ⟨i, j, j₀, u, u', v, v', R, hj₀, hu, hu', hv, hv', hRo, hbad⟩ := hb.exists_sides G h
  obtain ⟨b', c, u₁, u₂, hb', hf, -, -, -, -, -, ⟨FF⟩⟩ := hb.exists_finger G
    (fun l => l.elim0) (isOpen_outer C H) Subset.rfl (fun z hz => absurd hz.1 hz.2) hj₀ hu hu' hv
    hv' hRo
  refine ih _ ?_ b' hb' rfl
  have hold := fun p hp l => mem_range_of_fingered hf (p := p) hp (l := l)
  have hkeep : uncrossedSet b' ⊆ uncrossedSet b := by
    rintro (l | l) hl
    · refine ⟨hl.1, fun p hp q hq => ?_⟩
      exact hl.2 p hp q (hold p (mem_iUnion.2 ⟨lowerIndex C H l, hp⟩) q hq)
    · exact Set.disjoint_left.2 fun p hp hpl =>
        Set.disjoint_left.1 (show Disjoint _ _ from hl) (hold p hpl l hp) hpl
  -- the new crossing
  obtain ⟨p, hpj, hpi⟩ : ∃ p, p ∈ range (lowerFamily C H j) ∧ p ∈ range (b' j₀) := by
    refine ⟨((FF.new (true, true, true)).1 : Capped C H), ?_, ?_⟩
    · rw [(FF.dartAt_alpha true true true).1]
      exact FF.frame.core_mem_circle true j _
    · have h1 := FF.frame.core_mem_circle false i (FF.timeB true)
      rw [(FF.dartAt_beta true true true).1]
      change _ ∈ range (upperFamily γ b' i) at h1
      rw [upperFamily, hj₀] at h1
      exact h1
  rw [← hn]
  refine Set.ncard_lt_ncard (hkeep.ssubset_of_ne fun he => ?_) (Set.toFinite _)
  rcases hbad with hx | hx <;> rw [← he] at hx
  · exact hx.2 p hpj j₀ hpi
  · exact Set.disjoint_left.1 (show Disjoint _ _ from hx) hpi
      (mem_iUnion.2 ⟨lowerIndex C H j, hpj⟩)

end IsFreeSystem

end FurtherProofs.BorderedNice
