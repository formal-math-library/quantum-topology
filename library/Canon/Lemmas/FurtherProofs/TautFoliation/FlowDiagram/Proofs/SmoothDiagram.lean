/-
Smooth diagrams with several basepoints read off from a flow.
-/
import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.OneBasepoint
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Basin
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Circle
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Disc
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Pieces

/-!
# The diagram of a flow with several sources and sinks

On the surface between the two graphs of a flow, the feet of the saddles are circles.  If they
cross in coordinate planes, they and one point for each source and for each sink form a diagram of
the manifold.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.isSmoothDiagram`.
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon (LinearZeroFlow ClosedOrientedManifold)
open FloerAnalysis.Diag
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → M.carrier} {N : ℕ} {w : Fin N → X}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- A base system has as many points as there are sources. -/
theorem IsBaseSystem.card_eq (hw : IsBaseSystem H C w) : (H.zeros 0).card = N := by
  choose s hs hs' using hw.exists_source
  have hb : Bijective fun m => (⟨s m, hs m⟩ : H.zeros 0) := by
    refine ⟨fun m m' e => ?_, fun p => ?_⟩
    · have e' : s m = s m' := Subtype.ext_iff.1 e
      exact (hw.existsUnique_source _ (hs m)).unique (hs' m) (e' ▸ hs' m')
    · obtain ⟨m, hm, -⟩ := hw.existsUnique_source p p.2
      exact ⟨m, Subtype.ext (eq_of_mem_comingFrom (hs' m) hm)⟩
  simpa using (Fintype.card_of_bijective hb).symm

namespace IsFlowCollar

variable (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
include hC

/-- The surface at time zero is common to the two sides. -/
theorem range_level (hH : H.HasBranchesToExtrema) :
    range (level C) = partBelow H C ∩ partAbove H C := by
  refine subset_antisymm ?_ fun x ⟨hx, hx'⟩ => ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨(hC.mem_partBelow_iff z 0).2 le_rfl, (hC.mem_partAbove_iff z 0).2 le_rfl⟩
  · have hd := disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
    rcases hx with hx | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    · rcases hx' with h | ⟨z, -, rfl⟩
      exacts [absurd h (hd hx), absurd hx (hC.mem_range_iff.1 (mem_range_self z)).1]
    · exact ⟨z, congrArg (fun s => C (z, s)) (((hC.mem_partAbove_iff z t).1 hx').antisymm ht)⟩

variable [IsManifold (𝓡 2) ∞ X] [T2Space X]

/-- The feet of a saddle of index one are a closed set. -/
theorem isClosed_comingFrom (hH : H.HasBranchesToExtrema) {q : M.carrier} (hq : q ∈ H.zeros 1) :
    IsClosed (comingFrom C q) := by
  obtain ⟨a, ha, har, -⟩ := hC.exists_circle hH hq
  exact har ▸ (isCompact_range ha.isEmbedding.continuous).isClosed

/-- Near a foot of a saddle of index one all the lower feet are feet of this saddle. -/
theorem eventually_mem_comingFrom_iff (hH : H.HasBranchesToExtrema) {q : M.carrier}
    (hq : q ∈ H.zeros 1) {z : X} (hz : z ∈ comingFrom C q) :
    ∀ᶠ y in 𝓝 z, y ∈ comingFrom C q ↔ y ∈ lowerFeet H C := by
  have h : ∀ᶠ y in 𝓝 z, ∀ q' ∈ H.zeros 1, q' ≠ q → y ∉ comingFrom C q' :=
    (H.zeros 1).eventually_all.2 fun q' hq' => by
      by_cases e : q' = q
      · exact .of_forall fun _ h => absurd e h
      · exact ((hC.isClosed_comingFrom hH hq').isOpen_compl.eventually_mem fun h =>
          e (eq_of_mem_comingFrom h hz)).mono fun y hy _ => hy
  filter_upwards [h] with y hy
  refine ⟨fun h => ⟨q, hq, h⟩, fun ⟨q', hq', h⟩ => ?_⟩
  by_contra hn
  exact hy q' hq' (fun e => hn (e ▸ h)) h


/-- A circle of feet of a saddle of index one bounds a disc below the surface. -/
theorem exists_lower_disc (hH : H.HasBranchesToExtrema) {q : M.carrier} (hq : q ∈ H.zeros 1)
    {γ : Circle → X} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hr : range γ = comingFrom C q) :
    ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ partBelow H C ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ partAbove H C ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = C (γ u, 0) := by
  obtain ⟨a, -, har, hlim⟩ := hC.exists_circle hH hq
  refine hC.exists_disc hH (mem_lowGraph_of_mem_zeros hq le_rfl) hγ.isEmbedding.continuous
    hγ.isEmbedding.injective fun U hU => (hlim U hU).mono fun t ht u => ?_
  obtain ⟨v, hv⟩ : γ u ∈ range a := har.trans hr.symm ▸ mem_range_self u
  exact hv ▸ ht v

/-- A circle of feet of a saddle of index two bounds a disc above the surface. -/
theorem exists_upper_disc (hH : H.HasBranchesToExtrema) {q : M.carrier} (hq : q ∈ H.zeros 2)
    {γ : Circle → X} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hr : range γ = goingTo C q) :
    ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ partAbove H C ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ partBelow H C ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = C (γ u, 0) := by
  have hq' : q ∈ H.reverse.zeros 1 := (H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq
  have h := hC.reverse.exists_lower_disc hH.reverse hq' hγ
    (hr.trans (comingFrom_timeReversed q).symm)
  rw [partBelow_reverse, partAbove_reverse] at h
  simpa only [timeReversed, neg_zero] using h

/-- **The diagram of a flow with several sources and sinks.** -/
theorem isSmoothDiagram [ConnectedSpace M.carrier] [CompactSpace X] (hH : H.HasBranchesToExtrema)
    (hbox : HasCrossingBoxes H) {g : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
    (hoX : (oX.prod lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C)
    {a b : Fin (g + N - 1) → Circle → X}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b i))
    (e : Fin (g + N - 1) ≃ H.zeros 1) (e' : Fin (g + N - 1) ≃ H.zeros 2)
    (har : ∀ i, range (a i) = comingFrom C (e i)) (hbr : ∀ i, range (b i) = goingTo C (e' i))
    (hw : IsBaseSystem H C w) :
    IsSmoothDiagram (Manifold.Orientation.ofOther M.orientation) g N oX C (partBelow H C)
      (partAbove H C) a b w := by
  have hN : 0 < N := hw.card_eq ▸ (LinearZeroFlow.nonempty_zeros_zero hH).card_pos
  have hcard : (H.zeros 1).card = g + N - 1 := by simpa using (Fintype.card_congr e).symm
  have hs := hC.isHeegaardSplitting hH (g := g) (by
    rw [LinearZeroFlow.genus, hcard, hw.card_eq]
    omega)
  have hr := hC.range_level hH
  have hι : IsEmbedding (level C) := ((hC.continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun _ _ e => congrArg Prod.fst (hC.injective e)).isEmbedding
  have hA : ⋃ i, range (a i) = lowerFeet H C := by
    ext z
    simp only [mem_iUnion, har, lowerFeet]
    exact ⟨fun ⟨i, h⟩ => ⟨e i, (e i).2, h⟩, fun ⟨q, hq, h⟩ => ⟨e.symm ⟨q, hq⟩, by simpa using h⟩⟩
  have hB : ⋃ i, range (b i) = upperFeet H C := by
    ext z
    simp only [mem_iUnion, hbr, upperFeet]
    exact ⟨fun ⟨i, h⟩ => ⟨e' i, (e' i).2, h⟩, fun ⟨q, hq, h⟩ => ⟨e'.symm ⟨q, hq⟩, by simpa using h⟩⟩
  have hset : ∀ c : Fin (g + N - 1) → Circle → X,
      Manifold3.circleSet (fun i => level C ∘ c i) = level C '' ⋃ i, range (c i) := fun c => by
    simp only [Manifold3.circleSet, image_iUnion, range_comp]
  have hchart : ∀ z ∈ lowerFeet H C ∩ upperFeet H C, ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      z ∈ c.source ∧ c z = 0 ∧ (∀ᶠ y in 𝓝 z, y ∈ lowerFeet H C ↔ c y 1 = 0) ∧
        ∀ᶠ y in 𝓝 z, y ∈ upperFeet H C ↔ c y 0 = 0 := by
    rintro z ⟨⟨q, hq, h⟩, q', hq', h'⟩
    obtain ⟨f, hf⟩ := hbox q hq q' hq' (C (z, 0)) (hC.tendsto_atBot_iff.2 h)
      (hC.tendsto_atTop_iff.2 h')
    obtain ⟨c, hc, hz, h0, h1, h2⟩ := hC.exists_chart hq hq' hf
    have hn := c.open_source.mem_nhds hz
    exact ⟨c, hc, hz, h0, eventually_of_mem hn h1, eventually_of_mem hn h2⟩
  have hlift : ∀ {c : Fin (g + N - 1) → Circle → X} {A : Set X}, (⋃ i, range (c i)) = A →
      (∀ z ∈ Aᶜ, ∃! m, w m ∈ connectedComponentIn Aᶜ z) →
      ∀ x ∈ (partBelow H C ∩ partAbove H C) \ Manifold3.circleSet (fun i => level C ∘ c i),
        ∃! m, (level C ∘ w) m ∈ connectedComponentIn
          ((partBelow H C ∩ partAbove H C) \ Manifold3.circleSet (fun i => level C ∘ c i)) x := by
    intro c A hA hu x hx
    rw [hset, hA, ← hr] at hx ⊢
    rw [← image_compl_eq_range_sdiff_image hι.injective] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [Canon.Floer.Heegaard.CurveSystem.connectedComponentIn_range_sdiff hι A hy,
      comp_apply, hι.injective.mem_set_image]
    exact hu y hy
  have hC' := hC.reverse
  obtain ⟨f⟩ := hs.nonempty_homeomorph_inter_standard
  refine ⟨Surface.isOfType_of_homeomorph_standard
    ((hι.toHomeomorph.trans (Homeomorph.setCongr hr)).trans f), hC.isLocalDiffeomorph,
    hC.injective, hoX, hC.mem_partBelow_iff, hC.mem_partAbove_iff, hr, ha, hb, fun i j s t h => ?_,
    hs, fun i => hι.comp (ha i).isEmbedding, fun j => hι.comp (hb j).isEmbedding,
    fun i => hr ▸ range_comp_subset_range _ _, fun j => hr ▸ range_comp_subset_range _ _,
    fun i j h => ?_, fun i j h => ?_, fun i => hC.exists_lower_disc hH (e i).2 (ha i) (har i),
    fun j => hC.exists_upper_disc hH (e' j).2 (hb j) (hbr j), fun p hp => ?_, hN, fun m m' h => ?_,
    fun m => ?_, hlift hA (hC.existsUnique_lower hw fun p hp => hC.isPreconnected_comingFrom hp),
    hlift (hB.trans lowerFeet_reverse.symm) (hC'.existsUnique_lower hw.reverse fun p hp =>
      hC'.isPreconnected_comingFrom hp)⟩
  · have hz : a i s ∈ comingFrom C (e i).1 := har i ▸ mem_range_self s
    have hz' : a i s ∈ goingTo C (e' j).1 := hbr j ▸ h ▸ mem_range_self t
    obtain ⟨c, hc, hs, h0, h1, h2⟩ := hchart _ ⟨⟨e i, (e i).2, hz⟩, e' j, (e' j).2, hz'⟩
    refine ⟨c, hc, hs, h0, ?_, ?_⟩
    · filter_upwards [h1, hC.eventually_mem_comingFrom_iff hH (e i).2 hz] with y h1 h2
      rw [har, h2, h1]
    · have hq : (e' j).1 ∈ H.reverse.zeros 1 := by
        rw [H.reverse_zeros (by omega)]
        exact (e' j).2
      have h3 := hC'.eventually_mem_comingFrom_iff hH.reverse hq
        ((comingFrom_timeReversed (e' j).1).symm ▸ hz')
      filter_upwards [h2, h3] with y h2 h3
      rw [hbr, ← comingFrom_timeReversed, h3, lowerFeet_reverse, h2]
  · simp only [range_comp]
    refine disjoint_image_of_injective hι.injective (disjoint_left.2 fun z hz hz' => h ?_)
    rw [har] at hz hz'
    exact e.injective (Subtype.ext (eq_of_mem_comingFrom hz hz'))
  · simp only [range_comp]
    refine disjoint_image_of_injective hι.injective (disjoint_left.2 fun z hz hz' => h ?_)
    rw [hbr] at hz hz'
    exact e'.injective (Subtype.ext (tendsto_nhds_unique hz hz'))
  · rw [hset, hset, hA, hB, ← image_inter hι.injective] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨c, -, hz, h0, h1, h2⟩ := hchart z hz
    rw [hset, hset, hA, hB]
    exact exists_isCrossingChart_of_axes hι hr c hz h0 h1 h2
  · obtain ⟨p, hp, hm⟩ := hw.exists_source m
    exact (hw.existsUnique_source p hp).unique hm (hι.injective h ▸ hm)
  · rw [hset, hset, hA, hB, ← image_union, ← hr]
    refine ⟨mem_range_self _, fun h => ?_⟩
    rcases hι.injective.mem_set_image.1 h with h | h
    · exact (hC.compl_lowerFeet ▸ hw.exists_source m : w m ∈ (lowerFeet H C)ᶜ) h
    · exact (hC'.compl_lowerFeet ▸ hw.reverse.exists_source m :
        w m ∈ (lowerFeet H.reverse (timeReversed C))ᶜ) (lowerFeet_reverse.symm ▸ h)

end IsFlowCollar

end FurtherProofs.TautFoliation

end
