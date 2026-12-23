/-
All the zeros between two cuts are centres of boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.StageTime
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepLevels

/-!
# Handles between two cuts

If the zeros below the upper of two cuts are those below the lower one and the centres of boxes
above it, and the orbits run between zeros, then everything below the upper cut is reached through
the handles, and what is reached crosses the upper cut except on the cores.  So a map through the
handles matching the cores gives a stage.

## Main definitions

* `HandleCalculus.AreHandlesBetween X φ h b c`: the situation.

## Main results

* `HandleCalculus.AreHandlesBetween.subset`, `HandleCalculus.AreHandlesBetween.crossed_iff`.
* `HandleCalculus.IsStagePair.of_handles`: the stage.
* `HandleCalculus.exists_forall_neg_flow`: an upper cut moved up by the flow is above the lower one.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {m : ℕ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h b : M → ℝ}
  {c : Fin m → ℂ × ℂ → M}

/-- The orbits run between zeros, and the zeros below `b` are those below `h` and the centres. -/
structure AreHandlesBetween (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h b : M → ℝ)
    (c : Fin m → ℂ × ℂ → M) : Prop where
  /-- The boxes are above the lower cut. -/
  areBoxesAbove : AreBoxesAbove X φ h c
  /-- The upper cut. -/
  isFlowCut_top : IsFlowCut X b
  /-- The lower side is below the upper cut. -/
  below : ∀ x, h x ≤ 0 → b x < 0
  /-- Which zeros are below the upper cut. -/
  neg_iff : ∀ p, X p = 0 → (b p < 0 ↔ h p < 0 ∨ ∃ i, c i 0 = p)
  /-- The orbits run between zeros. -/
  exists_limits : ∀ x, (∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∧
    ∃ z, X z = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 z)

namespace AreHandlesBetween

variable [T2Space M] (S : AreHandlesBetween X φ h b c)
include S

omit [T2Space M] in
/-- A point of an orbit above a level has a forward limit above it. -/
theorem pos_forwardLimit {x z : M} (h0 : 0 ≤ h x) (hz : X z = 0)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 z)) : 0 < h z := by
  have H := S.areBoxesAbove
  refine (H.isFlowCut.ne_zero_of_field_eq_zero hz).lt_or_gt.resolve_left (not_lt.2 ?_)
  refine ge_of_tendsto ((H.isFlowCut.contMDiff.continuous.tendsto _).comp hlim)
    ((eventually_gt_atTop 0).mono fun t ht => (H.isFlowCut.pos_of_lt H.isFlow (s := 0) ?_ ht).le)
  rwa [H.isFlow.map_zero]

omit [T2Space M] in
/-- The centres are fixed. -/
theorem flow_centre (i : Fin m) (t : ℝ) : φ t (c i 0) = c i 0 := by
  have H := S.areBoxesAbove
  have h0 : (0 : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  rw [← (H.isFlowBox i).boxExtend_of_mem H.isFlow h0 (by simp [boxDomain]),
    (H.isFlowBox i).flow_boxExtend H.isFlow h0, map_zero]

/-- The centres are zeros below the upper cut. -/
theorem neg_centre (i : Fin m) : b (c i 0) < 0 := by
  obtain ⟨a, ha, hlim⟩ := (S.exists_limits (c i 0)).1
  simp only [S.flow_centre] at hlim
  obtain rfl := tendsto_nhds_unique tendsto_const_nhds hlim
  exact (S.neg_iff _ ha).2 (.inr ⟨i, rfl⟩)

omit [T2Space M] in
/-- What is below the upper cut is reached. -/
theorem subset {x : M} (hx : b x ≤ 0) : x ∈ stageSet φ h c := by
  have H := S.areBoxesAbove
  rcases le_or_gt (h x) 0 with hle | hgt
  · exact .inl hle
  obtain ⟨⟨a, ha, hlim⟩, -⟩ := S.exists_limits x
  have hba : b a < 0 := (S.isFlowCut_top.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right
    (not_lt.2 (le_of_tendsto ((S.isFlowCut_top.contMDiff.continuous.tendsto _).comp hlim)
      ((eventually_lt_atBot 0).mono fun t ht => not_lt.1 fun hp => (S.isFlowCut_top.pos_of_lt
        H.isFlow hp.le ht).not_ge (by rwa [H.isFlow.map_zero]))))
  rcases (S.neg_iff a ha).1 hba with hneg | ⟨i, rfl⟩
  · obtain ⟨t, ht⟩ := (((H.isFlowCut.contMDiff.continuous.tendsto _).comp hlim).eventually
      (eventually_lt_nhds hneg)).exists
    exact .inr (.inl (intermediate_value_univ t 0 (H.isFlowCut.contMDiff.continuous.comp
      (H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)))
      ⟨ht.le, by simpa [H.isFlow.map_zero] using hgt.le⟩))
  · rcases eq_or_ne x (c i 0) with rfl | hne
    · exact .inr (.inr ⟨i, 0, (H.isFlowBox i).boxExtend_of_mem H.isFlow (by simp [boxOrbits])
        (by simp [boxDomain])⟩)
    obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis (H.isFlowBox i) H.isFlow (S.flow_centre i) hne hlim
    have hq : (((0 : ℂ), e) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
    refine .inr (.inr ⟨i, Real.exp (-t) • e, ?_⟩)
    rw [← H.isFlow.neg_apply t x, ht, ← (H.isFlowBox i).boxExtend_of_mem H.isFlow hq
      ⟨by simp, by simp [he]⟩, (H.isFlowBox i).flow_boxExtend H.isFlow hq]
    simp [boxFlow_apply]

/-- What is reached above the lower cut comes from below the upper one. -/
theorem neg_backwardLimit {x a : M} (hx : x ∈ stageSet φ h c) (h0 : 0 < h x) (ha : X a = 0)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 a)) : b a < 0 := by
  have H := S.areBoxesAbove
  rcases hx with hle | hc | ⟨i, v, rfl⟩
  · exact absurd hle (not_le.2 h0)
  · obtain ⟨z, hz, hz'⟩ := (S.exists_limits x).2
    exact (S.neg_iff a ha).2
      (.inl ((H.isFlowCut.mem_crossed_iff H.isFlow ha hz hlim hz').1 hc).1)
  · rw [← tendsto_nhds_unique (H.tendsto_boxExtend_axis i v) hlim]
    exact S.neg_centre i

/-- What is reached and does not cross the upper cut is below it. -/
theorem neg_of_notMem {x : M} (hx : x ∈ stageSet φ h c) (h0 : 0 < h x)
    (hn : x ∉ IsFlowCut.crossed φ b) : b x < 0 := by
  have H := S.areBoxesAbove
  obtain ⟨⟨a, ha, hlim⟩, -⟩ := S.exists_limits x
  obtain ⟨t, ht⟩ := (((S.isFlowCut_top.contMDiff.continuous.tendsto _).comp hlim).eventually
    (eventually_lt_nhds (S.neg_backwardLimit hx h0 ha hlim))).exists
  by_contra hge
  exact hn (intermediate_value_univ t 0 (S.isFlowCut_top.contMDiff.continuous.comp
      (H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)))
      ⟨ht.le, by simpa [H.isFlow.map_zero] using not_lt.1 hge⟩)

omit [T2Space M] in
/-- Along the first axis the orbits of the extended boxes tend to the centre. -/
theorem tendsto_core (i : Fin m) (u : ℂ) :
    Tendsto (fun t => φ t (boxExtend φ (c i) (u, (0 : ℂ)))) atTop (𝓝 (c i 0)) := by
  have H := S.areBoxesAbove
  have hu : ((u, (0 : ℂ)) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  have h0 : (0 : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  have hlim : Tendsto (fun t : ℝ => boxFlow t ((u, (0 : ℂ)) : ℂ × ℂ)) atTop (𝓝 0) := by
    simp only [boxFlow_apply, smul_zero]
    have := Real.tendsto_exp_neg_atTop_nhds_zero.smul_const u
    rw [zero_smul] at this
    exact this.prodMk_nhds tendsto_const_nhds
  have hc : ContinuousAt (boxExtend φ (c i)) 0 :=
    ((H.isFlowBox i).isLocalDiffeomorphAt_boxExtend H.isFlow h0).contMDiffAt.continuousAt
  rw [← (H.isFlowBox i).boxExtend_of_mem H.isFlow h0 (by simp [boxDomain])]
  exact (hc.tendsto.comp hlim).congr fun t => ((H.isFlowBox i).flow_boxExtend H.isFlow hu t).symm

/-- What is reached crosses the upper cut except on the cores. -/
theorem crossed_iff {x : M} (hx : x ∈ stageSet φ h c) (h0 : 0 < h x) :
    x ∈ IsFlowCut.crossed φ b ↔ ¬IsOnCore φ c x := by
  have H := S.areBoxesAbove
  obtain ⟨⟨a, ha, hlim⟩, z, hz, hlim'⟩ := S.exists_limits x
  rw [S.isFlowCut_top.mem_crossed_iff H.isFlow ha hz hlim hlim',
    and_iff_right (S.neg_backwardLimit hx h0 ha hlim)]
  refine ⟨fun hpos => ?_, fun hn => ?_⟩
  · rintro ⟨i, ⟨u, w⟩, -, rfl, rfl⟩
    rw [← tendsto_nhds_unique (S.tendsto_core i u) hlim'] at hpos
    exact hpos.not_gt (S.neg_centre i)
  refine (S.isFlowCut_top.ne_zero_of_field_eq_zero hz).lt_or_gt.resolve_left fun hneg => hn ?_
  obtain ⟨i, rfl⟩ := ((S.neg_iff z hz).1 hneg).resolve_left
    (S.pos_forwardLimit h0.le hz hlim').not_gt
  obtain ⟨t, u, hu, ht⟩ := (H.isFlowBox i).exists_flow_eq_fst H.isFlow hlim'
  have hq : ((u, (0 : ℂ)) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  refine ⟨i, _, boxFlow_mem_boxOrbits hq (-t), by simp [boxFlow_apply], ?_⟩
  rw [← H.isFlow.neg_apply t x, ht, ← (H.isFlowBox i).boxExtend_of_mem H.isFlow hq
    ⟨hu, by simp⟩, (H.isFlowBox i).flow_boxExtend H.isFlow hq]

end AreHandlesBetween

variable [T2Space M] [T2Space M'] {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'}
  {h' b' : M' → ℝ} {c' : Fin m → ℂ × ℂ → M'} {F G : M → M'}

/-- **Maps through handles which match the cores give stages.** -/
theorem IsStagePair.of_handles (S : AreHandlesBetween X φ h b c)
    (S' : AreHandlesBetween X' φ' h' b' c') (hF : IsProductMap φ h φ' h' F)
    (hG : IsThroughMap φ h (stageSet φ h c) φ' h' (stageSet φ' h' c') F G)
    (hcore : ∀ x ∈ stageSet φ h c, 0 < h x → (IsOnCore φ' c' (G x) ↔ IsOnCore φ c x)) :
    IsStagePair X φ h b (stageSet φ h c) X' φ' h' b' (stageSet φ' h' c') F G where
  isFlow := S.areBoxesAbove.isFlow
  isFlowCut := S.areBoxesAbove.isFlowCut
  isFlowCut_top := S.isFlowCut_top
  isFlow' := S'.areBoxesAbove.isFlow
  isFlowCut' := S'.areBoxesAbove.isFlowCut
  isFlowCut_top' := S'.isFlowCut_top
  isProductMap := hF
  isThroughMap := hG
  below := S.below
  below' := S'.below
  subset _ hx := S.subset hx
  subset' _ hx := S'.subset hx
  neg_of_notMem _ hx h0 := S.neg_of_notMem hx h0
  neg_of_notMem' _ hx h0 := S'.neg_of_notMem hx h0
  crossed_iff x hx h0 := by
    obtain ⟨h1, h2⟩ := hG.mapsTo x hx h0
    rw [S'.crossed_iff h2 h1, S.crossed_iff hx h0, hcore x hx h0]

omit [T2Space M] in
/-- If the zeros below `h` are below `b` and the orbits come from zeros, `b` moved far enough
forward along the flow is above the compact lower side of `h`. -/
theorem exists_forall_neg_flow [CompactSpace M] (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hb : IsFlowCut X b) (hlim : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (hneg : ∀ p, X p = 0 → h p < 0 → b p < 0) :
    ∃ T : ℝ, ∀ x, h x ≤ 0 → b (φ T x) < 0 := by
  have hc : ∀ t : ℝ, Continuous fun x => b (φ t x) := fun t =>
    hb.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have hmono : ∀ x (s t : ℝ), b (φ t x) < 0 → s ≤ t → b (φ s x) < 0 := fun x s t ht hle =>
    not_le.1 fun h0 => hle.eq_or_lt.elim (fun e => ht.not_ge (e ▸ h0))
      fun hl => ht.not_gt (hb.pos_of_lt hφ h0 hl)
  suffices hcov : {x | h x ≤ 0} ⊆ ⋃ n : ℕ, {x | b (φ (-n) x) < 0} by
    obtain ⟨n, hn⟩ := (isClosed_le hh.contMDiff.continuous
      continuous_const).isCompact.elim_directed_cover _
      (fun n => isOpen_lt (hc _) continuous_const) hcov
      (Monotone.directed_le fun n k hnk x hx => hmono x _ _ hx (neg_le_neg (Nat.cast_le.2 hnk)))
    exact ⟨-n, fun x hx => hn hx⟩
  intro x (hx : h x ≤ 0)
  obtain ⟨a, ha, hlim⟩ := hlim x
  have hha : h a < 0 := (hh.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right
    (not_lt.2 (le_of_tendsto ((hh.contMDiff.continuous.tendsto _).comp hlim)
      ((eventually_lt_atBot 0).mono fun t ht => not_lt.1 fun hp => (hh.pos_of_lt hφ hp.le
        ht).not_ge (by rwa [hφ.map_zero]))))
  obtain ⟨t, ht⟩ := eventually_atBot.1 (((hb.contMDiff.continuous.tendsto _).comp hlim).eventually
    (eventually_lt_nhds (hneg a ha hha)))
  refine mem_iUnion.2 ⟨⌈-t⌉₊, hmono x _ t (ht t le_rfl) ?_⟩
  linarith [Nat.le_ceil (-t)]

end HandleCalculus

end
