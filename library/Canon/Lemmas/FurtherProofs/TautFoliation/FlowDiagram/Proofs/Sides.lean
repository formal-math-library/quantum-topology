/-
The two sides of the surface between the graphs of a flow form a Heegaard splitting.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Collar

/-!
# The sides of the surface between the graphs

The surface between the two graphs of a flow with several sources and sinks is the zero level of a
function which grows along the flow there.  Sources and sinks cancel against saddles away from this
level until one of each is left, so the two sides are handlebodies.

## Main definitions

* `FurtherProofs.TautFoliation.timeReversed`: a collar with the time reversed.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.reverse`
* `FurtherProofs.TautFoliation.IsFlowCollar.isHeegaardSplitting`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold IsFlowCut IsFlowMovable SplittingNode
  differential)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} {C : X × ℝ → M.carrier}

/-- The collar with the time reversed. -/
def timeReversed (C : X × ℝ → M.carrier) (z : X × ℝ) : M.reverse.carrier := C (z.1, -z.2)

/-- Zeros of index at most one are on the lower graph. -/
theorem mem_lowGraph_of_mem_zeros {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) (hi : i ≤ 1) :
    p ∈ H.lowGraph := by
  interval_cases i
  exacts [.inl hp, .inr ⟨p, hp, LinearZeroFlow.tendsto_atTop_self hp⟩]

/-- Zeros of index at least two are on the upper graph. -/
theorem mem_highGraph_of_mem_zeros {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) (hi : 2 ≤ i) :
    p ∈ H.highGraph := by
  have h3 := H.le_three_of_mem_zeros hp
  interval_cases i
  exacts [.inr ⟨p, hp, LinearZeroFlow.tendsto_atBot_self hp⟩, .inl hp]

/-- The sides of a cut of a flow with branches to extrema are a Heegaard splitting, whose genus is
that of the flow. -/
theorem isHeegaardSplitting_of_isCutBy [ConnectedSpace M.carrier] {k : M.carrier → ℝ}
    (hk : H.IsCutBy k) (hH : H.HasBranchesToExtrema) {g : ℕ} (hg : H.genus = g) :
    Manifold3.IsHeegaardSplitting g {x | k x ≤ 0} {x | 0 ≤ k x} := by
  obtain ⟨H', hH', hg'⟩ := hk.exists_heegaardFlow hH
  obtain ⟨m⟩ := H'.nonempty_middleSurface
  obtain ⟨f₀, k', -, -, hk', hset, -⟩ := m.exists_isSplittingSet
  obtain ⟨f, -, hf⟩ : ∃ f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, _ ∧ f '' {x | k x < 0} = m.lowSide :=
    IsFlowMovable.exists_diffeomorph <| hset ▸ hH'.cut.isFlowMovable H'.contMDiff_field H'.isFlow
      H'.exists_tendsto_atBot H'.exists_tendsto_atTop hk'.cut fun p hp => by
        obtain ⟨i, hi⟩ := H'.exists_mem_zeros p hp
        exact (hH'.neg_iff i p hi).trans ((Bridge.mem_lowSide_iff_of_mem_zeros m hi).symm.trans
          (Set.ext_iff.1 hset p).symm)
  have hlow : f.symm '' m.lowSide = {x | k x < 0} := by
    rw [← hf, image_image]
    exact (image_congr' f.symm_apply_apply).trans (image_id _)
  have hnode : (⟨H', m⟩ : SplittingNode M).genus = g := by
    exact_mod_cast (⟨H', m⟩ : SplittingNode M).coe_genus.trans (hg'.trans hg)
  have h := (Bridge.isSmoothHeegaardSplitting_node ⟨H', m⟩).isHeegaardSplitting.image
    f.symm.toHomeomorph
  rw [hnode] at h
  have h1 : f.symm '' m.lowSideᶜ = {x | 0 ≤ k x} := by
    rw [image_compl_eq (f := ⇑f.symm) f.symm.bijective, hlow]
    exact Set.ext fun x => (not_lt : ¬k x < 0 ↔ 0 ≤ k x)
  have h2 : f.symm '' closure m.lowSide = {x | k x ≤ 0} := by
    rw [show f.symm '' closure m.lowSide = closure (f.symm '' m.lowSide) from
      f.symm.toHomeomorph.image_closure _, hlow]
    refine subset_antisymm (closure_minimal (fun x (hx : k x < 0) => hx.le)
      (isClosed_le hk.cut.contMDiff.continuous continuous_const)) fun x hx => ?_
    refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun s => H.flow s x)
      (tendsto_nhdsWithin_of_tendsto_nhds ((H.isFlow.continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto' 0 x (H.isFlow.map_zero x))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    by_contra! hpos
    have h' := hk.cut.pos_of_lt H.isFlow (s := s) (t := 0) hpos hs
    rw [H.isFlow.map_zero] at h'
    exact h'.not_ge hx
  exact h1 ▸ h2 ▸ h

variable [TopologicalSpace X] [ChartedSpace E X]

namespace IsFlowCollar

variable (hC : IsFlowCollar E H C)
include hC

/-- The collar of the reversed flow: the time is reversed. -/
theorem reverse : IsFlowCollar E H.reverse (timeReversed C) := by
  let T : (X × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E).prod 𝓘(ℝ), 𝓘(ℝ, E).prod 𝓘(ℝ)⟯ (X × ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, E) X ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  have hT : Surjective T := T.surjective
  refine ⟨T.isLocalDiffeomorph_comp_diffeomorph_iff.2 hC.isLocalDiffeomorph,
    hC.injective.comp T.injective, ?_, fun p s t => ?_⟩
  · rw [H.lowGraph_reverse, H.highGraph_reverse, union_comm, ← hC.range_eq]
    exact hT.range_comp C
  · show H.flow (-t) (C (p, -s)) = C (p, -(t + s))
    rw [hC.flow_collar, neg_add]

omit hC [TopologicalSpace X] [ChartedSpace E X] in
/-- The part below the surface is that above it for the reversed flow. -/
theorem partAbove_reverse : partAbove H.reverse (timeReversed C) = partBelow H C := by
  rw [partAbove, partBelow, H.highGraph_reverse]
  refine congrArg (H.lowGraph ∪ ·) (subset_antisymm ?_ ?_)
  · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, mem_Iic.2 (neg_nonpos.2 ht)⟩, rfl⟩
  · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, mem_Ici.2 (neg_nonneg.2 ht)⟩,
      congrArg (fun u => C (p, u)) (neg_neg t)⟩

omit hC [TopologicalSpace X] [ChartedSpace E X] in
/-- The part above the surface is that below it for the reversed flow. -/
theorem partBelow_reverse : partBelow H.reverse (timeReversed C) = partAbove H C := by
  rw [partAbove, partBelow, H.lowGraph_reverse]
  refine congrArg (H.highGraph ∪ ·) (subset_antisymm ?_ ?_)
  · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, mem_Ici.2 (neg_nonneg.2 ht)⟩, rfl⟩
  · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, mem_Iic.2 (neg_nonpos.2 ht)⟩,
      congrArg (fun u => C (p, u)) (neg_neg t)⟩

/-- A point of the collar is below the surface exactly at a non-positive time. -/
theorem mem_partBelow_iff (p : X) (t : ℝ) : C (p, t) ∈ partBelow H C ↔ t ≤ 0 := by
  have hl := (hC.mem_range_iff.1 (mem_range_self (p, t))).1
  refine ⟨fun h => ?_, fun ht => .inr ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  obtain ⟨z, hz, e⟩ := h.resolve_left hl
  exact (hC.injective e ▸ hz).2

/-- A point of the collar is above the surface exactly at a non-negative time. -/
theorem mem_partAbove_iff (p : X) (t : ℝ) : C (p, t) ∈ partAbove H C ↔ 0 ≤ t := by
  have hl := (hC.mem_range_iff.1 (mem_range_self (p, t))).2
  refine ⟨fun h => ?_, fun ht => .inr ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  obtain ⟨z, hz, e⟩ := h.resolve_left hl
  exact (hC.injective e ▸ hz).2

variable (hH : H.HasBranchesToExtrema)
include hH

/-- The complement of the part above the surface. -/
theorem compl_partAbove : (partAbove H C)ᶜ = H.lowGraph ∪ C '' (univ ×ˢ Iio 0) := by
  ext x
  have hd := disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
  by_cases hx : x ∈ range C
  · obtain ⟨⟨p, t⟩, rfl⟩ := hx
    have hl := (hC.mem_range_iff.1 (mem_range_self (p, t))).1
    rw [mem_compl_iff, hC.mem_partAbove_iff, not_le]
    simp [hl, hC.injective.eq_iff]
  · have hi : ∀ S, x ∉ C '' S := fun S h => hx (image_subset_range _ _ h)
    rw [hC.mem_range_iff, not_and_or, not_not, not_not] at hx
    simp only [partAbove, mem_compl_iff, mem_union, hi, or_false]
    exact ⟨hx.resolve_right, fun h h' => hd h h'⟩

/-- The part below the surface is closed. -/
theorem isClosed_partBelow [CompactSpace X] : IsClosed (partBelow H C) := by
  have hl := LinearZeroFlow.isCompact_lowGraph hH
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hx'
  obtain ⟨U, V, hU, hV, hlU, hxV, hd⟩ := SeparatedNhds.of_isCompact_isCompact hl
    (isCompact_singleton (x := x)) (disjoint_singleton_right.2 fun h => hx' (.inl h))
  have hK : IsCompact (range fun p => C (p, 0)) :=
    isCompact_range (hC.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨R, hR⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH hU hlU hK
    (disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩
      exact (hC.mem_range_iff.1 (mem_range_self _)).2))
  have hsub : partBelow H C ⊆ U ∪ C '' (univ ×ˢ Icc (-R) 0) := by
    rintro y (hy | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact .inl (hlU hy)
    · rcases le_total t (-R) with h | h
      · left
        have := hR (-t) (by linarith) ⟨p, rfl⟩
        rwa [neg_neg, hC.flow_eq] at this
      · exact .inr ⟨_, ⟨mem_univ _, h, ht⟩, rfl⟩
  have hc : IsClosed (C '' (univ ×ˢ Icc (-R) 0)) :=
    ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  have := closure_mono hsub hx
  rw [closure_union, hc.closure_eq] at this
  rcases this with h | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
  · exact disjoint_left.1 (hd.closure_left hV) h (hxV rfl)
  · exact hx' ((hC.mem_partBelow_iff p t).2 ht.2)

/-- The part above the surface is closed. -/
theorem isClosed_partAbove [CompactSpace X] : IsClosed (partAbove H C) := by
  rw [← partBelow_reverse]
  exact hC.reverse.isClosed_partBelow hH.reverse

/-- The sides of the surface are those of a cut of the flow. -/
theorem exists_isCutBy [CompactSpace X] : ∃ k : M.carrier → ℝ, H.IsCutBy k ∧
    {x | k x ≤ 0} = partBelow H C ∧ {x | 0 ≤ k x} = partAbove H C := by
  have hN := hC.isClosed_partBelow hH
  have hopen : IsOpen (H.lowGraph ∪ C '' (univ ×ˢ Iio 0)) :=
    hC.compl_partAbove hH ▸ (hC.isClosed_partAbove hH).isOpen_compl
  have hsub : H.lowGraph ∪ C '' (univ ×ˢ Iio 0) ⊆ partBelow H C :=
    union_subset_union_right _ (image_mono (prod_mono_right Iio_subset_Iic_self))
  obtain ⟨k, hk, hkN⟩ := Bridge.exists_isFlowCut_eq H.isFlow hN fun x hx => by
    obtain ⟨z, rfl⟩ : x ∈ range C := by
      have hx' := hN.frontier_eq ▸ hx
      refine hC.mem_range_iff.2
        ⟨fun h => hx'.2 (mem_interior.2 ⟨_, hsub, hopen, .inl h⟩), fun h => ?_⟩
      rcases hx'.1 with h' | ⟨z, -, rfl⟩
      · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) h' h
      · exact (hC.mem_range_iff.1 (mem_range_self z)).2 h
    have : Nonempty X := ⟨z.1⟩
    refine ⟨range C, hC.isLocalDiffeomorph.isOpen_range, mem_range_self z,
      fun y => (coords C y).2, fun y hy => (contMDiffAt_snd.comp y
        (hC.contMDiffAt_coords hy)).contMDiffWithinAt, fun y hy => ⟨?_, fun _ => ?_⟩⟩
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      simp only [hC.coords_collar]
      exact hC.mem_partBelow_iff p t
    · have h1 := Bridge.hasDerivAt_orbit H.isFlow ((contMDiffAt_snd.comp y
        (hC.contMDiffAt_coords hy)).mdifferentiableAt (by simp))
      have h2 : HasDerivAt (fun s => (coords C (H.flow s y)).2) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).add_const (coords C y).2).congr_of_eventuallyEq
          (.of_forall fun s => congrArg Prod.snd (hC.coords_flow hy s))
      exact (h1.unique h2).symm ▸ one_pos
  have hle : ∀ x, k x ≤ 0 ↔ x ∈ partBelow H C := fun x => (Set.ext_iff.1 hkN x).symm
  have hflow : ∀ x, Tendsto (fun s => H.flow s x) (𝓝[>] 0) (𝓝 x) := fun x =>
    tendsto_nhdsWithin_of_tendsto_nhds ((H.isFlow.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto' 0 x (H.isFlow.map_zero x))
  refine ⟨k, ⟨hk, fun i p hp => ?_⟩, hkN.symm, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h0 := hk.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp)
    rw [← h0.le_iff_lt, hle]
    refine ⟨fun h => ?_, fun h => .inl (mem_lowGraph_of_mem_zeros hp h)⟩
    by_contra! hi
    have hh := mem_highGraph_of_mem_zeros hp hi
    rcases h with h | ⟨z, -, rfl⟩
    · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) h hh
    · exact (hC.mem_range_iff.1 (mem_range_self z)).2 hh
  · by_contra hx'
    rw [← mem_compl_iff, hC.compl_partAbove hH] at hx'
    obtain ⟨s, hs, hs0⟩ := ((hflow x).eventually (hopen.mem_nhds hx') |>.and
      self_mem_nhdsWithin).exists
    exact ((hle _).2 (hsub hs)).not_gt (hk.pos_of_lt H.isFlow (s := 0)
      (by rwa [H.isFlow.map_zero]) hs0)
  · by_contra hx'
    have hneg : k x < 0 := not_le.1 hx'
    have hb := (hle x).1 hneg.le
    rcases hx with hx | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    · rcases hb with h | ⟨z, -, rfl⟩
      · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) h hx
      · exact (hC.mem_range_iff.1 (mem_range_self z)).2 hx
    · obtain ⟨s, hs, hs0⟩ := (((hk.contMDiff.continuous.tendsto _).comp (hflow _)).eventually
        (eventually_lt_nhds hneg) |>.and self_mem_nhdsWithin).exists
      have : H.flow s (C (p, t)) ∈ partBelow H C := (hle _).1 hs.le
      rw [hC.flow_collar, hC.mem_partBelow_iff] at this
      exact absurd this (not_le.2 (add_pos_of_pos_of_nonneg hs0 ht))

/-- **The surface between the graphs is a Heegaard surface**, whose genus is that of the flow. -/
theorem isHeegaardSplitting [CompactSpace X] [ConnectedSpace M.carrier] {g : ℕ}
    (hg : H.genus = g) : Manifold3.IsHeegaardSplitting g (partBelow H C) (partAbove H C) := by
  obtain ⟨k, hk, h1, h2⟩ := hC.exists_isCutBy hH
  exact h1 ▸ h2 ▸ isHeegaardSplitting_of_isCutBy hk hH hg

end IsFlowCollar

end FurtherProofs.TautFoliation

end
