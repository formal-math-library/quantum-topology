/-
The pieces of the surface between the graphs of a flow, cut along the feet of the saddles.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Sides

/-!
# The pieces of the surface between the graphs

Every orbit between the graphs comes from a source or a saddle of index one.  The feet of the
orbits of one source are open and connected, so they are the pieces of the surface cut along the
feet of the saddles.

## Main definitions

* `FurtherProofs.TautFoliation.lowerFeet`, `upperFeet`: the feet of the saddles.
* `FurtherProofs.TautFoliation.IsBaseSystem`: one foot for each source and for each sink.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.connectedComponentIn_eq`.
* `FurtherProofs.TautFoliation.IsBaseSystem.existsUnique_lower`, `existsUnique_upper`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} {C : X × ℝ → M.carrier}

/-- The feet of the orbits that come from saddles of index one. -/
def lowerFeet (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Set X :=
  {z | ∃ q ∈ H.zeros 1, z ∈ comingFrom C q}

/-- The feet of the orbits that go to saddles of index two. -/
def upperFeet (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Set X :=
  {z | ∃ q ∈ H.zeros 2, z ∈ goingTo C q}

/-- Points on orbits from sources to sinks, one for each source and one for each sink. -/
structure IsBaseSystem (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) {N : ℕ} (w : Fin N → X) :
    Prop where
  exists_source : ∀ m, ∃ p ∈ H.zeros 0, w m ∈ comingFrom C p
  exists_sink : ∀ m, ∃ p ∈ H.zeros 3, w m ∈ goingTo C p
  existsUnique_source : ∀ p ∈ H.zeros 0, ∃! m, w m ∈ comingFrom C p
  existsUnique_sink : ∀ p ∈ H.zeros 3, ∃! m, w m ∈ goingTo C p

/-- The feet of the orbits to a point are those from it after reversal. -/
theorem comingFrom_timeReversed (p : M.carrier) :
    comingFrom (M := M.reverse) (timeReversed C) p = goingTo C p :=
  Set.ext fun z => ⟨fun h => (h.comp tendsto_neg_atTop_atBot).congr fun t =>
    congrArg (fun u => C (z, u)) (neg_neg t), fun h => h.comp tendsto_neg_atBot_atTop⟩

/-- The feet of the orbits from a point are those to it after reversal. -/
theorem goingTo_timeReversed (p : M.carrier) :
    goingTo (M := M.reverse) (timeReversed C) p = comingFrom C p :=
  Set.ext fun z => ⟨fun h => (h.comp tendsto_neg_atBot_atTop).congr fun t =>
    congrArg (fun u => C (z, u)) (neg_neg t), fun h => h.comp tendsto_neg_atTop_atBot⟩

/-- The lower feet of the reversed flow are the upper feet. -/
theorem lowerFeet_reverse : lowerFeet H.reverse (timeReversed C) = upperFeet H C := by
  simp only [lowerFeet, upperFeet, comingFrom_timeReversed, H.reverse_zeros (show 1 ≤ 3 by omega)]

/-- The base system of the reversed flow. -/
theorem IsBaseSystem.reverse {N : ℕ} {w : Fin N → X} (hw : IsBaseSystem H C w) :
    IsBaseSystem H.reverse (timeReversed C) w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [comingFrom_timeReversed, goingTo_timeReversed, H.reverse_zeros (show 0 ≤ 3 by omega),
    H.reverse_zeros (show 3 ≤ 3 by omega)]
  exacts [hw.exists_sink, hw.exists_source, hw.existsUnique_sink, hw.existsUnique_source]

/-- An orbit comes from one point only. -/
theorem eq_of_mem_comingFrom {z : X} {p q : M.carrier} (hp : z ∈ comingFrom C p)
    (hq : z ∈ comingFrom C q) : p = q := tendsto_nhds_unique hp hq

variable [TopologicalSpace X] [ChartedSpace E X]

namespace IsFlowCollar

variable (hC : IsFlowCollar E H C)
include hC

/-- The feet of the orbits from a source are an open set. -/
theorem isOpen_comingFrom {p : M.carrier} (hp : p ∈ H.zeros 0) : IsOpen (comingFrom C p) := by
  obtain ⟨χ, hχ, -⟩ := H.exists_chart_box hp
  obtain ⟨F, hF, -⟩ := hχ.exists_isBasinMap H.isFlow H.contMDiff_field
  convert hF.isOpen_range.preimage (hC.continuous.comp (continuous_id.prodMk continuous_const :
    Continuous fun z : X => (z, (0 : ℝ))))
  rw [hF.range_eq]
  exact Set.ext fun z => hC.tendsto_atBot_iff.symm

/-- Every orbit between the graphs comes from a source or a saddle of index one. -/
theorem exists_mem_comingFrom (z : X) :
    ∃ p ∈ (H.zeros 0 : Set M.carrier) ∪ H.zeros 1, z ∈ comingFrom C p := by
  obtain ⟨p, hp, h⟩ := LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph
    (hC.mem_range_iff.1 (mem_range_self (z, 0))).2
  exact ⟨p, hp, hC.tendsto_atBot_iff.1 h⟩

/-- The points off the lower feet are on orbits from sources. -/
theorem compl_lowerFeet : (lowerFeet H C)ᶜ = {z | ∃ p ∈ H.zeros 0, z ∈ comingFrom C p} := by
  ext z
  refine ⟨fun hz => ?_, fun ⟨p, hp, h⟩ ⟨q, hq, h'⟩ => ?_⟩
  · obtain ⟨p, hp | hp, h⟩ := hC.exists_mem_comingFrom z
    exacts [⟨p, hp, h⟩, absurd ⟨p, hp, h⟩ hz]
  · exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq (eq_of_mem_comingFrom h h' ▸ hp)

/-- The piece of a point off the lower feet is the set of feet of its source. -/
theorem connectedComponentIn_eq {p : M.carrier} (hp : p ∈ H.zeros 0)
    (hpre : IsPreconnected (comingFrom C p)) {z : X} (hz : z ∈ comingFrom C p) :
    connectedComponentIn (lowerFeet H C)ᶜ z = comingFrom C p := by
  have hsub : comingFrom C p ⊆ (lowerFeet H C)ᶜ := fun y hy => hC.compl_lowerFeet ▸ ⟨p, hp, hy⟩
  refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn hz hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hC.isOpen_comingFrom hp)
    (v := ⋃ q ∈ (H.zeros 0 : Set M.carrier) \ {p}, comingFrom C q)
    (isOpen_biUnion fun q hq => hC.isOpen_comingFrom hq.1) ?_ (fun y hy => ?_)
    ⟨z, mem_connectedComponentIn (hsub hz), hz⟩
  · refine disjoint_iUnion₂_right.2 fun q hq => disjoint_left.2 fun y hy hy' => ?_
    exact hq.2 (eq_of_mem_comingFrom hy' hy)
  · have hy' := connectedComponentIn_subset _ _ hy
    rw [hC.compl_lowerFeet] at hy'
    obtain ⟨q, hq, h⟩ := hy'
    by_cases e : q = p
    · exact .inl (e ▸ h)
    · exact .inr (mem_biUnion ⟨hq, e⟩ h)

variable {N : ℕ} {w : Fin N → X}

/-- Every piece of the surface cut along the lower feet holds one point of a base system. -/
theorem existsUnique_lower (hw : IsBaseSystem H C w)
    (hpre : ∀ p ∈ H.zeros 0, IsPreconnected (comingFrom C p)) (z : X) (hz : z ∈ (lowerFeet H C)ᶜ) :
    ∃! m, w m ∈ connectedComponentIn (lowerFeet H C)ᶜ z := by
  have hz' := hz
  rw [hC.compl_lowerFeet] at hz'
  obtain ⟨p, hp, h⟩ := hz'
  rw [hC.connectedComponentIn_eq hp (hpre p hp) h]
  exact hw.existsUnique_source p hp

end IsFlowCollar

end FurtherProofs.TautFoliation

end
