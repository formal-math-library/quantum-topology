/-
The crossings of a flow with boxes which are not transverse keep off the regions of the basepoints.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.FeetFunction
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ToRims

/-!
# Crossings without crossing boxes

The feet of the orbits between saddles at which the discs are not transverse form a closed set.  For
a flow with boxes it misses the closures of the regions under the middle discs, so the discs can be
made transverse by a change that keeps off these regions.

## Main definitions

* `FurtherProofs.TautFoliation.unboxedFeet`: the feet of the crossings without crossing box.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.isClosed_unboxedFeet`
* `FurtherProofs.TautFoliation.exists_isClosed_of_disjoint`
* `RimField.FlowBoxes.disjoint_unboxedFeet`
-/

noncomputable section

open Set Filter Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {X : Type} {C : X × ℝ → M.carrier}

/-- The feet of the orbits between saddles at which there is no crossing box. -/
def unboxedFeet (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) : Set X :=
  {z | ∃ q ∈ H.zeros 1, ∃ q' ∈ H.zeros 2, z ∈ comingFrom C q ∧ z ∈ goingTo C q' ∧
    ∀ r e, ¬IsCrossingBox H q q' (C (z, r)) e}

variable [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- **The crossings without crossing box are closed.** -/
theorem IsFlowCollar.isClosed_unboxedFeet [T2Space X]
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) (hH : H.HasBranchesToExtrema) :
    IsClosed (unboxedFeet H C) := by
  have hlow := hC.isClosed_lowerFeet hH
  have hupp := lowerFeet_reverse (C := C) ▸ hC.reverse.isClosed_lowerFeet hH.reverse
  have hsub : unboxedFeet H C ⊆ lowerFeet H C ∩ upperFeet H C :=
    fun z ⟨q, hq, q', hq', h1, h2, _⟩ => ⟨⟨q, hq, h1⟩, q', hq', h2⟩
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨⟨q, hq, h1⟩, q', hq', h2⟩ := closure_minimal hsub (hlow.inter hupp) hz
  by_contra h0
  have h3 : ∃ r e, IsCrossingBox H q q' (C (z, r)) e := by
    by_contra! h3
    exact h0 ⟨q, hq, q', hq', h1, h2, h3⟩
  obtain ⟨r, e, he⟩ := h3
  obtain ⟨c, -, hzc, hc0, hc1, hc2⟩ := hC.exists_chart hq hq' he
  obtain ⟨y, hyc, hy⟩ := mem_closure_iff.1 hz c.source c.open_source hzc
  have h4 : c y = c z := by
    rw [hc0]
    ext k
    fin_cases k
    · exact (hc2 y hyc).1 (hsub hy).2
    · exact (hc1 y hyc).1 (hsub hy).1
  exact h0 (c.injOn hyc hzc h4 ▸ hy)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- A closed set off the crossings without crossing box has a closed neighbourhood in which all
crossings have boxes, and outside of which one is near those without. -/
theorem exists_isClosed_of_disjoint [NormalSpace X] (hQ : IsClosed (unboxedFeet H C)) {K O : Set X}
    (hK : IsClosed K) (hd : Disjoint K (unboxedFeet H C)) (hO : IsOpen O)
    (hQO : unboxedFeet H C ⊆ O) : ∃ S : Set X, IsClosed S ∧ K ⊆ interior S ∧ Sᶜ ⊆ O ∧
      ∀ z ∈ S, ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, z ∈ comingFrom C q → z ∈ goingTo C q' →
        ∃ r e, IsCrossingBox H q q' (C (z, r)) e := by
  obtain ⟨U, hU, hQU, hUO⟩ := normal_exists_closure_subset hQ (hO.inter hK.isOpen_compl)
    fun z hz => ⟨hQO hz, disjoint_right.1 hd hz⟩
  refine ⟨Uᶜ, hU.isClosed_compl, fun z hz => ?_, ?_, fun z hz q hq q' hq' h1 h2 => ?_⟩
  · rw [interior_compl]
    exact fun h => (hUO h).2 hz
  · rw [compl_compl]
    exact fun z hz => (hUO (subset_closure hz)).1
  · by_contra! h3
    exact hz (hQU ⟨q, hq, q', hq', h1, h2, h3⟩)

namespace RimField.FlowBoxes

variable {N : ℕ} {B : FlowBoxes M.carrier N}

omit [IsManifold (𝓡 2) ∞ X] in
/-- **The closures of the regions under the middle discs** contain no crossing without box. -/
theorem disjoint_unboxedFeet (h : B.Settles) (h' : B.reverse.Settles) (hl : B.HasLines)
    (hl' : B.reverse.HasLines)
    (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x)
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) (toLinearZeroFlow h h') C) (i : Fin N) :
    Disjoint (closure (B.middleFeet C i (Metric.ball 0 1)))
      (unboxedFeet (toLinearZeroFlow h h') C) := by
  rw [disjoint_left]
  rintro z hz ⟨q, hq, q', hq', h1, h2, h3⟩
  obtain ⟨v, hv, h4⟩ := norm_eq_one_of_unitBall hC (mem_unitBall_of_mem_closure hC hz)
    ⟨q, hq, h1⟩ ⟨q', hq', h2⟩ 0
  have h0 := turning_ne_zero h h' hC hv ⟨_, h4⟩
  obtain ⟨u, w, w', hu, rfl⟩ := exists_isRimOrbit (B.isTurning i) hv h0
  obtain ⟨e, he, -⟩ := exists_isCrossingBox h h' hl hl' (ho i) hu (mul_self_pos.2 h0)
  have h5 := tendsto_rim (toLinearZeroFlow h h').isFlow i hu
  rw [← h4] at h5 he
  rw [← tendsto_nhds_unique (hC.tendsto_atBot_iff.2 h1) h5.1,
    ← tendsto_nhds_unique (hC.tendsto_atTop_iff.2 h2) h5.2] at he
  exact h3 0 e he

end RimField.FlowBoxes

end FurtherProofs.TautFoliation

end
