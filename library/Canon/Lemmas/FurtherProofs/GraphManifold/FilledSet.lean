/-
Compact sets of the plane with the bounded components of their complement filled in.
-/
import Canon.Lemmas.Jordan.Components
import Canon.Lemmas.Jordan.PairSeparation
import Canon.Lemmas.Surface.PlaneDiscs

/-!
# Filled sets of the plane

A compact set of the plane is filled when the bounded components of its complement are added.  The
filled set is compact.  If the given set is connected, the filled set is connected too, and it has
arbitrarily small bounded open neighbourhoods that are simply connected.

## Main definitions

* `GraphManifold.filled`: the filled set.

## Main results

* `GraphManifold.notMem_filled_of_log`: a point outside the set is not in the filled set if the
  distance vector to it has a continuous logarithm on the set.
* `GraphManifold.exists_simplyConnected_nhds_filled`: simply connected neighbourhoods.
-/

open Set

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The *filled* set of `K`: the set `K` with the bounded components of its complement. -/
def filled (K : Set ℂ) : Set ℂ := {z | Bornology.IsBounded (connectedComponentIn Kᶜ z)}

variable {K : Set ℂ}

/-- The points that are not filled in are those of the unbounded component of the complement. -/
theorem compl_filled (K : Set ℂ) : (filled K)ᶜ = Jordan.outside K := by
  refine Subset.antisymm (fun z hz => ⟨fun hzK => hz ?_, hz⟩) fun z hz => hz.2
  rw [filled, mem_ofPred_eq, connectedComponentIn_eq_empty (notMem_compl_iff.2 hzK)]
  exact Bornology.isBounded_empty

/-- The filled set contains the set. -/
theorem subset_filled (K : Set ℂ) : K ⊆ filled K :=
  compl_subset_compl.1 (compl_filled K ▸ Jordan.outside_subset_compl)

/-- The filled set of a compact set is compact. -/
theorem isCompact_filled (hK : IsCompact K) : IsCompact (filled K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ ?_
  · rw [← isOpen_compl_iff, compl_filled]
    exact Jordan.isOpen_outside hK.isClosed
  · rw [← compl_subset_compl, compl_filled]
    exact Jordan.compl_closedBall_subset_outside hR

/-- The filled set of a compact connected set is connected. -/
theorem isConnected_filled (hK : IsCompact K) (hc : IsConnected K) : IsConnected (filled K) := by
  obtain ⟨c, hcK⟩ := hc.nonempty
  refine ⟨⟨c, subset_filled K hcK⟩, isPreconnected_of_forall c fun z hz => ?_⟩
  by_cases hzK : z ∈ K
  · exact ⟨K, subset_filled K, hcK, hzK, hc.isPreconnected⟩
  set U := connectedComponentIn Kᶜ z
  have hzU : z ∈ U := mem_connectedComponentIn hzK
  obtain ⟨x, hx⟩ : (frontier U).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← isClopen_iff_frontier_eq_empty, isClopen_iff]
    rintro (h | h)
    · exact (h ▸ hzU : z ∈ (∅ : Set ℂ))
    · exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hz)
  have hU : U ⊆ filled K := fun w hw => by
    rw [filled, mem_ofPred_eq, ← connectedComponentIn_eq hw]
    exact hz
  refine ⟨K ∪ closure U, union_subset (subset_filled K) ?_, .inl hcK, .inr (subset_closure hzU),
    hc.isPreconnected.union x (Jordan.frontier_connectedComponentIn_compl_subset hK.isClosed z hx)
      (frontier_subset_closure hx) isPreconnected_connectedComponentIn.closure⟩
  exact closure_minimal hU (isCompact_filled hK).isClosed

/-- A connected set that leaves the filled set meets the given set. -/
theorem inter_nonempty_of_mem_filled {C : Set ℂ} (hC : IsPreconnected C) {a b : ℂ} (ha : a ∈ C)
    (hb : b ∈ C) (haK : a ∈ filled K) (hbK : b ∉ filled K) : (C ∩ K).Nonempty := by
  by_contra h
  have hCK : C ⊆ Kᶜ := fun x hx hxK => h ⟨x, hx, hxK⟩
  refine hbK ?_
  rw [filled, mem_ofPred_eq, ← connectedComponentIn_eq (hC.subset_connectedComponentIn ha hCK hb)]
  exact haK

/-- A point off a compact set is not filled in if the distance vector to it has a continuous
logarithm on the set. -/
theorem notMem_filled_of_log (hK : IsCompact K) {z : ℂ} (hz : z ∉ K) {L : ℂ → ℂ}
    (hL : ContinuousOn L K) (h : ∀ v ∈ K, Complex.exp (L v) = v - z) : z ∉ filled K := fun hzK =>
  one_ne_zero <| Jordan.eq_zero_of_hasLogOn_zpow_mul hK hz hzK (h := fun _ => 1) (d := 1)
    continuousOn_const (fun _ _ => one_ne_zero) ⟨L, hL, fun v hv => by simp [h v hv]⟩

/-- **The filled set of a compact connected set has small neighbourhoods which are simply
connected.** -/
theorem exists_simplyConnected_nhds_filled (hK : IsCompact K) (hc : IsConnected K) {W : Set ℂ}
    (hW : IsOpen W) (hKW : filled K ⊆ W) :
    ∃ D, IsOpen D ∧ filled K ⊆ D ∧ D ⊆ W ∧ Bornology.IsBounded D ∧ SimplyConnectedSpace D := by
  obtain ⟨R, hR0, hR⟩ := (isCompact_filled hK).isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨k, hk⟩ := hc.nonempty
  have hout : Metric.sphere (0 : ℂ) R ∪ Metric.closedBall 0 R \ W ⊆ Jordan.outside K := by
    rw [← compl_filled]
    exact union_subset (fun z hz h => (Metric.mem_ball.1 (hR h)).ne hz) fun z hz h => hz.2 (hKW h)
  obtain ⟨L, hL, hLc, hsub, hLK⟩ := Jordan.exists_isCompact_isPreconnected_superset
    (Jordan.isOpen_outside hK.isClosed) (Jordan.isPreconnected_outside hK)
    ((isCompact_sphere 0 R).union ((isCompact_closedBall 0 R).diff hW)) hout
  -- the closed connected set whose complement is used
  set C : Set ℂ := (Metric.ball 0 R)ᶜ ∪ L
  have hC : IsClosed C := Metric.isOpen_ball.isClosed_compl.union hL.isClosed
  have hR1 : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by simp [hR0.le]
  have hR2 : (R : ℂ) ∈ (Metric.ball (0 : ℂ) R)ᶜ := fun h => (Metric.mem_ball.1 h).ne hR1
  have hCc : IsPreconnected C := by
    refine IsPreconnected.union (R : ℂ) hR2 (hsub (.inl hR1)) ?_ hLc
    rw [← interior_closedBall (0 : ℂ) hR0.ne', ← closure_compl]
    exact (Jordan.isPreconnected_compl_closedBall 0 R).closure
  have hKC : filled K ⊆ Cᶜ := fun z hz h => h.elim (fun h => h (hR hz)) fun h =>
    (compl_filled K ▸ hLK h : z ∈ (filled K)ᶜ) hz
  have hsubC : connectedComponentIn Cᶜ k ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hCb : Cᶜ ⊆ Metric.ball 0 R := fun z hz => by_contra fun h => hz (.inl h)
  have hkC : k ∈ Cᶜ := hKC (subset_filled K hk)
  have hb : Bornology.IsBounded (connectedComponentIn Cᶜ k) :=
    Metric.isBounded_ball.subset (hsubC.trans hCb)
  refine ⟨connectedComponentIn Cᶜ k, hC.isOpen_compl.connectedComponentIn,
    (isConnected_filled hK hc).isPreconnected.subset_connectedComponentIn (subset_filled K hk) hKC,
    fun z hz => by_contra fun h => hsubC hz (.inr (hsub (.inr
      ⟨Metric.ball_subset_closedBall (hCb (hsubC hz)), h⟩))), hb, ?_⟩
  obtain ⟨ψ, hψ, hr⟩ := Surface.exists_isOpenEmbedding_range_eq
    hC.isOpen_compl.connectedComponentIn (isConnected_connectedComponentIn_iff.2 hkC) hb
    (Surface.isPreconnected_compl_connectedComponentIn hC hCc ⟨_, .inl hR2⟩ k)
  have := (hψ.isEmbedding.toHomeomorph.trans (.setCongr hr)).symm.contractibleSpace
  infer_instance

end FurtherProofs.GraphManifold
