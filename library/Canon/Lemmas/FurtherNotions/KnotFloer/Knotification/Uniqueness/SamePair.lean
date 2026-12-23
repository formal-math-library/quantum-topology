/-
One-handles between the same components of a link.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.MoveFoot
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.SameBalls

/-!
# One-handles between the same components

Two one-handles between the same two components of a link give the same result.

## Main results

* `FurtherNotions.KnotFloer.IsOrientedNecks.exists_carriesPair_of_range_subset`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace N'] [ChartedSpace V3 N'] [IsManifold (𝓡 3) ∞ N'] {l l₁ l₂ : ℕ} {ι : Type*}
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l}
  {o₁ : Manifold.Orientation (𝓡 3) N} {L₁ : Knot.Link (𝓡 3) N l₁} {i : N → M}
  {o₂ : Manifold.Orientation (𝓡 3) N'} {L₂ : Knot.Link (𝓡 3) N' l₂} {i' : N' → M}

namespace IsOrientedNecks

/-- The first balls are feet for the opposite orientation. -/
theorem isFoot {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M} (h : IsOrientedNecks o L o₁ L₁ i G b)
    (j : ι) : IsFoot (-o) L (b j true) where
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt_ball j true 0 (mem_ball_self one_pos)
  preservesAt := h.preservesAt_ball j true 0 (mem_ball_self one_pos)
  mem_carrier_iff := by
    filter_upwards [ball_mem_nhds (0 : V3) one_pos] with y hy using h.ball_mem_link j true y hy
  runsAlong := h.runsAlong_ball j true

/-- One-handles between the same components, in the same order. -/
private theorem exists_carriesPair_of_forall_mem [Nonempty N'] {G : Unit → ℝ × S2 → N}
    {b : Unit → Bool → V3 → M} {G' : Unit → ℝ × S2 → N'} {b' : Unit → Bool → V3 → M}
    (h : IsOrientedNecks o L o₁ L₁ i G b) (h' : IsOrientedNecks o L o₂ L₂ i' G' b')
    {c : Bool → Fin l} (hc : c true ≠ c false) (hb : ∀ k, b () k 0 ∈ range (L (c k)))
    (hb' : ∀ k, b' () k 0 ∈ range (L (c k))) : ∃ φ, CarriesPair o₁ L₁ o₂ L₂ φ := by
  have := L.t2Space
  have h0 : flip 0 0 = 0 := map_zero _
  -- each foot is moved away from the other component
  obtain ⟨Ψ, hΨ, hΨb⟩ := (h.isFoot ()).exists_move (h'.isFoot ()) (hb true) (hb' true)
    (L.isCompact_range (c false)).isClosed.isOpen_compl
    (L.pairwise_disjoint_range hc).subset_compl_right
  obtain ⟨C, hC, hCO, hΨC⟩ := hΨ.exists_isClosed
  have h₁ := h.map hΨ.toCarriesPair.of_neg
  have hb₁ : Ψ (b () false 0) = b () false 0 := hΨC _ fun h => hCO h (hb false)
  obtain ⟨Ψ', hΨ', hΨb'⟩ := (h₁.swap.isFoot ()).exists_move (h'.swap.isFoot ()) (c := c false)
    (by simpa [h0, hb₁] using hb false) (by simpa [h0] using hb' false)
    (L.isCompact_range (c true)).isClosed.isOpen_compl
    (L.pairwise_disjoint_range hc.symm).subset_compl_right
  obtain ⟨C', hC', hCO', hΨC'⟩ := hΨ'.exists_isClosed
  refine (h₁.map hΨ'.toCarriesPair.of_neg).exists_carriesPair_of_eventuallyEq h' fun j k => ?_
  cases k
  · have h2 : Tendsto (flip 0) (𝓝 0) (𝓝 0) := (flip 0).continuous.tendsto' _ _ h0
    have hff : ∀ y, flip 0 (flip 0 y) = y := fun y => PiLp.ext fun m => by
      by_cases hm : m = 0 <;> simp [hm]
    filter_upwards [h2.eventually hΨb'] with y hy
    simpa [hff] using hy
  · have h2 := (h'.isFoot ()).isLocalDiffeomorphAt.contMDiffAt.continuousAt
    filter_upwards [hΨb, h2.eventually_mem (hC'.isOpen_compl.mem_nhds fun h => hCO' h (hb' true))]
      with y hy hy'
    exact (congrArg Ψ' hy).trans (hΨC' _ hy')

/-- **One-handles between the same components** of a link give the same result. -/
theorem exists_carriesPair_of_range_subset [Nonempty N'] {G : Unit → ℝ × S2 → N}
    {b : Unit → Bool → V3 → M} {G' : Unit → ℝ × S2 → N'} {b' : Unit → Bool → V3 → M}
    (h : IsOrientedNecks o L o₁ L₁ i G b) (h' : IsOrientedNecks o L o₂ L₂ i' G' b')
    {c c' : Bool → Fin l} (hc : Injective c') (hb : ∀ k, b () k 0 ∈ range (L (c k)))
    (hb' : ∀ k, b' () k 0 ∈ range (L (c' k))) (hcc : range c' ⊆ range c) :
    ∃ φ, CarriesPair o₁ L₁ o₂ L₂ φ := by
  obtain ⟨j, hj⟩ := hcc ⟨true, rfl⟩
  obtain ⟨k, hk⟩ := hcc ⟨false, rfl⟩
  have hne : c j ≠ c k := fun e => Bool.false_ne_true (hc (hk.symm.trans (e.symm.trans hj)))
  have hc' := hc.ne Bool.false_ne_true.symm
  cases j <;> cases k
  · exact (hne rfl).elim
  · refine h.swap.exists_carriesPair_of_forall_mem h' hc' (fun k => ?_) hb'
    show b () (!k) (flip 0 0) ∈ _
    rw [map_zero]
    cases k
    exacts [hk ▸ hb true, hj ▸ hb false]
  · refine h.exists_carriesPair_of_forall_mem h' hc' (fun k => ?_) hb'
    cases k
    exacts [hk ▸ hb false, hj ▸ hb true]
  · exact (hne rfl).elim

end IsOrientedNecks

end FurtherNotions.KnotFloer
