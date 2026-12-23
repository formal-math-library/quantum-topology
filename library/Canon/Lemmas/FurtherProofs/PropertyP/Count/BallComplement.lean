/-
Disjoint balls do not separate a connected space.
-/
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.Topology.DiffOfCollar

/-!
# The complement of disjoint balls

## Main result

* `FurtherProofs.PropertyP.isPreconnected_compl_iUnion_image_closedBall`
-/

open Set Metric Topology

namespace FurtherProofs.PropertyP

/-- **Disjoint balls** do not separate a connected space. -/
theorem isPreconnected_compl_iUnion_image_closedBall {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] (hV : 1 < Module.rank ℝ V) {X : Type*} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] {ι : Type*} [Finite ι] {i : ι → V → X}
    (hi : ∀ k, IsOpenEmbedding (i k))
    (hd : Pairwise fun k l => Disjoint (i k '' ball 0 1) (i l '' ball 0 1)) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) : IsPreconnected (⋃ k, i k '' closedBall 0 r)ᶜ := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, IsPreconnected (⋃ k ∈ s, i k '' closedBall 0 r)ᶜ by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq]
    have hB : IsClosed (i a '' closedBall 0 r) :=
      ((isCompact_closedBall 0 r).image (hi a).continuous).isClosed
    refine ih.diff_of_collar (O := i a '' ball 0 1) (A := i a '' {x | r < ‖x‖ ∧ ‖x‖ < 1})
      ((hi a).isOpenMap _ isOpen_ball) ?_ ((Schoenflies.isPreconnected_shell hV hr).image _
        (hi a).continuous.continuousOn) ?_ ?_
    · rw [hB.closure_eq]
      exact image_mono (closedBall_subset_ball hr1)
    · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
      refine ⟨fun h => ?_, fun ⟨u, hu, h⟩ => ?_⟩
      · obtain ⟨k, hk, h1⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd fun h : a = k => has (h ▸ hk)) ⟨v, by simpa using hv1, rfl⟩
          (image_mono (closedBall_subset_ball hr1) h1)
      · rw [(hi a).injective h, mem_closedBall_zero_iff] at hu
        exact hv.not_ge hu
    · rintro _ ⟨⟨v, hv, rfl⟩, -⟩
      rcases le_or_gt ‖v‖ r with h | h
      · exact .inl ⟨v, by simpa using h, rfl⟩
      · exact .inr ⟨v, ⟨h, by simpa using hv⟩, rfl⟩

end FurtherProofs.PropertyP
