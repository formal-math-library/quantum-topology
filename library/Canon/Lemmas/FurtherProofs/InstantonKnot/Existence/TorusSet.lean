/-
The solid tori of a holonomy perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift

/-!
# The solid tori of a holonomy perturbation

The loops of a perturbation sweep out finitely many compact solid tori of regular points.  So all
of them lie in a closed set which does not meet the singular set.

## Main results

* `FurtherProofs.InstantonKnot.exists_isClosed_allAvoid`: such a closed set exists.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The solid tori of one datum lie in a closed set of regular points. -/
private theorem exists_isClosed_avoids (D : CylinderDatum A U w) :
    ∃ B : Set M, IsClosed B ∧ Disjoint B S ∧ Avoids D Bᶜ := by
  refine ⟨⋃ k, (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q k p.1 p.2) ''
    (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1), (isCompact_iUnion fun k =>
      (isCompact_Icc.prod (isCompact_closedBall 0 1)).image (D.contMDiff_q k).continuous).isClosed,
    disjoint_left.2 fun x hx => ?_, fun k t y hy h => h ?_⟩
  · obtain ⟨k, ⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 hx
    exact D.regular_q k t y (mem_closedBall_zero_iff.1 hy)
  · obtain ⟨s, hs, hst⟩ := (D.periodic_q k y).exists_mem_Ico₀ (by positivity) t
    exact mem_iUnion.2 ⟨k, (s, y), ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 hy⟩, hst.symm⟩

/-- **The solid tori of a perturbation** lie in a closed set of regular points. -/
theorem exists_isClosed_allAvoid (π : InstantonWeb.Perturbation A U w) :
    ∃ B : Set M, IsClosed B ∧ Disjoint B S ∧ AllAvoid π Bᶜ := by
  induction π with
  | nil => exact ⟨∅, isClosed_empty, empty_disjoint S, trivial⟩
  | cons t π ih =>
    obtain ⟨B, hB, hS, h⟩ := exists_isClosed_avoids t.2
    obtain ⟨B', hB', hS', h'⟩ := ih
    exact ⟨B ∪ B', hB.union hB', hS.union_left hS', List.forall_cons _ _ _ |>.2
      ⟨fun k s y hy hx => h k s y hy fun hb => hx (.inl hb),
        h'.imp fun _ h' k s y hy hx => h' k s y hy fun hb => hx (.inr hb)⟩⟩

end FurtherProofs.InstantonKnot
