/-
Finite covers of a compact bifold by compact parts of charts.
-/
import Canon.InstantonFloer.Webs.Bifold

/-!
# Compact parts of the charts of a bifold

## Main result

* `InstantonFloer.Admissible.exists_compactParts`: compact parts of finitely many charts cover a
  compact bifold.
-/

open Set
open InstantonWeb

namespace InstantonFloer.Admissible

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **Compact parts of finitely many charts** cover a compact bifold. -/
theorem exists_compactParts (A : BifoldAtlas n I M S) [CompactSpace M] :
    ∃ (s : Finset A.Index) (C : A.Index → Set (Coord n)),
      (∀ i, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ p, ∃ i ∈ s, ∃ x ∈ C i, A.chart i x = p := by
  classical
  have h (p : M) : ∃ (i : A.Index) (x : Coord n) (r : ℝ), 0 < r ∧
      Metric.closedBall x r ⊆ A.domain i ∧ A.chart i x = p := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((A.isOpen_domain i).mem_nhds hx)
    exact ⟨i, x, r, hr, h, rfl⟩
  choose i x r hr hd hx using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => A.chart (i p) '' Metric.ball (x p) (r p))
    (fun p => A.isOpen_image _ _ Metric.isOpen_ball (Metric.ball_subset_closedBall.trans (hd p)))
    fun p _ => mem_iUnion.2 ⟨p, x p, Metric.mem_ball_self (hr p), hx p⟩
  refine ⟨t.image i, fun j => ⋃ p ∈ t.filter (i · = j), Metric.closedBall (x p) (r p), fun j =>
    ⟨(t.filter (i · = j)).isCompact_biUnion fun p _ => isCompact_closedBall _ _,
      iUnion₂_subset fun p hp => (Finset.mem_filter.1 hp).2 ▸ hd p⟩, fun q => ?_⟩
  obtain ⟨p, hp, y, hy, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  exact ⟨i p, Finset.mem_image_of_mem i hp, y, mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩,
    Metric.ball_subset_closedBall hy⟩, rfl⟩

end InstantonFloer.Admissible
