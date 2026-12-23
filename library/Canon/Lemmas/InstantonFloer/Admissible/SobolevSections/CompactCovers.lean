/-
Finite covers of a compact bifold by compact parts of charts.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.Webs.CompactParts

/-!
# Finite covers of a bifold by compact parts of charts

The norms of the weighted Sobolev spaces over the cylinder are sums over a finite cover of the
bifold by compact parts of charts.  Each compact part of a chart belongs to such a cover.  So
sections tend to a limit in the norms of all covers if and only if they do over all compact parts of
charts.

## Main results

* `InstantonFloer.Admissible.compactCovers_nonempty_iff`: the covers exist on compact bifolds.
* `InstantonFloer.Admissible.tendsToIn_iff`: limits over the compact parts of the charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {ε : ℝ} {k : ℕ} {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}

variable (A) in
/-- **Covers of a compact bifold.** -/
theorem compactCovers_nonempty_iff : (compactCovers A).Nonempty ↔ CompactSpace M := by
  refine ⟨fun ⟨K, hK⟩ => ⟨?_⟩, fun _ => ?_⟩
  · have h : (univ : Set M) = ⋃ i ∈ K.1, A.chart i '' K.2 i := by
      refine (eq_univ_of_forall fun p => ?_).symm
      obtain ⟨i, hi, x, hx, rfl⟩ := hK.2 p
      exact mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ hx⟩
    rw [h]
    exact K.1.isCompact_biUnion fun i hi => (hK.1 i hi).1.image_of_continuousOn
      ((A.continuousOn_chart i).mono (hK.1 i hi).2)
  · obtain ⟨s, C, hC, h⟩ := exists_compactParts A
    exact ⟨(s, C), fun i _ => hC i, h⟩

/-- Larger parts have larger norms. -/
theorem normSq_mono_set {i : A.Index} {C C' : Set (Coord 3)} (h : C ⊆ C') (u : ℝ → FramePair A) :
    normSq ε k i C u ≤ normSq ε k i C' u :=
  Finset.sum_le_sum fun _ _ => lintegral_mono_set (prod_mono_right h)

/-- **Each compact part of a chart** belongs to a cover. -/
theorem exists_normSq_le_totalNormSq (h : (compactCovers A).Nonempty) {i : A.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A.domain i) :
    ∃ K ∈ compactCovers A, ∀ ε k u, normSq ε k i C u ≤ totalNormSq K ε k u := by
  classical
  obtain ⟨K, hK, hp⟩ := h
  let D (j : A.Index) : Set (Coord 3) := if j ∈ K.1 then K.2 j else ∅
  have hD (j) : IsCompact (D j) ∧ D j ⊆ A.domain j := by
    by_cases h : j ∈ K.1
    · simpa only [D, if_pos h] using hK j h
    · simp [D, h]
  refine ⟨(insert i K.1, fun j => D j ∪ if j = i then C else ∅), ⟨fun j _ =>
    ⟨(hD j).1.union ?_, union_subset (hD j).2 ?_⟩, fun p => ?_⟩, fun ε k u => ?_⟩
  · split_ifs
    exacts [hC, isCompact_empty]
  · split_ifs with h
    exacts [h ▸ hCi, empty_subset _]
  · obtain ⟨j, hj, x, hx, hp⟩ := hp p
    exact ⟨j, Finset.mem_insert_of_mem hj, x, .inl (by simpa only [D, if_pos hj] using hx), hp⟩
  · refine le_trans (normSq_mono_set (fun x hx => .inr ?_) u) (Finset.single_le_sum (f := fun j =>
      normSq ε k j (D j ∪ if j = i then C else ∅) u) (fun _ _ => zero_le)
        (Finset.mem_insert_self i K.1))
    rwa [if_pos rfl]

/-- Limits in the norms of all covers are limits over the compact parts of the charts. -/
theorem TendsToIn.tendsto_normSq (h : TendsToIn ε k φ u) {i : A.Index} {C : Set (Coord 3)}
    (hC : IsCompact C) (hCi : C ⊆ A.domain i) :
    Tendsto (fun n : ℕ × ℕ => normSq ε k i C (φ n.1 - φ n.2)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hn⟩ := exists_normSq_le_totalNormSq h.2.1 hC hCi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2.2 K hK)
    (fun _ => zero_le) fun _ => hn _ _ _

/-- **Limits over the compact parts of the charts** of a compact bifold. -/
theorem tendsToIn_iff [CompactSpace M] : TendsToIn ε k φ u ↔
    (∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt u i p))) ∧
      ∀ i C, IsCompact C → C ⊆ A.domain i →
        Tendsto (fun n : ℕ × ℕ => normSq ε k i C (φ n.1 - φ n.2)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, fun i C hC hCi => h.tendsto_normSq hC hCi⟩, fun h => ⟨h.1,
    (compactCovers_nonempty_iff A).2 inferInstance, fun K hK => ?_⟩⟩
  rw [← Finset.sum_const_zero (s := K.1)]
  exact tendsto_finsetSum K.1 fun i hi => h.2 i _ (hK.1 i hi).1 (hK.1 i hi).2

end InstantonFloer.Admissible
