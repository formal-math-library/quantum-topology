import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Walls between graphs in the plane

## Main statements

* `Published2.Links.RibbonLevel.exists_wall`: when over each number the points of one compact set
  lie below those of another, the graph of a continuous function runs between the two sets.
* `Published2.Links.RibbonLevel.lt_of_forall_ne`: continuous functions that never agree on an
  interval keep their order.
-/

open Set Topology

namespace Published2.Links.RibbonLevel

/-- Continuous functions that never agree on an interval keep their order. -/
theorem lt_of_forall_ne {J : Set ℝ} (hJ : IsPreconnected J) {u v : ℝ → ℝ} (hu : ContinuousOn u J)
    (hv : ContinuousOn v J) (hne : ∀ t ∈ J, u t ≠ v t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (h : u s < v s) : u t < v t := by
  by_contra! h'
  obtain ⟨x, hx, he⟩ := hJ.intermediate_value₂ hs ht hu hv h.le h'
  exact hne x hx he

/-- Between two compact sets of numbers, the first below the second, there is a number. -/
theorem exists_between_of_isCompact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (h : ∀ p ∈ K, ∀ q ∈ L, p < q) : ∃ y, (∀ p ∈ K, p < y) ∧ ∀ q ∈ L, y < q := by
  rcases K.eq_empty_or_nonempty with rfl | hk
  · obtain ⟨m, hm⟩ := hL.bddBelow
    exact ⟨m - 1, by simp, fun q hq => (sub_one_lt m).trans_le (hm hq)⟩
  rcases L.eq_empty_or_nonempty with rfl | hl
  · obtain ⟨m, hm⟩ := hK.bddAbove
    exact ⟨m + 1, fun p hp => (hm hp).trans_lt (lt_add_one m), by simp⟩
  obtain ⟨m, hm, hm'⟩ := hK.exists_isGreatest hk
  obtain ⟨n, hn, hn'⟩ := hL.exists_isLeast hl
  obtain ⟨y, h1, h2⟩ := exists_between (h m hm n hn)
  exact ⟨y, fun p hp => (hm' hp).trans_lt h1, fun q hq => h2.trans_le (hn' hq)⟩

/-- When over each number the points of one compact set of the plane lie below the points of
another, the graph of a continuous function runs between the two sets. -/
theorem exists_wall {K L : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : IsCompact L)
    (h : ∀ p ∈ K, ∀ q ∈ L, p.1 = q.1 → p.2 < q.2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ p ∈ K, p.2 < f p.1) ∧ ∀ q ∈ L, f q.1 < q.2 := by
  set t : ℝ → Set ℝ := fun x => {y | (∀ p ∈ K, p.1 = x → p.2 < y) ∧ ∀ q ∈ L, q.1 = x → y < q.2}
  have ht : ∀ x, Convex ℝ (t x) := fun x y hy z hz a b ha hb hab =>
    ⟨fun p hp hx => convex_Ioi p.2 (hy.1 p hp hx) (hz.1 p hp hx) ha hb hab,
      fun q hq hx => convex_Iio q.2 (hy.2 q hq hx) (hz.2 q hq hx) ha hb hab⟩
  have H : ∀ x, ∃ y, ∀ᶠ z in 𝓝 x, y ∈ t z := by
    intro x
    have hx : IsClosed {p : ℝ × ℝ | p.1 = x} := isClosed_eq continuous_fst continuous_const
    obtain ⟨y, h1, h2⟩ := exists_between_of_isCompact ((hK.inter_right hx).image continuous_snd)
      ((hL.inter_right hx).image continuous_snd) (by
        rintro _ ⟨p, ⟨hp, hpx⟩, rfl⟩ _ ⟨q, ⟨hq, hqx⟩, rfl⟩
        exact h p hp q hq (hpx.trans hqx.symm))
    have hc1 : IsClosed (Prod.fst '' (K ∩ {p | y ≤ p.2})) :=
      ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
    have hc2 : IsClosed (Prod.fst '' (L ∩ {p | p.2 ≤ y})) :=
      ((hL.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
    have hx1 : x ∉ Prod.fst '' (K ∩ {p | y ≤ p.2}) := by
      rintro ⟨p, ⟨hp, hy⟩, hx⟩
      exact (h1 p.2 ⟨p, ⟨hp, hx⟩, rfl⟩).not_ge hy
    have hx2 : x ∉ Prod.fst '' (L ∩ {p | p.2 ≤ y}) := by
      rintro ⟨p, ⟨hp, hy⟩, hx⟩
      exact (h2 p.2 ⟨p, ⟨hp, hx⟩, rfl⟩).not_ge hy
    refine ⟨y, ?_⟩
    filter_upwards [hc1.isOpen_compl.mem_nhds hx1, hc2.isOpen_compl.mem_nhds hx2] with z hz1 hz2
    exact ⟨fun p hp hx => not_le.1 fun hy => hz1 ⟨p, ⟨hp, hy⟩, hx⟩,
      fun q hq hx => not_le.1 fun hy => hz2 ⟨q, ⟨hq, hy⟩, hx⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht H
  exact ⟨g, g.continuous, fun p hp => (hg p.1).1 p hp rfl, fun q hq => (hg q.1).2 q hq rfl⟩

end Published2.Links.RibbonLevel
