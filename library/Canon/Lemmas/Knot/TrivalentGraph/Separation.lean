/-
Sets on the two sides of a plane of a chart.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Sets separated by a plane of a chart

A set that lies in the image of a chart of space, misses the image of the plane `x = 1/2` and has
a point on each side of it is not connected.  When it is the union of two connected sets, a
connected set that meets it on both sides joins it to one connected set.
-/

open Set Topology

namespace Knot.KTG

/-- A set in the image of an open embedding `e` of space that misses the image of the plane
`x = 1/2` and has a point on each side of this plane is not preconnected. -/
theorem not_isPreconnected_of_subset_image {Z : Type*} [TopologicalSpace Z]
    {e : (ℝ × ℝ) × ℝ → Z} (he : IsOpenEmbedding e) {S : Set Z}
    (hS : S ⊆ e '' {p | p.1.1 ≠ 1 / 2}) {p q : (ℝ × ℝ) × ℝ} (hp : e p ∈ S) (hq : e q ∈ S)
    (hp' : p.1.1 < 1 / 2) (hq' : 1 / 2 < q.1.1) : ¬ IsPreconnected S := by
  intro hpre
  have hfst : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 := continuous_fst.comp continuous_fst
  have hu : IsOpen (e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2}) :=
    he.isOpenMap _ (isOpen_lt hfst continuous_const)
  have hv : IsOpen (e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1}) :=
    he.isOpenMap _ (isOpen_lt continuous_const hfst)
  have hcover : S ⊆ e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2} ∪
      e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1} := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hS hz
    rcases lt_or_gt_of_ne ha with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  obtain ⟨z, -, ⟨a, ha, rfl⟩, b, hb, hab⟩ := hpre _ _ hu hv hcover ⟨e p, hp, p, hp', rfl⟩
    ⟨e q, hq, q, hq', rfl⟩
  rw [he.injective hab] at hb
  exact lt_asymm (show a.1.1 < 1 / 2 from ha) (show 1 / 2 < a.1.1 from hb)

/-- A set `S` in the image of an open embedding `e` of space that misses the image of the plane
`x = 1/2` and is the union of two connected sets, together with a connected set `K` that meets
`S` on each side of this plane, is connected. -/
theorem isConnected_union_of_subset_image {Z : Type*} [TopologicalSpace Z]
    {e : (ℝ × ℝ) × ℝ → Z} (he : IsOpenEmbedding e) {S A B K : Set Z}
    (hS : S ⊆ e '' {p | p.1.1 ≠ 1 / 2}) (hA : IsConnected A) (hB : IsConnected B)
    (hAB : S = A ∪ B) (hK : IsConnected K) {p q : (ℝ × ℝ) × ℝ} (hp : e p ∈ S ∩ K)
    (hq : e q ∈ S ∩ K) (hp' : p.1.1 < 1 / 2) (hq' : 1 / 2 < q.1.1) : IsConnected (S ∪ K) := by
  have hfst : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 := continuous_fst.comp continuous_fst
  have hu : IsOpen (e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2}) :=
    he.isOpenMap _ (isOpen_lt hfst continuous_const)
  have hv : IsOpen (e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1}) :=
    he.isOpenMap _ (isOpen_lt continuous_const hfst)
  have hdisj : Disjoint (e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2})
      (e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [he.injective hab] at hb
    exact lt_asymm (show a.1.1 < 1 / 2 from ha) (show 1 / 2 < a.1.1 from hb)
  have hcover : S ⊆ e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2} ∪
      e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1} := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hS hz
    rcases lt_or_gt_of_ne ha with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  have hpu : e p ∈ e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2} := ⟨p, hp', rfl⟩
  have hqv : e q ∈ e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1} := ⟨q, hq', rfl⟩
  -- the case where the first set lies on the left and the second on the right
  have key : ∀ {A B : Set Z}, IsConnected A → IsConnected B → S = A ∪ B →
      A ⊆ e '' {p : (ℝ × ℝ) × ℝ | p.1.1 < 1 / 2} →
      B ⊆ e '' {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.1.1} → IsConnected (S ∪ K) := by
    intro A B hA hB hAB hAu hBv
    have hpA : e p ∈ A := ((hAB ▸ hp.1 : e p ∈ A ∪ B)).resolve_right
      fun h => disjoint_left.1 hdisj hpu (hBv h)
    have hqB : e q ∈ B := ((hAB ▸ hq.1 : e q ∈ A ∪ B)).resolve_left
      fun h => disjoint_left.1 hdisj (hAu h) hqv
    rw [hAB, union_right_comm]
    exact (hA.union ⟨e p, hpA, hp.2⟩ hK).union ⟨e q, Or.inr hq.2, hqB⟩ hB
  have hAS : A ⊆ S := hAB ▸ subset_union_left
  have hBS : B ⊆ S := hAB ▸ subset_union_right
  rcases hA.isPreconnected.subset_or_subset hu hv hdisj (hAS.trans hcover) with hAu | hAv
  · rcases hB.isPreconnected.subset_or_subset hu hv hdisj (hBS.trans hcover) with hBu | hBv
    · exact absurd hqv (disjoint_left.1 hdisj
        ((hAB ▸ hq.1 : e q ∈ A ∪ B).elim (fun h => hAu h) fun h => hBu h))
    · exact key hA hB hAB hAu hBv
  · rcases hB.isPreconnected.subset_or_subset hu hv hdisj (hBS.trans hcover) with hBu | hBv
    · exact key hB hA (hAB.trans (union_comm A B)) hBu hAv
    · exact absurd ((hAB ▸ hp.1 : e p ∈ A ∪ B).elim (fun h => hAv h) fun h => hBv h)
        (disjoint_left.1 hdisj hpu)

end Knot.KTG
