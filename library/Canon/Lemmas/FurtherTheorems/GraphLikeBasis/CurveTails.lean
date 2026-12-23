/-
Components of curves with tails.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs

/-!
# Curves with tails

## Main results

* `FurtherTheorems.GraphLikeBasis.isPreconnected_of_inter_eq_singleton`: a connected set cut at a
  point.
* `FurtherTheorems.GraphLikeBasis.connectedComponentIn_union_tails`: the components of a union of
  curves and tails.
-/

open Set

namespace FurtherTheorems.GraphLikeBasis

/-- A connected set stays connected if it is cut at a point. -/
theorem isPreconnected_of_inter_eq_singleton {X : Type*} [TopologicalSpace X] {P Q : Set X} {p : X}
    (hP : IsClosed P) (hQ : IsClosed Q) (h : IsPreconnected (P ∪ Q)) (hPQ : P ∩ Q = {p}) :
    IsPreconnected P := by
  have key : ∀ s t : Set X, IsClosed s → IsClosed t → P ⊆ s ∪ t → p ∈ s → (P ∩ t).Nonempty →
      (P ∩ (s ∩ t)).Nonempty := fun s t hs ht hst hp htne => by
    obtain ⟨x, hx, hxs, hxt⟩ := isPreconnected_closed_iff.1 h (P ∩ s ∪ Q) (P ∩ t)
      ((hP.inter hs).union hQ) (hP.inter ht)
      (fun x hx => hx.elim (fun hx => (hst hx).elim (fun h => .inl (.inl ⟨hx, h⟩))
        fun h => .inr ⟨hx, h⟩) fun hx => .inl (.inr hx))
      ⟨p, .inl (hPQ.superset rfl).1, .inr (hPQ.superset rfl).2⟩
      (htne.imp fun x hx => ⟨.inl hx.1, hx⟩)
    refine ⟨x, hxt.1, hxs.elim (fun h => h.2) fun h => ?_, hxt.2⟩
    obtain rfl := hPQ.subset ⟨hxt.1, h⟩
    exact hp
  refine isPreconnected_closed_iff.2 fun s t hs ht hst hsne htne => ?_
  rcases hst (hPQ.superset rfl).1 with hp | hp
  · exact key s t hs ht hst hp htne
  · rw [inter_comm s t]
    exact key t s ht hs (union_comm s t ▸ hst) hp hsne

/-- The pieces of a finite disjoint union of closed connected sets are its components. -/
theorem connectedComponentIn_iUnion_eq {X ι : Type*} [TopologicalSpace X] [Finite ι] {L : ι → Set X}
    (hc : ∀ i, IsClosed (L i)) (hp : ∀ i, IsPreconnected (L i))
    (hd : ∀ i j, L i = L j ∨ Disjoint (L i) (L j)) {i : ι} {x : X} (hx : x ∈ L i) :
    connectedComponentIn (⋃ i, L i) x = L i := by
  refine connectedComponentIn_eq_of_isClosed (hp i) (hc i)
    ((toFinite {j | L j ≠ L i}).isClosed_biUnion fun j _ => hc j)
    (inter_eq_right.2 (subset_iUnion L i)) ?_ hx
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
    exact ⟨hy, fun hyi => disjoint_left.1 ((hd j i).resolve_left hj) hyj hyi⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy.1
    exact ⟨hy.1, mem_iUnion₂.2 ⟨j, fun h => hy.2 (h ▸ hj), hj⟩⟩

/-- The components of a finite disjoint union of closed connected sets `K i` with tails `U j`, each
of which has one point in common with it. -/
theorem connectedComponentIn_union_tails {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    {K : ι → Set X} {U : κ → Set X} (hK : ∀ i, IsClosed (K i) ∧ IsPreconnected (K i))
    (hKK : ∀ i i', K i = K i' ∨ Disjoint (K i) (K i'))
    (hU : ∀ j, IsClosed (U j) ∧ IsPreconnected (U j)) (hUU : ∀ j j', j ≠ j' → Disjoint (U j) (U j'))
    (hKU : ∀ j, ∃ p, U j ∩ ⋃ i, K i = {p}) {i : ι} {x : X}
    (hx : x ∈ K i ∪ ⋃ j ∈ {j | (K i ∩ U j).Nonempty}, U j) :
    connectedComponentIn ((⋃ i, K i) ∪ ⋃ j, U j) x =
      K i ∪ ⋃ j ∈ {j | (K i ∩ U j).Nonempty}, U j := by
  choose p hp using hKU
  have hpK : ∀ {i j}, (K i ∩ U j).Nonempty → p j ∈ K i := fun {i j} ⟨y, hy, hy'⟩ =>
    (hp j).subset ⟨hy', mem_iUnion.2 ⟨i, hy⟩⟩ ▸ hy
  have hpU : ∀ j, p j ∈ U j := fun j => ((hp j).superset rfl).1
  have h1 : (⋃ i, K i) ∪ ⋃ j, U j = ⋃ i, (K i ∪ ⋃ j ∈ {j | (K i ∩ U j).Nonempty}, U j) := by
    refine Subset.antisymm (union_subset (iUnion_mono fun i => subset_union_left)
      (iUnion_subset fun j y hy => ?_)) (iUnion_subset fun i => union_subset_union
        (subset_iUnion K i) (iUnion₂_subset fun j _ => subset_iUnion U j))
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hp j).superset rfl).2
    exact mem_iUnion.2 ⟨i, Or.inr (mem_iUnion₂.2 ⟨j, ⟨_, hi, hpU j⟩, hy⟩)⟩
  rw [h1]
  refine connectedComponentIn_iUnion_eq
    (L := fun i => K i ∪ ⋃ j ∈ {j | (K i ∩ U j).Nonempty}, U j) (fun i => ?_) (fun i => ?_)
    (fun i i' => ?_) hx
  · exact (hK i).1.union ((toFinite _).isClosed_biUnion fun j _ => (hU j).1)
  · rcases (K i).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h, isPreconnected_empty]
    · refine isPreconnected_of_forall y fun z hz => ?_
      rcases hz with hz | hz
      · exact ⟨K i, subset_union_left, hy, hz, (hK i).2⟩
      · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
        exact ⟨K i ∪ U j, union_subset_union_right _ fun z hz => mem_iUnion₂.2 ⟨j, hj, hz⟩,
          Or.inl hy, Or.inr hz, (hK i).2.union' hj (hU j).2⟩
  · rcases hKK i i' with h | h
    · exact Or.inl (by simp only [h])
    · have h2 : ∀ i i' j, Disjoint (K i) (K i') → (K i ∩ U j).Nonempty → Disjoint (K i') (U j) :=
        fun i i' j h h2 => disjoint_left.2 fun y hy hy' =>
          disjoint_left.1 h (hpK h2) (hpK ⟨y, hy, hy'⟩)
      refine Or.inr (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h,
        disjoint_iUnion₂_right.2 fun j hj => h2 _ _ j h.symm hj⟩, disjoint_union_right.2
        ⟨disjoint_iUnion₂_left.2 fun j hj => (h2 _ _ j h hj).symm,
          disjoint_iUnion₂_left.2 fun j hj => disjoint_iUnion₂_right.2 fun j' hj' =>
            hUU j j' fun h3 => ?_⟩⟩)
      subst h3
      exact disjoint_left.1 h (hpK hj) (hpK hj')

end FurtherTheorems.GraphLikeBasis
