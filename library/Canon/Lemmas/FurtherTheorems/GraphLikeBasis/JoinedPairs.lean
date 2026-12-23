/-
Systems of curves that join points in pairs.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Finite.Lattice

/-!
# Systems of curves that join points in pairs

Two systems of curves, each of which joins points in pairs, are put together at some of the points.

* `FurtherTheorems.GraphLikeBasis.JoinsApart.union`: if each curve of the second system has one end in
  common with the first, the curves of the union join the other ends in pairs.
-/

open Set Function

namespace FurtherTheorems.GraphLikeBasis

variable {X ι : Type*} [TopologicalSpace X]

/-- A connected part of a set that is open and closed in it is a component. -/
theorem connectedComponentIn_eq_of_isClosed {Y U Z Z' : Set X} (hU : IsPreconnected U)
    (hZ : IsClosed Z) (hZ' : IsClosed Z') (hYZ : Y ∩ Z = U) (hYZ' : Y ∩ Z' = Y \ U) {x : X}
    (hx : x ∈ U) : connectedComponentIn Y x = U := by
  have hUY : U ⊆ Y := hYZ ▸ inter_subset_left
  refine Subset.antisymm (fun y hy => ?_) (hU.subset_connectedComponentIn hx hUY)
  by_contra hyU
  have hsub := connectedComponentIn_subset Y x
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn Z Z'
    hZ hZ' (fun z hz => by
      by_cases h : z ∈ U
      · exact Or.inl (hYZ.superset h).2
      · exact Or.inr (hYZ'.superset ⟨hsub hz, h⟩).2)
    ⟨x, mem_connectedComponentIn (hUY hx), (hYZ.superset hx).2⟩
    ⟨y, hy, (hYZ'.superset ⟨hsub hy, hyU⟩).2⟩
  exact (hYZ'.subset ⟨hsub hz, hz2⟩).2 (hYZ.subset ⟨hsub hz, hz1⟩)

/-- A component of a set is closed in it. -/
theorem inter_closure_connectedComponentIn {A : Set X} {x : X} (hx : x ∈ A) :
    A ∩ closure (connectedComponentIn A x) = connectedComponentIn A x := by
  have hsub := connectedComponentIn_subset A x
  have hle : connectedComponentIn A x ⊆ A ∩ closure (connectedComponentIn A x) :=
    subset_inter hsub subset_closure
  exact ((isPreconnected_connectedComponentIn.subset_closure hle
    inter_subset_right).subset_connectedComponentIn (hle (mem_connectedComponentIn hx))
      inter_subset_left).antisymm hle

/-- If all components of a set meet a finite set, they are open in it. -/
theorem exists_isClosed_inter_eq_diff {A V : Set X} (hV : V.Finite)
    (h : ∀ x ∈ A, (connectedComponentIn A x ∩ V).Nonempty) (x : X) :
    ∃ Z, IsClosed Z ∧ A ∩ Z = A \ connectedComponentIn A x := by
  refine ⟨⋃ v ∈ V ∩ (A \ connectedComponentIn A x), closure (connectedComponentIn A v),
    (hV.inter_of_left _).isClosed_biUnion fun _ _ => isClosed_closure, ?_⟩
  rw [inter_iUnion₂]
  refine Subset.antisymm (iUnion₂_subset fun v hv => ?_) fun y hy => ?_
  · rw [inter_closure_connectedComponentIn hv.2.1]
    exact fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyx => hv.2.2 (by
      rw [connectedComponentIn_eq hyx, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hv.2.1)⟩
  · obtain ⟨v, hvy, hvV⟩ := h y hy.1
    have hvA := connectedComponentIn_subset _ _ hvy
    have heq := connectedComponentIn_eq hvy
    refine mem_iUnion₂.2 ⟨v, ⟨hvV, hvA, fun hvx => hy.2 ?_⟩, ?_⟩
    · rw [connectedComponentIn_eq hvx, ← heq]
      exact mem_connectedComponentIn hy.1
    · rw [inter_closure_connectedComponentIn hvA, ← heq]
      exact mem_connectedComponentIn hy.1

/-- Two parts that are open and closed in the pieces `C ∩ K` and `C ∩ L` of a set and agree where
the pieces meet form a component, if they are connected together. -/
theorem connectedComponentIn_eq_union {C K L U W Z₁ Z₁' Z₂ Z₂' : Set X} (hK : IsClosed K)
    (hL : IsClosed L) (h₁ : IsClosed Z₁) (h₁' : IsClosed Z₁') (h₂ : IsClosed Z₂)
    (h₂' : IsClosed Z₂') (hU : C ∩ K ∩ Z₁ = U) (hU' : C ∩ K ∩ Z₁' = (C ∩ K) \ U)
    (hW : C ∩ L ∩ Z₂ = W) (hW' : C ∩ L ∩ Z₂' = (C ∩ L) \ W) (hUW : U ∩ L = W ∩ K)
    (hc : IsPreconnected (U ∪ W)) {x : X} (hx : x ∈ U ∪ W) :
    connectedComponentIn (C ∩ (K ∪ L)) x = U ∪ W := by
  have h : ∀ Z Z' : Set X, C ∩ (K ∪ L) ∩ (K ∩ Z ∪ L ∩ Z') = C ∩ K ∩ Z ∪ C ∩ L ∩ Z' :=
    fun Z Z' => by
      ext y
      simp only [mem_inter_iff, mem_union]
      tauto
  refine connectedComponentIn_eq_of_isClosed hc ((hK.inter h₁).union (hL.inter h₂))
    ((hK.inter h₁').union (hL.inter h₂')) (by rw [h, hU, hW]) ?_ hx
  rw [h, hU', hW']
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro y (⟨⟨hyC, hyK⟩, hy⟩ | ⟨⟨hyC, hyL⟩, hy⟩)
    · exact ⟨⟨hyC, Or.inl hyK⟩, fun h' => h'.elim hy fun h' => hy (hUW.superset ⟨h', hyK⟩).1⟩
    · exact ⟨⟨hyC, Or.inr hyL⟩, fun h' => h'.elim (fun h' => hy (hUW.subset ⟨h', hyL⟩).1) hy⟩
  · exact hy.1.2.imp (fun h' => ⟨⟨hy.1.1, h'⟩, fun h'' => hy.2 (Or.inl h'')⟩)
      fun h' => ⟨⟨hy.1.1, h'⟩, fun h'' => hy.2 (Or.inr h'')⟩

/-- Every component of the set `A` contains exactly two points of the sets `S i`, and these are in
different sets. -/
def JoinsApart (A : Set X) (S : ι → Set X) : Prop :=
  ∀ x ∈ A, ∃ i j, i ≠ j ∧ ∃ p ∈ S i, ∃ q ∈ S j, connectedComponentIn A x ∩ ⋃ l, S l = {p, q}

/-- **Curves joined at their ends.**  The curves in `K` join points of different sets `S i`, and
those in `L` join the points of `S i₀`, where `K` and `L` meet, to those of `S'`.  Then the curves
in `K ∪ L` join points of different sets, if `S i₀` is replaced by `S'`. -/
theorem JoinsApart.union [DecidableEq ι] {C K L : Set X} {S : ι → Set X} {i₀ : ι} {S' : Set X}
    (hA : JoinsApart (C ∩ K) S) (hK : IsClosed K) (hL : IsClosed L) (hS : (⋃ i, S i).Finite)
    (hSK : ∀ i, S i ⊆ K) (hdis : ∀ i ≠ i₀, Disjoint (S i) (S i₀)) (hKL : C ∩ K ∩ L = S i₀)
    (hS' : S'.Finite) (hSK' : Disjoint S' K)
    (hB : ∀ y ∈ C ∩ L, ∃ p ∈ S i₀, ∃ q ∈ S',
      connectedComponentIn (C ∩ L) y ∩ (S i₀ ∪ S') = {p, q}) :
    JoinsApart (C ∩ (K ∪ L)) (update S i₀ S') := by
  have hun : ⋃ l, update S i₀ S' l = S' ∪ ⋃ l ≠ i₀, S l := by
    ext y
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨l, hl⟩
      by_cases h : l = i₀
      · subst h
        exact Or.inl (by simpa using hl)
      · exact Or.inr ⟨l, h, by simpa [h] using hl⟩
    · rintro (h | ⟨l, h, hl⟩)
      · exact ⟨i₀, by simpa using h⟩
      · exact ⟨l, by simpa [h] using hl⟩
  have hcA : ∀ x ∈ C ∩ K, (connectedComponentIn (C ∩ K) x ∩ ⋃ i, S i).Nonempty := fun x hx => by
    obtain ⟨i, j, -, p, -, q, -, h⟩ := hA x hx
    exact h ▸ insert_nonempty _ _
  have hcB : ∀ x ∈ C ∩ L, (connectedComponentIn (C ∩ L) x ∩ (S i₀ ∪ S')).Nonempty := fun x hx => by
    obtain ⟨p, -, q, -, h⟩ := hB x hx
    exact h ▸ insert_nonempty _ _
  have hS₀ : (S i₀).Finite := hS.subset (subset_iUnion S i₀)
  have main : ∀ x ∈ C ∩ K, ∃ i j, i ≠ j ∧ ∃ p ∈ update S i₀ S' i, ∃ q ∈ update S i₀ S' j,
      connectedComponentIn (C ∩ (K ∪ L)) x ∩ ⋃ l, update S i₀ S' l = {p, q} := by
    intro x hx
    obtain ⟨i, j, hij, p, hp, q, hq, h⟩ := hA x hx
    obtain ⟨Z, hZ, hUZ⟩ := exists_isClosed_inter_eq_diff hS hcA x
    have hUx := mem_connectedComponentIn hx
    have hUK := connectedComponentIn_subset (C ∩ K) x
    have hUc := inter_closure_connectedComponentIn hx
    have hUp : IsPreconnected (connectedComponentIn (C ∩ K) x) :=
      isPreconnected_connectedComponentIn
    set U := connectedComponentIn (C ∩ K) x
    have hUL : U ∩ L = U ∩ S i₀ := by
      rw [← hKL, ← inter_assoc, inter_eq_left.2 hUK]
    have hUS' : ∀ y ∈ U, y ∉ S' := fun y hy hy' => disjoint_left.1 hSK' hy' (hUK hy).2
    have aux : ∀ p ∈ S i₀, ∀ j ≠ i₀, ∀ q ∈ S j, U ∩ ⋃ l, S l = {p, q} →
        ∃ r ∈ S', connectedComponentIn (C ∩ (K ∪ L)) x ∩ ⋃ l, update S i₀ S' l = {r, q} := by
      intro p hp j hj q hq h
      have hpU : p ∈ U := (h.superset (mem_insert p _)).1
      have hpL : p ∈ C ∩ L := ⟨(hUK hpU).1, (hKL.superset hp).2⟩
      have hpS : p ∉ S' := hUS' p hpU
      have hqS : q ∉ S i₀ := fun h' => disjoint_left.1 (hdis j hj) hq h'
      obtain ⟨p', hp', r, hr, hW⟩ := hB p hpL
      have hrK : r ∉ K := disjoint_left.1 hSK' hr
      obtain rfl : p = p' := by
        rcases hW.subset ⟨mem_connectedComponentIn hpL, Or.inl hp⟩ with h' | h'
        exacts [h', (hrK (h' ▸ (hUK hpU).2)).elim]
      obtain ⟨Z₂, hZ₂, hWZ⟩ := exists_isClosed_inter_eq_diff (hS₀.union hS') hcB p
      have hWp := mem_connectedComponentIn hpL
      have hWL := connectedComponentIn_subset (C ∩ L) p
      have hWc := inter_closure_connectedComponentIn hpL
      have hWpre : IsPreconnected (connectedComponentIn (C ∩ L) p) :=
        isPreconnected_connectedComponentIn
      set W := connectedComponentIn (C ∩ L) p
      have h1 : U ∩ L = {p} := by
        rw [hUL]
        refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hpU, hp⟩)
        rcases h.subset ⟨hy.1, mem_iUnion.2 ⟨_, hy.2⟩⟩ with h' | h'
        exacts [h', (hqS (h' ▸ hy.2)).elim]
      have h2 : W ∩ K = {p} := by
        refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hWp, (hUK hpU).2⟩)
        have hy' := hWL hy.1
        rcases hW.subset ⟨hy.1, Or.inl (hKL.subset ⟨⟨hy'.1, hy.2⟩, hy'.2⟩)⟩ with h' | h'
        exacts [h', (hrK (h' ▸ hy.2)).elim]
      refine ⟨r, hr, ?_⟩
      rw [connectedComponentIn_eq_union hK hL isClosed_closure hZ isClosed_closure hZ₂ hUc hUZ hWc
        hWZ (h1.trans h2.symm) (hUp.union p hpU hWp hWpre) (Or.inl hUx), hun]
      refine Subset.antisymm ?_ (pair_subset ?_ ?_)
      · rintro y ⟨hy | hy, hy' | hy'⟩
        · exact (hUS' y hy hy').elim
        · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
          rcases h.subset ⟨hy, mem_iUnion.2 ⟨l, hyl⟩⟩ with h' | h'
          exacts [(disjoint_left.1 (hdis l hl) hyl (h' ▸ hp)).elim, Or.inr h']
        · rcases hW.subset ⟨hy, Or.inr hy'⟩ with h' | h'
          exacts [(hpS (h' ▸ hy')).elim, Or.inl h']
        · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
          have h' : y = p := h2.subset ⟨hy, hSK l hyl⟩
          exact (disjoint_left.1 (hdis l hl) hyl (h' ▸ hp)).elim
      · exact ⟨Or.inr (hW.superset (Or.inr rfl)).1, Or.inl hr⟩
      · exact ⟨Or.inl (h.superset (Or.inr rfl)).1, Or.inr (mem_iUnion₂.2 ⟨j, hj, hq⟩)⟩
    by_cases hi : i = i₀
    · subst hi
      obtain ⟨r, hr, h'⟩ := aux p hp j hij.symm q hq h
      exact ⟨i, j, hij, r, by simpa, q, by simpa [hij.symm], h'⟩
    by_cases hj : j = i₀
    · subst hj
      obtain ⟨r, hr, h'⟩ := aux q hq i hij p hp (by rw [h, pair_comm])
      exact ⟨i, j, hij, p, by simpa [hij], r, by simpa, by rw [h', pair_comm]⟩
    refine ⟨i, j, hij, p, by simpa [hi], q, by simpa [hj], ?_⟩
    have h0 : U ∩ L = ∅ := by
      rw [hUL]
      refine eq_empty_of_forall_notMem fun y hy => ?_
      rcases h.subset ⟨hy.1, mem_iUnion.2 ⟨_, hy.2⟩⟩ with rfl | rfl
      exacts [disjoint_left.1 (hdis i hi) hp hy.2, disjoint_left.1 (hdis j hj) hq hy.2]
    rw [connectedComponentIn_eq_union hK hL isClosed_closure hZ isClosed_empty isClosed_univ hUc hUZ
      (inter_empty _) (by simp) (by rw [h0, empty_inter]) (by simpa using hUp) (Or.inl hUx), ← h,
      hun, union_empty]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hy' | hy'⟩
      · exact (hUS' y hy hy').elim
      · obtain ⟨l, -, hyl⟩ := mem_iUnion₂.1 hy'
        exact ⟨hy, mem_iUnion.2 ⟨l, hyl⟩⟩
    · rintro y ⟨hy, hy'⟩
      obtain ⟨l, hyl⟩ := mem_iUnion.1 hy'
      refine ⟨hy, Or.inr (mem_iUnion₂.2 ⟨l, fun hl => ?_, hyl⟩)⟩
      subst hl
      exact (h0.subset (hUL.superset ⟨hy, hyl⟩)).elim
  rintro x ⟨hxC, hx | hx⟩
  · exact main x ⟨hxC, hx⟩
  · obtain ⟨p, hp, r, -, h⟩ := hB x ⟨hxC, hx⟩
    have hpx : p ∈ connectedComponentIn (C ∩ (K ∪ L)) x := connectedComponentIn_mono x
      (inter_subset_inter_right C subset_union_right) (h.superset (mem_insert p _)).1
    rw [connectedComponentIn_eq hpx]
    exact main p (hKL.superset hp).1

end FurtherTheorems.GraphLikeBasis
