/-
Two systems of curves joined at marked points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPieces

/-!
# Two systems of curves joined at marked points

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_pair_union`: if the components of two systems of curves have
  two marked points each, and those of the first do not turn back at the points where the two
  systems meet, then the components of the union have two marked points each.
-/

open Set Function

namespace FurtherTheorems.GraphLikeBasis

variable {X : Type*} [TopologicalSpace X] {A B S S₀ S' : Set X}

/-- A point in a component has the same component. -/
theorem mem_connectedComponentIn_comm {A : Set X} {x y : X} (h : y ∈ connectedComponentIn A x) :
    x ∈ connectedComponentIn A y := by
  have hx : x ∈ A := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at h
    exact h
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hx

/-- **Two systems of curves joined at marked points.**  The components of `A` and of `B` have two
marked points each, `A` and `B` meet in the marked points `S₀`, and no component of `A` joins two of
these.  Then the components of the union have two other marked points each. -/
theorem exists_pair_union (hA : IsClosed A) (hB : IsClosed B) (hf : (S ∪ S₀ ∪ S').Finite)
    (hAB : A ∩ B = S₀) (hS : Disjoint S B) (hS' : Disjoint S' A)
    (h : ∀ x ∈ A, ∃ p ∈ S, ∃ q, p ≠ q ∧ connectedComponentIn A x ∩ (S ∪ S₀) = {p, q})
    (h' : ∀ x ∈ B, ∃ p q, p ≠ q ∧ connectedComponentIn B x ∩ (S₀ ∪ S') = {p, q}) :
    ∀ x ∈ A ∪ B, ∃ p q, p ≠ q ∧ connectedComponentIn (A ∪ B) x ∩ (S ∪ S') = {p, q} := by
  have hcl : ∀ i : Bool, IsClosed (bif i then A else B) := by rintro (_ | _); exacts [hB, hA]
  have hAM : ∀ i j : Bool, i ≠ j →
      (bif i then A else B) ∩ (bif j then A else B) ⊆ S ∪ S₀ ∪ S' := by
    have h1 : A ∩ B ⊆ S ∪ S₀ ∪ S' := fun x hx => Or.inl (Or.inr (hAB.subset hx))
    rintro (_ | _) (_ | _) hij
    exacts [(hij rfl).elim, fun x hx => h1 hx.symm, h1, (hij rfl).elim]
  have hne : ∀ i : Bool, ∀ x ∈ (bif i then A else B),
      (connectedComponentIn (bif i then A else B) x ∩ (S ∪ S₀ ∪ S')).Nonempty := by
    rintro (_ | _) x hx
    · obtain ⟨p, q, -, h1⟩ := h' x hx
      obtain ⟨h2, h3⟩ := h1.superset (mem_insert p _)
      exact ⟨p, h2, h3.elim (fun h => Or.inl (Or.inr h)) Or.inr⟩
    · obtain ⟨p, hp, q, -, h1⟩ := h x hx
      exact ⟨p, (h1.superset (mem_insert p _)).1, Or.inl (Or.inl hp)⟩
  have hU : A ∪ B = ⋃ i : Bool, (bif i then A else B) := union_eq_iUnion
  -- a set that is a union of components of the pieces, as far as the marked points go
  have key : ∀ V : Set X, (∀ m ∈ V ∩ A ∩ (S ∪ S₀ ∪ S'), connectedComponentIn A m ⊆ V) →
      (∀ m ∈ V ∩ B ∩ (S ∪ S₀ ∪ S'), connectedComponentIn B m ⊆ V) →
      ∀ p ∈ V ∩ (S ∪ S₀ ∪ S'), ∀ q ∈ S ∪ S₀ ∪ S', q ∈ connectedComponentIn (A ∪ B) p → q ∈ V := by
    intro V h1 h2 p hp q hq hpq
    have h3 := rel_of_mem_connectedComponentIn hcl hf hAM hne (r := fun p q => p ∈ V ↔ q ∈ V)
      Iff.symm Iff.trans (by
        rintro (_ | _) p hp q hq
        · exact ⟨fun h => h2 p ⟨⟨h, hp.1⟩, hp.2⟩ hq.1, fun h => h2 q
            ⟨⟨h, connectedComponentIn_subset _ _ hq.1⟩, hq.2⟩ (mem_connectedComponentIn_comm hq.1)⟩
        · exact ⟨fun h => h1 p ⟨⟨h, hp.1⟩, hp.2⟩ hq.1, fun h => h1 q
            ⟨⟨h, connectedComponentIn_subset _ _ hq.1⟩, hq.2⟩ (mem_connectedComponentIn_comm hq.1)⟩)
      hp.2 hq (hU ▸ hpq)
    exact h3.1 hp.1
  have hS₀ : ∀ m ∈ S₀, m ∈ A ∧ m ∈ B ∧ m ∉ S ∧ m ∉ S' := fun m hm => by
    obtain ⟨h1, h2⟩ := hAB.superset hm
    exact ⟨h1, h2, fun h => disjoint_left.1 hS h h2, fun h => disjoint_left.1 hS' h h1⟩
  have hsub : ∀ {m n}, n ∈ connectedComponentIn A m ∨ n ∈ connectedComponentIn B m →
      n ∈ connectedComponentIn (A ∪ B) m := fun h => h.elim
    (fun h => connectedComponentIn_mono _ subset_union_left h)
    fun h => connectedComponentIn_mono _ subset_union_right h
  -- the way on from a point of the second piece
  have hext : ∀ m ∈ S₀ ∪ S', ∃ e ∈ S ∪ S', e ∈ insert m (connectedComponentIn A m) ∧
      (m ∈ S' → e = m) ∧ (∀ n ∈ connectedComponentIn A m, n ∈ S ∪ S' → n = e) ∧
      ∀ n ∈ connectedComponentIn A m, n ∈ B → n = m := by
    rintro m (hm | hm)
    · obtain ⟨h1, h2, h3, h4⟩ := hS₀ m hm
      obtain ⟨s, hs, t, hst, he⟩ := h m h1
      obtain rfl : m = t := (he.subset ⟨mem_connectedComponentIn h1, Or.inr hm⟩).resolve_left
        fun h => h3 (h ▸ hs)
      refine ⟨s, Or.inl hs, Or.inr (he.superset (mem_insert s _)).1, fun h => (h4 h).elim,
        fun n hn hn' => ?_, fun n hn hn' => ?_⟩
      · have hnA := connectedComponentIn_subset _ _ hn
        have hnS := hn'.resolve_right fun h => disjoint_left.1 hS' h hnA
        exact (he.subset ⟨hn, Or.inl hnS⟩).resolve_right fun h => h3 (h ▸ hnS)
      · have hn₀ := hAB.subset ⟨connectedComponentIn_subset _ _ hn, hn'⟩
        exact (he.subset ⟨hn, Or.inr hn₀⟩).resolve_left fun h => (hS₀ n hn₀).2.2.1 (h ▸ hs)
    · have h1 : connectedComponentIn A m = ∅ :=
        connectedComponentIn_eq_empty fun h => disjoint_left.1 hS' hm h
      rw [h1]
      exact ⟨m, Or.inr hm, Or.inl rfl, fun _ => rfl, fun n hn => hn.elim, fun n hn => hn.elim⟩
  have hB' : ∀ x ∈ B, ∃ p q, p ≠ q ∧ connectedComponentIn (A ∪ B) x ∩ (S ∪ S') = {p, q} := by
    intro x hx
    obtain ⟨p, q, hpq, he⟩ := h' x hx
    obtain ⟨hpx, hp⟩ := he.superset (mem_insert p _)
    obtain ⟨hqx, hq⟩ := he.superset (mem_insert_of_mem p rfl)
    obtain ⟨e, heS, hep, he1, he2, he3⟩ := hext p hp
    obtain ⟨f, hfS, hfq, hf1, hf2, hf3⟩ := hext q hq
    have hin : ∀ {m n}, m ∈ connectedComponentIn B x → n ∈ insert m (connectedComponentIn A m) →
        n ∈ connectedComponentIn (A ∪ B) x := fun {m n} hm hn => by
      rw [connectedComponentIn_eq (hsub (Or.inr hm))]
      rcases hn with rfl | hn
      exacts [mem_connectedComponentIn (Or.inr (connectedComponentIn_subset _ _ hm)),
        hsub (Or.inl hn)]
    refine ⟨e, f, ?_, Subset.antisymm ?_ (pair_subset ⟨hin hpx hep, heS⟩ ⟨hin hqx hfq, hfS⟩)⟩
    · rintro rfl
      have hno : ∀ {m n}, m ∈ S₀ ∪ S' → m ∈ S ∪ S' → m ∉ connectedComponentIn A n :=
        fun {m n} hm hm' h => by
          have h1 : m ∉ S' := fun h1 => disjoint_left.1 hS' h1 (connectedComponentIn_subset _ _ h)
          exact (hS₀ m (hm.resolve_right h1)).2.2.1 (hm'.resolve_right h1)
      rcases hep with rfl | hep <;> rcases hfq with hfq | hfq
      · exact hpq hfq
      · exact hno hp heS hfq
      · exact hno hq (hfq ▸ heS) (hfq ▸ hep)
      · have h1 := (connectedComponentIn_eq hep).trans (connectedComponentIn_eq hfq).symm
        have h2 := mem_connectedComponentIn_comm hfq
        exact hpq (he3 q (h1 ▸ mem_connectedComponentIn
          (connectedComponentIn_subset _ _ (connectedComponentIn_eq hfq ▸ h2)))
            (connectedComponentIn_subset _ _ hqx)).symm
    · rintro s ⟨hs, hsS⟩
      have hmem : ∀ m ∈ connectedComponentIn B x, m ∈ S₀ ∪ S' → m = p ∨ m = q :=
        fun m hm hm' => he.subset ⟨hm, hm'⟩
      have hpm : ∀ m ∈ S₀ ∪ S', m ∈ S ∪ S₀ ∪ S' := fun m hm => hm.elim (fun h => Or.inl (Or.inr h))
        Or.inr
      have h1 := key (connectedComponentIn B x ∪ (connectedComponentIn A p ∪
        connectedComponentIn A q)) ?_ ?_ p ⟨Or.inl hpx, hpm p hp⟩ s
          (hsS.elim (fun h => Or.inl (Or.inl h)) Or.inr)
          (by rwa [← connectedComponentIn_eq (hsub (Or.inr hpx))])
      · rcases h1 with h1 | h1 | h1
        · have h2 : s ∈ S' := hsS.resolve_left fun h => disjoint_left.1 hS h
            (connectedComponentIn_subset _ _ h1)
          rcases hmem s h1 (Or.inr h2) with rfl | rfl
          exacts [Or.inl (he1 h2).symm, Or.inr (hf1 h2).symm]
        · exact Or.inl (he2 s h1 hsS)
        · exact Or.inr (hf2 s h1 hsS)
      · rintro m ⟨⟨hm | hm | hm, hmA⟩, -⟩
        · rcases hmem m hm (Or.inl (hAB.subset ⟨hmA, connectedComponentIn_subset _ _ hm⟩)) with
            rfl | rfl
          exacts [subset_union_left.trans subset_union_right,
            subset_union_right.trans subset_union_right]
        · rw [← connectedComponentIn_eq hm]
          exact subset_union_left.trans subset_union_right
        · rw [← connectedComponentIn_eq hm]
          exact subset_union_right.trans subset_union_right
      · rintro m ⟨⟨hm | hm | hm, hmB⟩, -⟩
        · rw [← connectedComponentIn_eq hm]
          exact subset_union_left
        · rw [he3 m hm hmB, ← connectedComponentIn_eq hpx]
          exact subset_union_left
        · rw [hf3 m hm hmB, ← connectedComponentIn_eq hqx]
          exact subset_union_left
  rintro x (hx | hx)
  · obtain ⟨s, hs, t, hst, he⟩ := h x hx
    obtain ⟨htx, ht⟩ := he.superset (mem_insert_of_mem s rfl)
    by_cases ht₀ : t ∈ S₀
    · rw [connectedComponentIn_eq (hsub (Or.inl htx))]
      exact hB' t (hS₀ t ht₀).2.1
    · have hsx := (he.superset (mem_insert s _)).1
      have htS := ht.resolve_right ht₀
      refine ⟨s, t, hst, Subset.antisymm ?_ (pair_subset ⟨hsub (Or.inl hsx), Or.inl hs⟩
        ⟨hsub (Or.inl htx), Or.inl htS⟩)⟩
      rintro n ⟨hn, hnS⟩
      have h1 := key (connectedComponentIn A x) (fun m hm => (connectedComponentIn_eq hm.1.1).ge)
        (fun m hm => ?_) s ⟨hsx, Or.inl (Or.inl hs)⟩ n
          (hnS.elim (fun h => Or.inl (Or.inl h)) Or.inr)
          (by rwa [← connectedComponentIn_eq (hsub (Or.inl hsx))])
      · exact he.subset ⟨h1, Or.inl (hnS.resolve_right fun h => disjoint_left.1 hS' h
          (connectedComponentIn_subset _ _ h1))⟩
      · have h2 := hAB.subset ⟨connectedComponentIn_subset _ _ hm.1.1, hm.1.2⟩
        rcases he.subset ⟨hm.1.1, Or.inr h2⟩ with rfl | rfl
        exacts [((hS₀ _ h2).2.2.1 hs).elim, (ht₀ h2).elim]
  · exact hB' x hx

end FurtherTheorems.GraphLikeBasis
