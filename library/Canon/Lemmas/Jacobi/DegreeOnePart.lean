import Canon.Lemmas.Jacobi.TreeMapDegreeOne

/-!
# The part of degree one of the space of diagrams with free legs

A Jacobi diagram of degree one is a chord or a trivalent vertex with a loop and one leg. So, up
to combinations of diagrams with a cycle, the part of degree one of the space of diagrams with
free legs of `m` colours is spanned by the chords between two colours, and the functionals that
count the legs of the diagrams without trivalent vertices tell these chords apart: an element of
degree one on which all these functionals vanish is a combination of diagrams with a cycle.
-/

noncomputable section

namespace Jacobi

open SmallDiagram

namespace TangleDiagram

variable {S : Type}

/-- The number of half-edges of a diagram is even: the edges match them in pairs. -/
theorem even_card_halfEdge (D : TangleDiagram S) :
    Even (Fintype.card D.V * 3 + Fintype.card D.L) := by
  classical
  have h2 : D.graph.pair ^ 2 = 1 := by
    ext x
    rw [pow_two, Equiv.Perm.mul_apply, D.graph.pair_pair, Equiv.Perm.one_apply]
  have hs : D.graph.pair.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (D.graph.pair_ne x)
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  exact even_iff_two_dvd.mpr h

/-- A diagram of degree one has either two legs and no trivalent vertex, or one leg and one
trivalent vertex. -/
theorem card_of_degree_eq_one (D : TangleDiagram S) (h : D.degree = 1) :
    (Fintype.card D.V = 0 ∧ Fintype.card D.L = 2) ∨
      (Fintype.card D.V = 1 ∧ Fintype.card D.L = 1) := by
  unfold degree at h
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  have hL : Fintype.card D.V ≠ 0 → Fintype.card D.L ≠ 0 := by
    intro hV hL
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    obtain ⟨l, -⟩ := D.linked_leg v
    exact (Fintype.card_eq_zero_iff.mp hL).elim l
  omega

/-- A diagram with one trivalent vertex and one leg has a cycle: the two half-edges of the vertex
that do not go to the leg form a loop. -/
theorem hasCycle_of_card_eq_one (D : TangleDiagram S) (hV : Fintype.card D.V = 1)
    (hL : Fintype.card D.L = 1) : D.graph.HasCycle := by
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hV
  obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.mp hL
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, D.graph.pair (Sum.inr l) = Sum.inl (v, i) := by
    rcases hp : D.graph.pair (Sum.inr l) with ⟨w, i⟩ | l'
    · exact ⟨i, by rw [hv w]⟩
    · exact absurd (by rw [hp, hl l']) (D.graph.pair_ne (Sum.inr l))
  have hne : D.graph.pair (Sum.inl (v, i + 1)) ≠ Sum.inr l := by
    intro h
    have h1 := congrArg D.graph.pair h
    rw [D.graph.pair_pair, hi] at h1
    have h2 : i + 1 = i := congrArg Prod.snd (Sum.inl_injective h1)
    revert h2
    fin_cases i <;> decide
  refine ⟨Sum.inl (v, i + 1), Relation.TransGen.single ⟨?_, (D.graph.pair_ne _).symm⟩⟩
  rcases hp : D.graph.pair (Sum.inl (v, i + 1)) with ⟨w, j⟩ | l'
  · change (Sum.inl v : D.V ⊕ D.L) = Sum.inl w
    rw [hv w]
  · exact absurd (by rw [hp, hl l']) hne

end TangleDiagram

/-- The chord between two sites at which the legs are free does not depend on the order of the
sites. -/
theorem SmallDiagram.iso_strandChord_comm {S : Type} [DecidableEq S] {κ : S → SiteKind}
    (hκ : ∀ u, κ u = SiteKind.asterisk) (s t : S) :
    TangleDiagram.Iso κ (strandChord s t) (strandChord t s) := by
  refine TangleDiagram.Iso.of_pair (D := strandChord s t) (E := strandChord t s)
    (Equiv.refl Empty) (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2) (fun z => ?_) (fun u => ?_)
  · rcases z with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · rw [hκ u]
    change (((if u = t then [(0 : Fin 2)] else []) ++ (if u = s then [(1 : Fin 2)] else []))).Perm
      (((if u = s then [(0 : Fin 2)] else []) ++ (if u = t then [(1 : Fin 2)] else [])).map
        (Equiv.swap (0 : Fin 2) 1))
    by_cases hs : u = s <;> by_cases ht : u = t
    · rw [if_pos ht, if_pos hs, if_pos hs, if_pos ht]
      decide
    · rw [if_neg ht, if_pos hs, if_pos hs, if_neg ht]
      decide
    · rw [if_pos ht, if_neg hs, if_neg hs, if_pos ht]
      decide
    · rw [if_neg ht, if_neg hs, if_neg hs, if_neg ht]
      decide

/-- Two chords with their sites in increasing order that have the same numbers of legs at every
site join the same sites. -/
theorem SmallDiagram.strandChord_numLegs_injective {m : ℕ} {p q : Fin m × Fin m}
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (h : (strandChord p.1 p.2).numLegs = (strandChord q.1 q.2).numLegs) : p = q := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := q
  rw [strandChord_numLegs, strandChord_numLegs] at h
  have h1 := congrFun h s
  have h2 := congrFun h t
  have h3 := congrFun h s'
  have h4 := congrFun h t'
  simp only [if_true] at h1 h2 h3 h4
  have hs : s = s' ∨ s = t' := by
    by_contra hc
    rw [not_or] at hc
    rw [if_neg hc.1, if_neg hc.2] at h1
    omega
  have ht : t = s' ∨ t = t' := by
    by_contra hc
    rw [not_or] at hc
    rw [if_neg hc.1, if_neg hc.2] at h2
    omega
  have hs' : s' = s ∨ s' = t := by
    by_contra hc
    rw [not_or] at hc
    rw [if_neg hc.1, if_neg hc.2] at h3
    omega
  have ht' : t' = s ∨ t' = t := by
    by_contra hc
    rw [not_or] at hc
    rw [if_neg hc.1, if_neg hc.2] at h4
    omega
  change s ≤ t at hp
  change s' ≤ t' at hq
  have key : s = s' ∧ t = t' := by
    rcases hs with e1 | e1 <;> rcases ht with e2 | e2
    · refine ⟨e1, ?_⟩
      rcases ht' with e | e
      · exact e2.trans (e1.symm.trans e.symm)
      · exact e.symm
    · exact ⟨e1, e2⟩
    · have e3 : s = t := le_antisymm hp (by rw [e1, e2]; exact hq)
      exact ⟨e3.trans e2, e3.symm.trans e1⟩
    · refine ⟨?_, e2⟩
      rcases hs' with e | e
      · exact e.symm
      · exact e1.trans (e2.symm.trans e.symm)
  rw [key.1, key.2]

namespace TangleSpace

variable (k : Type*) [CommRing k] {m : ℕ}

/-- An element of degree one of the space of diagrams with free legs of `m` colours is, up to a
combination of diagrams with a cycle, a combination of the chords between the colours `s ≤ t`. -/
theorem exists_sum_strandChord_of_mem_degreePart_one
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ degreePart k (fun _ : Fin m => SiteKind.asterisk) 1) :
    ∃ r : Fin m × Fin m → k, (∀ p, ¬ p.1 ≤ p.2 → r p = 0) ∧
      x - ∑ p, r p • of k (fun _ : Fin m => SiteKind.asterisk) (strandChord p.1 p.2) ∈
        cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rcases D.card_of_degree_eq_one hD with ⟨hV, hL⟩ | ⟨hV, hL⟩
    · obtain ⟨s, t, hi⟩ := D.exists_iso_strandChord
        (κ := fun _ : Fin m => SiteKind.asterisk) (fun _ => rfl) hV hL
      have hD' : of k (fun _ : Fin m => SiteKind.asterisk) D = of k _ (strandChord s t) :=
        of_iso hi
      by_cases hst : s ≤ t
      · refine ⟨Pi.single (s, t) 1, fun p hp => ?_, ?_⟩
        · rw [Pi.single_apply, if_neg]
          rintro rfl
          exact hp hst
        · rw [Fintype.sum_eq_single (s, t) fun p hp => by
            rw [Pi.single_apply, if_neg hp, zero_smul], Pi.single_eq_same, one_smul, hD', sub_self]
          exact Submodule.zero_mem _
      · have hsw : of k (fun _ : Fin m => SiteKind.asterisk) (strandChord s t) =
            of k _ (strandChord t s) := of_iso (iso_strandChord_comm (fun _ => rfl) t s)
        refine ⟨Pi.single (t, s) 1, fun p hp => ?_, ?_⟩
        · rw [Pi.single_apply, if_neg]
          rintro rfl
          exact hp (le_of_not_ge hst)
        · rw [Fintype.sum_eq_single (t, s) fun p hp => by
            rw [Pi.single_apply, if_neg hp, zero_smul], Pi.single_eq_same, one_smul, hD', hsw,
            sub_self]
          exact Submodule.zero_mem _
    · refine ⟨0, fun _ _ => rfl, ?_⟩
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      exact Submodule.subset_span ⟨D, D.hasCycle_of_card_eq_one hV hL, rfl⟩
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    exact Submodule.zero_mem _
  · rintro a b _ _ ⟨r, hr0, hr⟩ ⟨r', hr0', hr'⟩
    refine ⟨r + r', fun p hp => by rw [Pi.add_apply, hr0 p hp, hr0' p hp, add_zero], ?_⟩
    have h := Submodule.add_mem _ hr hr'
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rwa [sub_add_sub_comm] at h
  · rintro c a _ ⟨r, hr0, hr⟩
    refine ⟨c • r, fun p hp => by rw [Pi.smul_apply, hr0 p hp, smul_zero], ?_⟩
    have h := Submodule.smul_mem _ c hr
    simp only [Pi.smul_apply, smul_assoc]
    rwa [smul_sub, Finset.smul_sum] at h

/-- In degree one the functionals that count the legs of the diagrams without trivalent vertices
see everything but the diagrams with a cycle: an element of degree one on which all of them
vanish is a combination of diagrams with a cycle. -/
theorem mem_cyclePart_of_forall_legCount_eq_zero
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ degreePart k (fun _ : Fin m => SiteKind.asterisk) 1)
    (h : ∀ g : (Fin m → ℕ) → k, legCount k (fun _ : Fin m => SiteKind.asterisk) g x = 0) :
    x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
  classical
  obtain ⟨r, hr0, hr⟩ := exists_sum_strandChord_of_mem_degreePart_one k hx
  have hz : ∀ q, r q = 0 := by
    intro q
    by_cases hq : q.1 ≤ q.2
    · have h1 := legCount_eq_zero_of_mem_cyclePart k _
        (fun c => if c = (strandChord q.1 q.2).numLegs then (1 : k) else 0) hr
      rw [map_sub, h, zero_sub, neg_eq_zero, map_sum, Fintype.sum_eq_single q] at h1
      · rwa [map_smul, legCount_of, if_pos (by rfl), if_pos rfl, smul_eq_mul, mul_one] at h1
      · intro p hp
        rw [map_smul, legCount_of, if_pos (by rfl)]
        by_cases hp' : p.1 ≤ p.2
        · rw [if_neg fun e => hp (strandChord_numLegs_injective hp' hq e), smul_zero]
        · rw [hr0 p hp', zero_smul]
    · exact hr0 q hq
  have h0 : ∑ p, r p • of k (fun _ : Fin m => SiteKind.asterisk) (strandChord p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hz p, zero_smul]
  rwa [h0, sub_zero] at hr

end TangleSpace

end Jacobi

end
