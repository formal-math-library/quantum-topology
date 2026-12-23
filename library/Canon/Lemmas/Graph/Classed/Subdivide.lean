import Canon.Lemmas.Graph.Classed.EndsTutteSum

/-!
# An edge cut in two: the Tutte sum composes the weights in series

* `Graph.endsTutteSum_subdivide`: for a finite multigraph given by two maps of ends, cutting the
  edge `i` in two by a new vertex turns the Tutte sum into the Tutte sum of the graph before
  with the weights of the two halves composed in series on `i`.
* `Graph.Classed.tutteSum_subdivide`: the same for the step `Graph.Classed.subdivide` on a
  multigraph with classes given by a list of edges.
-/

namespace Graph

open Relation Finset

section Classes

variable {V E : Type*} [DecidableEq E]

/-- The first ends of the edges of a multigraph with one edge `i` cut in two by a new vertex:
the edges are the old ones and one new edge, the second half of `i`, which starts at the second
end of `i`. -/
def subdivideSource (s t : E → V) (i : E) : E ⊕ Fin 1 → V ⊕ Fin 1 :=
  Sum.elim (fun e => Sum.inl (s e)) fun _ => Sum.inl (t i)

/-- The second ends of the edges of a multigraph with one edge `i` cut in two by a new vertex:
the edge `i` and the new edge end at the new vertex. -/
def subdivideTarget (t : E → V) (i : E) : E ⊕ Fin 1 → V ⊕ Fin 1 :=
  Sum.elim (fun e => if e = i then Sum.inr 0 else Sum.inl (t e)) fun _ => Sum.inr 0

variable (s t : E → V) {i : E} {B : Finset E}

/-- Without the two halves of the cut edge the new vertex is a class of its own. -/
theorem endsClasses_subdivide_neither [Finite V] (hi : i ∉ B) :
    endsClasses (subdivideSource s t i) (subdivideTarget t i) (B.disjSum ∅) =
      endsClasses s t B + 1 := by
  have h := natCard_quotient_eqvGen_sum (F := Fin 1) fun x y : V => ∃ e ∈ B, x = s e ∧ y = t e
  rw [Nat.card_eq_fintype_card (α := Fin 1), Fintype.card_fin] at h
  rw [endsClasses, endsClasses, ← h]
  refine natCard_quotient_eqvGen_congr (Equiv.refl _) ?_ ?_
  · rintro p q ⟨e', he', rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩ := Finset.mem_disjSum.1 he'
    · have hne : e ≠ i := fun h => hi (h ▸ he)
      refine EqvGen.rel _ _ ⟨s e, t e, ⟨e, he, rfl, rfl⟩, rfl, ?_⟩
      simp [subdivideTarget, hne]
    · exact absurd hu (Finset.notMem_empty u)
  · rintro p q ⟨x, y, ⟨e, he, rfl, rfl⟩, rfl, rfl⟩
    have hne : e ≠ i := fun h => hi (h ▸ he)
    exact EqvGen.rel _ _ ⟨Sum.inl e, Finset.inl_mem_disjSum.2 he, rfl, by
      simp [subdivideTarget, hne]⟩

/-- With the second half of the cut edge alone, the new vertex hangs at the second end. -/
theorem endsClasses_subdivide_second (hi : i ∉ B) :
    endsClasses (subdivideSource s t i) (subdivideTarget t i) (B.disjSum {0}) =
      endsClasses s t B := by
  refine (natCard_quotient_eqvGen_of_retract
    (r := fun x y : V => ∃ e ∈ B, x = s e ∧ y = t e) Sum.inl (Sum.elim id fun _ => t i)
    (fun _ => rfl) ?_ ?_ ?_).symm
  · rintro x x' ⟨e, he, rfl, rfl⟩
    have hne : e ≠ i := fun h => hi (h ▸ he)
    exact EqvGen.rel _ _ ⟨Sum.inl e, Finset.inl_mem_disjSum.2 he, rfl, by
      simp [subdivideTarget, hne]⟩
  · rintro y y' ⟨e', he', rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩ := Finset.mem_disjSum.1 he'
    · have hne : e ≠ i := fun h => hi (h ▸ he)
      have ht : subdivideTarget t i (Sum.inl e) = Sum.inl (t e) := by
        simp [subdivideTarget, hne]
      rw [ht]
      exact EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    · exact EqvGen.refl _
  · rintro (x | u)
    · exact EqvGen.refl _
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact EqvGen.rel _ _ ⟨Sum.inr 0, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self 0),
        rfl, rfl⟩

/-- With the first half of the cut edge alone, the new vertex hangs at the first end. -/
theorem endsClasses_subdivide_first (hi : i ∉ B) :
    endsClasses (subdivideSource s t i) (subdivideTarget t i) ((insert i B).disjSum ∅) =
      endsClasses s t B := by
  have hti : subdivideTarget t i (Sum.inl i) = Sum.inr 0 := by simp [subdivideTarget]
  refine (natCard_quotient_eqvGen_of_retract
    (r := fun x y : V => ∃ e ∈ B, x = s e ∧ y = t e) Sum.inl (Sum.elim id fun _ => s i)
    (fun _ => rfl) ?_ ?_ ?_).symm
  · rintro x x' ⟨e, he, rfl, rfl⟩
    have hne : e ≠ i := fun h => hi (h ▸ he)
    exact EqvGen.rel _ _ ⟨Sum.inl e,
      Finset.inl_mem_disjSum.2 (Finset.mem_insert_of_mem he), rfl, by
        simp [subdivideTarget, hne]⟩
  · rintro y y' ⟨e', he', rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩ := Finset.mem_disjSum.1 he'
    · rcases Finset.mem_insert.1 he with rfl | he
      · rw [hti]
        exact EqvGen.refl _
      · have hne : e ≠ i := fun h => hi (h ▸ he)
        have ht : subdivideTarget t i (Sum.inl e) = Sum.inl (t e) := by
          simp [subdivideTarget, hne]
        rw [ht]
        exact EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    · exact absurd hu (Finset.notMem_empty u)
  · rintro (x | u)
    · exact EqvGen.refl _
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact EqvGen.rel _ _ ⟨Sum.inl i,
        Finset.inl_mem_disjSum.2 (Finset.mem_insert_self i B), rfl, hti.symm⟩

/-- With both halves of the cut edge, the classes are those of the graph with the edge. -/
theorem endsClasses_subdivide_both (hi : i ∉ B) :
    endsClasses (subdivideSource s t i) (subdivideTarget t i) ((insert i B).disjSum {0}) =
      endsClasses s t (insert i B) := by
  have hti : subdivideTarget t i (Sum.inl i) = Sum.inr 0 := by simp [subdivideTarget]
  have h1 : EqvGen (fun x y : V ⊕ Fin 1 => ∃ e ∈ (insert i B).disjSum {0},
      x = subdivideSource s t i e ∧ y = subdivideTarget t i e) (Sum.inl (s i)) (Sum.inr 0) :=
    EqvGen.rel _ _ ⟨Sum.inl i, Finset.inl_mem_disjSum.2 (Finset.mem_insert_self i B), rfl, hti.symm⟩
  have h2 : EqvGen (fun x y : V ⊕ Fin 1 => ∃ e ∈ (insert i B).disjSum {0},
      x = subdivideSource s t i e ∧ y = subdivideTarget t i e) (Sum.inl (t i)) (Sum.inr 0) :=
    EqvGen.rel _ _ ⟨Sum.inr 0, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self 0), rfl, rfl⟩
  refine (natCard_quotient_eqvGen_of_retract
    (r := fun x y : V => ∃ e ∈ insert i B, x = s e ∧ y = t e) Sum.inl
    (Sum.elim id fun _ => s i) (fun _ => rfl) ?_ ?_ ?_).symm
  · rintro x x' ⟨e, he, rfl, rfl⟩
    rcases Finset.mem_insert.1 he with rfl | he'
    · exact EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ h2)
    · have hne : e ≠ i := fun h => hi (h ▸ he')
      exact EqvGen.rel _ _ ⟨Sum.inl e, Finset.inl_mem_disjSum.2 he, rfl, by
        simp [subdivideTarget, hne]⟩
  · rintro y y' ⟨e', he', rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩ := Finset.mem_disjSum.1 he'
    · rcases Finset.mem_insert.1 he with rfl | he''
      · rw [hti]
        exact EqvGen.refl _
      · have hne : e ≠ i := fun h => hi (h ▸ he'')
        have ht : subdivideTarget t i (Sum.inl e) = Sum.inl (t e) := by
          simp [subdivideTarget, hne]
        rw [ht]
        exact EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨i, Finset.mem_insert_self i B, rfl, rfl⟩)
  · rintro (x | u)
    · exact EqvGen.refl _
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact h1

end Classes

section Sum

variable {R : Type*} [CommRing R] {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- **An edge cut in two, for a multigraph given by two maps of ends.** Cutting the edge `i` in
two by a new vertex, with the weights `w i` on the first half and `wn` on the second half,
gives the Tutte sum of the graph before with the weights of the two halves composed in series
on `i`. -/
theorem endsTutteSum_subdivide (a b : R) (s t : E → V) (i : E) (w : E → R × R) (wn : R × R) :
    endsTutteSum a b (subdivideSource s t i) (subdivideTarget t i) (Sum.elim w fun _ => wn) =
      endsTutteSum a b s t (Function.update w i (serWeight a (w i) wn)) := by
  have hsum : ∀ g : Finset (Fin 1) → R, ∑ U, g U = g ∅ + g {0} := fun g => by
    have hU : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [hU, Finset.sum_pair (by decide)]
  have hcard : Fintype.card (V ⊕ Fin 1) = Fintype.card V + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have huniv : endsClasses (subdivideSource s t i) (subdivideTarget t i) Finset.univ =
      endsClasses s t Finset.univ := by
    have h := endsClasses_subdivide_both s t (Finset.notMem_erase i Finset.univ)
    rwa [Finset.insert_erase (Finset.mem_univ i),
      show ({0} : Finset (Fin 1)) = Finset.univ from rfl, Finset.univ_disjSum_univ] at h
  -- the product of the weights over the edges of the new graph
  have hprod : ∀ (A : Finset E) (U : Finset (Fin 1)),
      (∏ x : E ⊕ Fin 1, if x ∈ A.disjSum U then ((Sum.elim w fun _ => wn) x).1
        else ((Sum.elim w fun _ => wn) x).2) =
      (∏ e, if e ∈ A then (w e).1 else (w e).2) * if (0 : Fin 1) ∈ U then wn.1 else wn.2 := by
    intro A U
    rw [Fintype.prod_sum_type, Fin.prod_univ_one]
    simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Sum.elim_inl, Sum.elim_inr]
  -- the product over the edges, the edge `i` apart
  have hsplit : ∀ (A : Finset E) (w₀ : E → R × R),
      (∏ e, if e ∈ A then (w₀ e).1 else (w₀ e).2) =
        (if i ∈ A then (w₀ i).1 else (w₀ i).2) *
          ∏ e ∈ Finset.univ.erase i, if e ∈ A then (w₀ e).1 else (w₀ e).2 := fun A w₀ =>
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  unfold endsTutteSum
  rw [← Fintype.sum_equiv Finset.sumEquiv.symm.toEquiv
    (fun p : Finset E × Finset (Fin 1) =>
      (a - 1) ^ ((Fintype.card (V ⊕ Fin 1) -
          endsClasses (subdivideSource s t i) (subdivideTarget t i) Finset.univ) -
          (Fintype.card (V ⊕ Fin 1) -
            endsClasses (subdivideSource s t i) (subdivideTarget t i) (p.1.disjSum p.2))) *
        (b - 1) ^ ((p.1.disjSum p.2).card - (Fintype.card (V ⊕ Fin 1) -
            endsClasses (subdivideSource s t i) (subdivideTarget t i) (p.1.disjSum p.2))) *
          ∏ x : E ⊕ Fin 1, if x ∈ p.1.disjSum p.2 then ((Sum.elim w fun _ => wn) x).1
            else ((Sum.elim w fun _ => wn) x).2) _ fun p => rfl,
    Fintype.sum_prod_type]
  simp only [hsum]
  rw [sum_finset_eq_sum_powerset_erase i, sum_finset_eq_sum_powerset_erase i]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hi : i ∉ B := fun h => Finset.notMem_erase i Finset.univ (Finset.mem_powerset.1 hB h)
  have hKN := endsClasses_le_card s t B
  have hK1N := endsClasses_le_card s t (insert i B)
  have hcN := endsClasses_le_card s t Finset.univ
  have hcK := endsClasses_anti s t (Finset.subset_univ B)
  -- the weights of the other edges
  have hP1 : (∏ e ∈ Finset.univ.erase i, if e ∈ insert i B then (w e).1 else (w e).2) =
      ∏ e ∈ Finset.univ.erase i, if e ∈ B then (w e).1 else (w e).2 :=
    Finset.prod_congr rfl fun e he =>
      if_congr (by rw [Finset.mem_insert, or_iff_right (Finset.ne_of_mem_erase he)]) rfl rfl
  have hP2 : ∀ A : Finset E, (∏ e ∈ Finset.univ.erase i,
      if e ∈ A then (Function.update w i (serWeight a (w i) wn) e).1
        else (Function.update w i (serWeight a (w i) wn) e).2) =
      ∏ e ∈ Finset.univ.erase i, if e ∈ A then (w e).1 else (w e).2 := fun A =>
    Finset.prod_congr rfl fun e he => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hprod, hprod, hprod, hprod, hsplit B w, hsplit (insert i B) w,
    hsplit B (Function.update _ _ _), hsplit (insert i B) (Function.update _ _ _), hP2, hP2,
    hP1, huniv, endsClasses_subdivide_neither s t hi, endsClasses_subdivide_second s t hi,
    endsClasses_subdivide_first s t hi, endsClasses_subdivide_both s t hi, hcard,
    Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum,
    Finset.card_insert_of_notMem hi, Finset.card_empty, Finset.card_singleton,
    Function.update_self]
  simp only [if_neg hi, if_pos (Finset.mem_insert_self i B),
    if_neg (Finset.notMem_empty (0 : Fin 1)), if_pos (Finset.mem_singleton_self (0 : Fin 1))]
  have e1 : Fintype.card V + 1 - endsClasses s t Finset.univ -
      (Fintype.card V + 1 - (endsClasses s t B + 1)) =
      Fintype.card V - endsClasses s t Finset.univ - (Fintype.card V - endsClasses s t B) + 1 := by
    omega
  have e2 : Fintype.card V + 1 - endsClasses s t Finset.univ -
      (Fintype.card V + 1 - endsClasses s t B) =
      Fintype.card V - endsClasses s t Finset.univ - (Fintype.card V - endsClasses s t B) := by
    omega
  have e3 : Fintype.card V + 1 - endsClasses s t Finset.univ -
      (Fintype.card V + 1 - endsClasses s t (insert i B)) =
      Fintype.card V - endsClasses s t Finset.univ -
        (Fintype.card V - endsClasses s t (insert i B)) := by
    omega
  have e4 : B.card + 0 - (Fintype.card V + 1 - (endsClasses s t B + 1)) =
      B.card - (Fintype.card V - endsClasses s t B) := by
    omega
  have e5 : B.card + 1 - (Fintype.card V + 1 - endsClasses s t B) =
      B.card - (Fintype.card V - endsClasses s t B) := by
    omega
  have e7 : B.card + 1 + 1 - (Fintype.card V + 1 - endsClasses s t (insert i B)) =
      B.card + 1 - (Fintype.card V - endsClasses s t (insert i B)) := by
    omega
  rw [e1, e2, e3, e4, e5, e7, pow_succ]
  simp only [serWeight]
  ring

end Sum

section List

variable {R : Type*} [CommRing R]

/-- **An edge cut in two, for edge lists.** Let `es'` be an edge list on `n + 1` vertices with
one more edge than the list `es` on `n` vertices: the edge `i` of `es` with its second end
replaced by the new vertex, the other edges of `es`, and at the end the edge from the second
end of the edge `i` to the new vertex. Then the Tutte sum of `es'` is the Tutte sum of `es`
with the weights of the two halves composed in series on the edge `i`. -/
theorem tutteSum_eq_tutteSum_update_serWeight (a b : R) {n : ℕ} (es : List (Fin n × Fin n))
    (es' : List (Fin (n + 1) × Fin (n + 1))) {i : ℕ} (hi : i < es.length)
    (hlen : es'.length = es.length + 1)
    (hget : ∀ (j : ℕ) (hj : j < es.length), es'[j] =
      if j = i then (es[i].1.castSucc, Fin.last n) else (es[j].1.castSucc, es[j].2.castSucc))
    (hlast : es'[es.length] = (es[i].2.castSucc, Fin.last n)) (w : ℕ → R × R) :
    tutteSum a b es' w =
      tutteSum a b es (Function.update w i (serWeight a (w i) (w es.length))) := by
  rw [tutteSum_eq_endsTutteSum, tutteSum_eq_endsTutteSum]
  have habs := endsTutteSum_subdivide a b (fun e : Fin es.length => es[e].1)
    (fun e : Fin es.length => es[e].2) ⟨i, hi⟩ (fun e => w e) (w es.length)
  have hw : (fun e : Fin es.length =>
      Function.update w i (serWeight a (w i) (w es.length)) e) =
      Function.update (fun e : Fin es.length => w e) ⟨i, hi⟩
        (serWeight a (w i) (w es.length)) := by
    funext e
    by_cases h : e = ⟨i, hi⟩
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Fin.ext h')]
  rw [hw, ← habs]
  symm
  refine endsTutteSum_congr a b (finSumFinEquiv.trans (finCongr hlen.symm)) finSumFinEquiv
    ?_ ?_ ?_
  · rintro (e | u)
    · have hval : ((finSumFinEquiv.trans (finCongr hlen.symm) (Sum.inl e) :
          Fin es'.length) : ℕ) = e := by simp
      simp only [Fin.getElem_fin, hval, subdivideSource, Sum.elim_inl,
        finSumFinEquiv_apply_left, hget e e.isLt]
      split_ifs with h
      · simp only [h]
        rfl
      · rfl
    · have hval : ((finSumFinEquiv.trans (finCongr hlen.symm) (Sum.inr u) :
          Fin es'.length) : ℕ) = es.length := by simp
      simp only [Fin.getElem_fin, hval, subdivideSource, Sum.elim_inr,
        finSumFinEquiv_apply_left, hlast]
      rfl
  · rintro (e | u)
    · have hval : ((finSumFinEquiv.trans (finCongr hlen.symm) (Sum.inl e) :
          Fin es'.length) : ℕ) = e := by simp
      simp only [Fin.getElem_fin, hval, subdivideTarget, Sum.elim_inl, hget e e.isLt]
      by_cases h : (e : ℕ) = i
      · rw [if_pos h, if_pos (Fin.ext h)]
        exact Fin.ext (by simp)
      · rw [if_neg h, if_neg fun h' => h (congrArg Fin.val h')]
        rfl
    · have hval : ((finSumFinEquiv.trans (finCongr hlen.symm) (Sum.inr u) :
          Fin es'.length) : ℕ) = es.length := by simp
      simp only [Fin.getElem_fin, hval, subdivideTarget, Sum.elim_inr, hlast]
      exact Fin.ext (by simp)
  · rintro (e | u)
    · simp
    · simp

end List

section Classed

variable {R : Type*} [CommRing R] {r : ℕ}

/-- **An edge cut in two.** Cutting the `i`-th edge of a multigraph with classes in two by a
new vertex turns the Tutte sum with two weights on every edge into the Tutte sum of the
multigraph before, with the weight of the `i`-th edge and the weight of the new edge composed
in series on the `i`-th edge. -/
theorem Classed.tutteSum_subdivide (a b : R) (G : Classed r) {i : ℕ} (hi : i < G.2.length)
    (w : ℕ → R × R) :
    tutteSum a b (G.subdivide i).edges w =
      tutteSum a b G.edges (Function.update w i (serWeight a (w i) (w G.2.length))) := by
  obtain ⟨n, l⟩ := G
  have hi' : i < l.length := hi
  have hsub : Classed.subdivide i (⟨n, l⟩ : Classed r) =
      ⟨n + 1, (l.map fun e' => ((e'.1.1.castSucc, e'.1.2.castSucc), e'.2)).set i
        ((l[i].1.1.castSucc, Fin.last n), l[i].2) ++
          [((l[i].1.2.castSucc, Fin.last n), l[i].2)]⟩ := by
    simp only [Classed.subdivide, List.getElem?_eq_getElem hi']
  have hlen : (Classed.edges (⟨n, l⟩ : Classed r)).length = l.length := List.length_map _
  rw [hsub]
  have key := tutteSum_eq_tutteSum_update_serWeight a b (Classed.edges (⟨n, l⟩ : Classed r))
    (Classed.edges (⟨n + 1, (l.map fun e' => ((e'.1.1.castSucc, e'.1.2.castSucc), e'.2)).set i
        ((l[i].1.1.castSucc, Fin.last n), l[i].2) ++
          [((l[i].1.2.castSucc, Fin.last n), l[i].2)]⟩ : Classed r)) (i := i)
    (by rw [hlen]; exact hi') (by simp [Classed.edges]) ?_ ?_ w
  · rw [hlen] at key
    exact key
  · intro j hj
    have hj' : j < l.length := by rwa [hlen] at hj
    simp only [Classed.edges, List.map_append, List.map_set, List.map_map, List.map_cons,
      List.map_nil]
    rw [List.getElem_append_left (by simpa using hj'), List.getElem_set]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h h'.symm]
      simp
  · simp only [Classed.edges, List.map_append, List.map_set, List.map_map, List.map_cons,
      List.map_nil]
    rw [List.getElem_append_right (by simp)]
    simp

end Classed

end Graph
