/-
The arcs of a marked tangle diagram: each mark is the start of one arc at most.
-/
import Canon.Lemmas.KhovanovRozansky.ForgetBijective

/-!
# The arcs of a marked tangle diagram

The marks on an oriented segment of a marked tangle diagram, with the end points of the diagram
among them, follow one another in a list, and the arcs are the pairs of consecutive marks.

## Main results

* `FurtherTheorems.TangleCobordism.mem_arcs_iff`: the arcs on the segments and those on the closed
  components without crossings.
* `FurtherTheorems.TangleCobordism.exists_mem_arcs`: a mark is the start of an arc, or the last mark
  before a crossing, or an end point at which the diagram ends.
* `FurtherTheorems.TangleCobordism.nodup_map_fst_arcs`: a mark is the start of one arc at most.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

section Lists

variable {α : Type*}

/-- Consecutive members of a list along which the values of a function grow: there is no value in
between. -/
theorem lt_of_mem_zip_tail (f : α → ℝ) : ∀ {L : List α}, L.Pairwise (fun x y => f x < f y) →
    ∀ {y z}, (y, z) ∈ L.zip L.tail → y ∈ L ∧ z ∈ L ∧ f y < f z ∧ ∀ w ∈ L, f w ∉ Set.Ioo (f y) (f z)
  | [], _, y, z, h => by simp at h
  | [_], _, y, z, h => by simp at h
  | x :: x' :: L, hL, y, z, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨by simp, by simp, h1 _ (by simp), fun w hw hw' => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact lt_irrefl _ hw'.1
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact lt_irrefl _ hw'.2
        · exact lt_asymm hw'.2 ((List.pairwise_cons.1 h2).1 _ hw)
    · obtain ⟨h3, h4, h5, h6⟩ := lt_of_mem_zip_tail f h2 h
      refine ⟨List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4, h5, fun w hw hw' => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact lt_asymm hw'.1 (h1 _ h3)
      · exact h6 _ hw hw'

/-- Every member of a list but the last one is followed by another one. -/
theorem exists_mem_zip_tail_of_ne_getLast : ∀ {L : List α} (hL : L ≠ []) {y : α}, y ∈ L →
    y ≠ L.getLast hL → ∃ z, (y, z) ∈ L.zip L.tail
  | [x], _, y, hy, h => by simp_all
  | x :: x' :: L, _, y, hy, h => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x', by simp⟩
    · obtain ⟨z, hz⟩ := exists_mem_zip_tail_of_ne_getLast (List.cons_ne_nil x' L) hy
        (by simpa using h)
      exact ⟨z, by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hz⟩

/-- Every member of a list but the first one comes after another one. -/
theorem exists_mem_zip_tail_of_ne_head : ∀ {L : List α} (hL : L ≠ []) {y : α}, y ∈ L →
    y ≠ L.head hL → ∃ z, (z, y) ∈ L.zip L.tail
  | [x], _, y, hy, h => by simp_all
  | x :: x' :: L, _, y, hy, h => by
    have hy := (List.mem_cons.1 hy).resolve_left h
    by_cases hyx : y = x'
    · exact ⟨x, by simp [hyx]⟩
    · obtain ⟨z, hz⟩ := exists_mem_zip_tail_of_ne_head (List.cons_ne_nil x' L) hy hyx
      exact ⟨z, by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hz⟩

/-- The first members of the pairs of consecutive members of a list. -/
theorem map_fst_zip_tail : ∀ L : List α, (L.zip L.tail).map Prod.fst = L.dropLast
  | [] => rfl
  | [_] => rfl
  | x :: x' :: L => by simpa using map_fst_zip_tail (x' :: L)

end Lists

variable {a b : ℕ} {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)

/-- The marks on an oriented segment: the end points of the diagram at which it starts or ends,
and the marks in between. -/
theorem mem_arcMarks_iff (e : {d : D.Dart // o.out d = true}) (y : m.Mark o) :
    y ∈ m.arcMarks o e ↔ (∃ p, e.1 = Sum.inr p ∧ y = m.boundaryMark o p) ∨
      (∃ r, y = m.arcMark o e r) ∨ ∃ p, D.edge e.1 = Sum.inr p ∧ y = m.boundaryMark o p := by
  unfold Marking.arcMarks
  rw [List.mem_append, List.mem_append, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · split <;> simp_all
  · simp [List.mem_ofFn, eq_comm]
  · split <;> simp_all

/-- The arcs of a marked diagram are the pairs of consecutive marks on the segments and on the
closed components without crossings. -/
theorem mem_arcs_iff {x : m.Mark o × m.Mark o} :
    x ∈ m.arcs o ↔ (∃ e, x ∈ (m.arcMarks o e).zip (m.arcMarks o e).tail) ∨
      ∃ l r, x = (m.loopMark o l r, m.loopMark o l (finRotate _ r)) := by
  refine List.mem_append.trans (or_congr ?_ ?_)
  · constructor
    · intro h
      obtain ⟨d, -, h⟩ := List.mem_flatMap.1 h
      unfold Marking.arcsAt at h
      split at h
      · exact ⟨_, h⟩
      · simp at h
    · rintro ⟨e, h⟩
      refine List.mem_flatMap.2 ⟨e.1, mem_allDarts _ _, ?_⟩
      unfold Marking.arcsAt
      rwa [dif_pos e.2]
  · simp only [List.mem_flatten, List.mem_ofFn, Marking.loopArcs]
    constructor
    · rintro ⟨L, ⟨l, rfl⟩, h⟩
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 h
      exact ⟨l, r, rfl⟩
    · rintro ⟨l, r, rfl⟩
      exact ⟨_, ⟨l, rfl⟩, List.mem_ofFn.2 ⟨r, rfl⟩⟩

/-- A mark is the start of an arc, or the last mark before a crossing, or an end point at which the
diagram ends. -/
theorem exists_mem_arcs (y : m.Mark o) : (∃ z, (y, z) ∈ m.arcs o) ∨
    (∃ x, o.out (Sum.inl x) = false ∧ m.nearMark o (Sum.inl x) = y) ∨
      ∃ p, o.out (Sum.inr p) = false ∧ m.boundaryMark o p = y := by
  have key : ∀ e, y ∈ m.arcMarks o e → (∃ z, (y, z) ∈ m.arcs o) ∨
      (∃ x, o.out (Sum.inl x) = false ∧ m.nearMark o (Sum.inl x) = y) ∨
        ∃ p, o.out (Sum.inr p) = false ∧ m.boundaryMark o p = y := by
    intro e hy
    by_cases h : y = m.lastMark o e
    · have h1 : o.out (D.edge e.1) = false := by rw [o.out_edge, e.2]; rfl
      have h2 := m.nearMark_edge o e
      right
      rcases he : D.edge e.1 with x | p
      · rw [he] at h1 h2
        exact Or.inl ⟨x, h1, h2.trans h.symm⟩
      · rw [he] at h1 h2
        exact Or.inr ⟨p, h1, (m.nearMark_boundary o p).symm.trans (h2.trans h.symm)⟩
    · obtain ⟨z, hz⟩ := exists_mem_zip_tail_of_ne_getLast (m.arcMarks_ne_nil o e) hy h
      exact Or.inl ⟨z, (mem_arcs_iff m o).2 (Or.inl ⟨e, hz⟩)⟩
  rcases y with p | ⟨e, r⟩ | ⟨l, r⟩
  · rcases hp : o.out (Sum.inr p) with _ | _
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    · exact key ⟨_, hp⟩ ((mem_arcMarks_iff m o _ _).2 (Or.inl ⟨p, rfl, rfl⟩))
  · exact key e ((mem_arcMarks_iff m o _ _).2 (Or.inr (Or.inl ⟨r, rfl⟩)))
  · exact Or.inl ⟨_, (mem_arcs_iff m o).2 (Or.inr ⟨l, r, rfl⟩)⟩

/-- A mark is the end of an arc, or the first mark after a crossing, or an end point at which the
diagram starts. -/
theorem exists_mem_arcs_right (y : m.Mark o) : (∃ z, (z, y) ∈ m.arcs o) ∨
    (∃ x, o.out (Sum.inl x) = true ∧ m.nearMark o (Sum.inl x) = y) ∨
      ∃ p, o.out (Sum.inr p) = true ∧ m.boundaryMark o p = y := by
  have key : ∀ e, y ∈ m.arcMarks o e → (∃ z, (z, y) ∈ m.arcs o) ∨
      (∃ x, o.out (Sum.inl x) = true ∧ m.nearMark o (Sum.inl x) = y) ∨
        ∃ p, o.out (Sum.inr p) = true ∧ m.boundaryMark o p = y := by
    intro e hy
    by_cases h : y = m.firstMark o e
    · right
      obtain ⟨x | p, he⟩ := e
      · exact Or.inl ⟨x, he, (m.nearMark_start o ⟨_, he⟩).trans h.symm⟩
      · exact Or.inr ⟨p, he, (m.firstMark_of_boundary o p he).symm.trans h.symm⟩
    · obtain ⟨z, hz⟩ := exists_mem_zip_tail_of_ne_head (m.arcMarks_ne_nil o e) hy h
      exact Or.inl ⟨z, (mem_arcs_iff m o).2 (Or.inl ⟨e, hz⟩)⟩
  rcases y with p | ⟨e, r⟩ | ⟨l, r⟩
  · rcases hp : o.out (Sum.inr p) with _ | _
    · exact key ⟨D.edge (Sum.inr p), by rw [o.out_edge, hp]; rfl⟩
        ((mem_arcMarks_iff m o _ _).2 (Or.inr (Or.inr ⟨p, D.edge_edge _, rfl⟩)))
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · exact key e ((mem_arcMarks_iff m o _ _).2 (Or.inr (Or.inl ⟨r, rfl⟩)))
  · exact Or.inl ⟨_, (mem_arcs_iff m o).2 (Or.inr ⟨l, (finRotate _).symm r,
      by rw [Equiv.apply_symm_apply]; rfl⟩)⟩

/-- The marks at which the arcs on a segment start. -/
theorem mem_dropLast_arcMarks {e : {d : D.Dart // o.out d = true}} {y : m.Mark o}
    (h : y ∈ (m.arcMarks o e).dropLast) :
    (∃ p, e.1 = Sum.inr p ∧ y = m.boundaryMark o p) ∨ ∃ r, y = m.arcMark o e r := by
  have key : y ∈ (match e.1 with
      | Sum.inr p => [m.boundaryMark o p]
      | Sum.inl _ => []) ++ List.ofFn (m.arcMark o e) := by
    unfold Marking.arcMarks at h
    generalize D.edge e.1 = q at h
    rcases q with x | p
    · rw [List.append_nil] at h
      exact List.dropLast_subset _ h
    · rwa [List.dropLast_concat] at h
  rcases List.mem_append.1 key with h | h
  · left
    split at h <;> simp_all
  · right
    simpa [List.mem_ofFn, eq_comm] using h

/-- The marks on an oriented segment are different. -/
theorem nodup_arcMarks (e : {d : D.Dart // o.out d = true}) : (m.arcMarks o e).Nodup := by
  have h1 : (List.ofFn (m.arcMark o e)).Nodup :=
    List.nodup_ofFn.2 fun r r' h => by simpa [Marking.arcMark] using h
  have h2 := D.edge_ne e.1
  unfold Marking.arcMarks
  generalize D.edge e.1 = q at h2
  obtain ⟨e, he⟩ := e
  rcases e with x | p <;> rcases q with y | q <;>
    simp_all [List.nodup_append, List.mem_ofFn, Marking.boundaryMark, Marking.arcMark, eq_comm]

/-- A mark is the start of one arc at most. -/
theorem nodup_map_fst_arcs : ((m.arcs o).map Prod.fst).Nodup := by
  have h1 : ∀ d, ((m.arcsAt o d).map Prod.fst).Nodup ∧ ∀ y ∈ (m.arcsAt o d).map Prod.fst,
      (∃ p, d = Sum.inr p ∧ y = m.boundaryMark o p) ∨ ∃ hd r, y = m.arcMark o ⟨d, hd⟩ r := by
    intro d
    unfold Marking.arcsAt
    split
    · next hd =>
      rw [map_fst_zip_tail]
      refine ⟨(List.dropLast_sublist _).nodup (nodup_arcMarks m o _), fun y hy => ?_⟩
      rcases mem_dropLast_arcMarks m o hy with h | ⟨r, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hd, r, h⟩
    · simp
  show (List.map Prod.fst (_ ++ _)).Nodup
  rw [List.map_append, List.map_flatMap, List.map_flatten, List.nodup_append,
    List.nodup_flatMap, List.nodup_flatten]
  refine ⟨⟨fun d _ => (h1 d).1, (LinkMarking.nodup_darts _).imp fun {d d'} hne => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y hy hy'
    rcases (h1 d).2 y hy with ⟨p, rfl, rfl⟩ | ⟨hd, r, rfl⟩ <;>
      rcases (h1 d').2 _ hy' with ⟨p', rfl, h⟩ | ⟨hd', r', h⟩
    · exact hne (congrArg Sum.inr (Sum.inl.inj h))
    · simp [Marking.boundaryMark, Marking.arcMark] at h
    · simp [Marking.boundaryMark, Marking.arcMark] at h
    · exact hne (congrArg (fun y => y.1.1) (Sum.inl.inj (Sum.inr.inj h)))
  · intro L hL
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    rw [Marking.loopArcs, List.map_ofFn, List.nodup_ofFn]
    exact fun r r' h => by simpa [Marking.loopMark] using h
  · rw [List.map_ofFn, List.pairwise_ofFn]
    intro l l' hl x hx hx'
    simp only [Function.comp_apply, Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hx hx'
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', h⟩ := hx'
    exact hl.ne (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj h))).symm
  · intro x hx y hy
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hx
    obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    simp only [Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hy
    obtain ⟨r', rfl⟩ := hy
    rcases (h1 d).2 x hd with ⟨p, rfl, rfl⟩ | ⟨_, r, rfl⟩ <;>
      simp [Marking.arcMark, Marking.loopMark, Marking.boundaryMark]

/-- No arc starts at the last mark before a crossing. -/
theorem nearMark_notMem_arcs {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = false)
    (z : m.Mark o) : (m.nearMark o (Sum.inl x), z) ∉ m.arcs o := by
  obtain ⟨e, he⟩ : ∃ e : {d : D.Dart // o.out d = true}, D.edge e.1 = Sum.inl x :=
    ⟨⟨D.edge (Sum.inl x), by rw [o.out_edge, hx]; rfl⟩, D.edge_edge _⟩
  rw [← he, m.nearMark_edge o e]
  have h0 := m.arcMarks_ne_nil o e
  have hlast : m.lastMark o e ∉ (m.arcMarks o e).dropLast := by
    have h1 := nodup_arcMarks m o e
    rw [← List.dropLast_append_getLast h0, List.nodup_append] at h1
    exact fun h => h1.2.2 _ h _ (List.mem_singleton_self _) rfl
  have hmem := (mem_arcMarks_iff m o e (m.lastMark o e)).1 (List.getLast_mem h0)
  generalize m.lastMark o e = y at hlast hmem
  intro h
  rcases (mem_arcs_iff m o).1 h with ⟨e', h⟩ | ⟨l, r, h⟩
  · have h1 : y ∈ (m.arcMarks o e').dropLast := by
      rw [← map_fst_zip_tail]
      exact List.mem_map.2 ⟨_, h, rfl⟩
    refine hlast ?_
    suffices e' = e from this ▸ h1
    rcases hmem with ⟨p, hp, rfl⟩ | ⟨r, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases mem_dropLast_arcMarks m o h1 with ⟨q, hq, h2⟩ | ⟨r, h2⟩
      · exact Subtype.ext (hq.trans ((congrArg Sum.inr (Sum.inl.inj h2).symm).trans hp.symm))
      · simp [Marking.boundaryMark, Marking.arcMark] at h2
    · rcases mem_dropLast_arcMarks m o h1 with ⟨q, hq, h2⟩ | ⟨r', h2⟩
      · simp [Marking.boundaryMark, Marking.arcMark] at h2
      · exact (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h2))).symm
    · rw [he] at hp
      simp at hp
  · rcases hmem with ⟨p, hp, rfl⟩ | ⟨r, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      simp [Marking.boundaryMark, Marking.arcMark, Marking.loopMark] at h

/-- No arc starts at an end point at which the diagram ends. -/
theorem out_of_mem_arcs {p : Fin a ⊕ Fin b} {z : m.Mark o}
    (h : (m.boundaryMark o p, z) ∈ m.arcs o) : o.out (Sum.inr p) = true := by
  rcases (mem_arcs_iff _ _).1 h with ⟨e, h⟩ | ⟨l, r, h⟩
  · have h1 : m.boundaryMark o p ∈ (m.arcMarks o e).dropLast := by
      rw [← map_fst_zip_tail]
      exact List.mem_map.2 ⟨_, h, rfl⟩
    rcases mem_dropLast_arcMarks _ _ h1 with ⟨q, hq, h2⟩ | ⟨r, h2⟩
    · rw [Sum.inl.inj h2, ← hq]
      exact e.2
    · simp [Marking.boundaryMark, Marking.arcMark] at h2
  · simp [Marking.boundaryMark, Marking.loopMark] at h

/-- No arc ends at an end point at which the diagram starts. -/
theorem out_of_mem_arcs_right {p : Fin a ⊕ Fin b} {y : m.Mark o}
    (h : (y, m.boundaryMark o p) ∈ m.arcs o) : o.out (Sum.inr p) = false := by
  rcases (mem_arcs_iff _ _).1 h with ⟨e, h⟩ | ⟨l, r, h⟩
  · have h1 : m.boundaryMark o p ∈ (m.arcMarks o e).tail := (List.of_mem_zip h).2
    rcases (mem_arcMarks_iff m o e _).1 (List.mem_of_mem_tail h1) with
      ⟨q, hq, h2⟩ | ⟨r, h2⟩ | ⟨q, hq, h2⟩
    · obtain rfl : p = q := Sum.inl.inj h2
      obtain ⟨e, he⟩ := e
      subst hq
      have h3 : m.boundaryMark o p = (m.arcMarks o ⟨_, he⟩).head (m.arcMarks_ne_nil o _) :=
        (m.firstMark_of_boundary o p he).symm
      have h4 := nodup_arcMarks m o ⟨_, he⟩
      rw [← List.cons_head_tail (m.arcMarks_ne_nil o ⟨_, he⟩), List.nodup_cons, ← h3] at h4
      exact absurd h1 h4.1
    · simp [Marking.boundaryMark, Marking.arcMark] at h2
    · obtain rfl : p = q := Sum.inl.inj h2
      rw [← hq, o.out_edge, e.2]
      rfl
  · simp [Marking.boundaryMark, Marking.loopMark] at h

/-- If an end point is the mark next to a crossing, the strand runs from the one to the other. -/
theorem out_of_nearMark_eq {x : D.Crossing × ZMod 4} {p : Fin a ⊕ Fin b}
    (h : m.nearMark o (Sum.inl x) = m.boundaryMark o p) :
    o.out (Sum.inr p) = !o.out (Sum.inl x) := by
  have key : ∀ e : {d : D.Dart // o.out d = true}, m.boundaryMark o p ∈ m.arcMarks o e →
      e.1 = Sum.inr p ∨ D.edge e.1 = Sum.inr p := by
    intro e he
    rcases (mem_arcMarks_iff m o e _).1 he with ⟨q, hq, h1⟩ | ⟨r, h1⟩ | ⟨q, hq, h1⟩
    · exact Or.inl (hq.trans (congrArg Sum.inr (Sum.inl.inj h1).symm))
    · simp [Marking.boundaryMark, Marking.arcMark] at h1
    · exact Or.inr (hq.trans (congrArg Sum.inr (Sum.inl.inj h1).symm))
  rcases hx : o.out (Sum.inl x) with _ | _
  · obtain ⟨e, he⟩ : ∃ e : {d : D.Dart // o.out d = true}, D.edge e.1 = Sum.inl x :=
      ⟨⟨D.edge (Sum.inl x), by rw [o.out_edge, hx]; rfl⟩, D.edge_edge _⟩
    rw [← he, m.nearMark_edge o e] at h
    rcases key e (h ▸ List.getLast_mem _) with h1 | h1
    · rw [← h1, e.2]
      rfl
    · simp [he] at h1
  · rw [m.nearMark_start o ⟨_, hx⟩] at h
    rcases key ⟨_, hx⟩ (h ▸ List.head_mem _) with h1 | h1
    · simp at h1
    · rw [← h1, o.out_edge, hx]

end FurtherTheorems.TangleCobordism
