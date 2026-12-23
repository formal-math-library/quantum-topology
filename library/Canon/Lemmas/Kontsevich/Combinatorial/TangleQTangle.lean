/-
Parenthesised tangle diagrams as q-tangle diagrams.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.Lemmas.StandardForms.AssociatorIndependence.Walk

/-!
# Parenthesised tangle diagrams as q-tangle diagrams

The decomposed tangles with numbered arcs and circles are among the decomposed q-tangles with named
components: the levels and the walks are the same.

## Main results

* `StandardForms.AssociatorIndependence.TangleDiagram.exists_qTangleDecomposition`
-/

namespace StandardForms.AssociatorIndependence.TangleDiagram

open FiniteTypeFoundations Kontsevich

variable {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

/-- The next point along a strand, for both kinds of diagrams. -/
theorem next?_eq {x : ℕ × ℕ} (hx : x ∈ allPoints u T.slices) :
    QTangle.next? u T.slices x = nextPoint u T.slices x := by
  have hrows : (Level.shapes T.slices).map Level.Shape.row = QTangle.rows T.slices := by
    rw [Level.shapes, List.map_map]
    rfl
  have hle := (T.mem_allPoints.1 hx).1
  have hup : QTangle.isUp u T.slices x = isUpAt u T.slices x := rfl
  rw [QTangle.next?, nextPoint, hrows, isLeaving, hup]
  cases isUpAt u T.slices x
  · by_cases h : x.1 = T.slices.length
    · simp [h]
    · simp [h, lt_of_le_of_ne hle h]
      rfl
  · by_cases h : x.1 = 0
    · simp [h]
    · simp [h]
      rfl

/-- Both kinds of diagrams are entered at the same points. -/
theorem enters_eq (x : ℕ × ℕ) : QTangle.enters u T.slices x = isEntering u T.slices x := by
  rw [QTangle.enters, isEntering, beq_eq_decide, beq_eq_decide]
  rfl

/-- A list that runs through a partial map to a point without image. -/
theorem map_eq_of_isChain {α : Type*} {f : α → Option α} :
    ∀ {l : List α}, l.IsChain (fun x y => f x = some y) → (∀ x ∈ l.getLast?, f x = none) →
      l ≠ [] → l.map f = l.tail.map some ++ [none]
  | [x], _, h, _ => by simpa using h
  | x :: y :: l, hc, h, _ => by
    rw [List.isChain_cons_cons] at hc
    rw [List.map_cons, hc.1, map_eq_of_isChain hc.2 (by simpa using h) (List.cons_ne_nil _ _)]
    rfl

/-- **A tangle diagram is a q-tangle diagram** with the same levels, words and walks. -/
theorem exists_qTangleDecomposition :
    ∃ E : QTangleDecomposition (Fin a ⊕ Fin c), E.levels = T.slices ∧ E.top = u ∧ E.bottom = v ∧
      E.walk = T.walk ∧ E.closed = Sum.isRight := by
  have hmem : ∀ {k x}, x ∈ T.walk k → x ∈ allPoints u T.slices := fun {k x} hx =>
    T.exhausts.mem_iff.1 (by
      rcases k with i | i
      · exact List.mem_append_left _ (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hx⟩)
      · exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hx⟩))
  have hhead : ∀ i, ∃ y, (T.walk (.inl i)).head? = some y ∧ isEntering u T.slices y = true :=
    fun i => by
      obtain ⟨y, hy, h⟩ := List.mem_map.1
        (T.arc_starts.mem_iff.1 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
      exact ⟨y, h.symm, (List.mem_filter.1 hy).2⟩
  have hlast : ∀ i, ∃ y, (T.walk (.inl i)).getLast? = some y ∧ isLeaving u T.slices y = true :=
    fun i => by
      obtain ⟨y, hy, h⟩ := List.mem_map.1
        (T.arc_stops.mem_iff.1 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
      exact ⟨y, h.symm, (List.mem_filter.1 hy).2⟩
  have hne : ∀ k, T.walk k ≠ [] := by
    rintro (i | i) h
    · obtain ⟨y, hy, -⟩ := hhead i
      simp [h] at hy
    · exact (T.circle_cycle i).1 h
  refine ⟨⟨T.slices, u, v, T.joins, Sum.isRight, T.walk, fun k => ⟨T.nodup_walk k, fun x => hmem⟩,
    fun x hx => ?_, hne, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨k, hk⟩ := T.exists_walk ⟨x, hx⟩
    exact ⟨k, hk, fun k' hk' => (T.componentAt_eq ⟨x, hx⟩ hk').symm.trans (T.componentAt_eq _ hk)⟩
  · rintro (i | i) h
    · obtain ⟨y, hy, hy'⟩ := hhead i
      obtain ⟨z, hz, hz'⟩ := hlast i
      refine ⟨?_, ?_⟩
      · rw [List.headD_eq_head?_getD, hy, T.enters_eq]
        exact hy'
      · rw [List.map_congr_left fun x hx => T.next?_eq (hmem hx)]
        refine map_eq_of_isChain (T.arc_chain i) (fun x hx => ?_) (hne _)
        obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
        rw [nextPoint, if_pos hz']
    · cases h
  · rintro (i | i) h
    · cases h
    · rw [List.map_congr_left fun x hx => T.next?_eq (hmem hx)]
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      rw [List.getElem_map, (T.circle_cycle i).2 _ (List.getElem_mem _),
        List.formPerm_apply_getElem _ (T.nodup_walk _), List.getElem_map, List.getElem_rotate]
  · rintro (i | i) h
    · cases h
    · exact T.circle_start i

end StandardForms.AssociatorIndependence.TangleDiagram
