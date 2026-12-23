import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.Efficient
import Canon.Published2.GraphMap.Turn

/-!
# Turns and maps of graphs

The turns that the image of an edge path takes are those of the images of its edges and the images
of its own turns.  So a map of a graph to itself is efficient exactly if no edge runs over an
illegal turn.
-/

namespace Published2

variable {V L W K U J : Type*}

namespace Graph

variable (Γ : LinkGraph V L)

/-- The path of length zero takes no turn. -/
theorem turns_nil : turns Γ [] = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨q, _, _, _, h, _⟩ => by simp at h

/-- A path of length one takes no turn. -/
theorem turns_singleton (e : L) : turns Γ [e] = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨q, a, b, r, h, _⟩ => by
    have := congrArg List.length h
    simp at this
    omega

/-- The turns of a path with two first edges. -/
theorem turns_cons_cons (a b : L) (p : List L) :
    turns Γ (a :: b :: p) = insert s(Γ.reverse a, b) (turns Γ (b :: p)) := by
  ext t
  constructor
  · rintro ⟨_ | ⟨c, q⟩, a', b', r, h, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ p = r := by simpa using h
      exact .inl rfl
    · rw [List.cons_append] at h
      exact .inr ⟨q, a', b', r, (List.cons.inj h).2, rfl⟩
  · rintro (rfl | ⟨q, a', b', r, h, rfl⟩)
    · exact ⟨[], a, b, p, rfl, rfl⟩
    · exact ⟨a :: q, a', b', r, by rw [h]; rfl, rfl⟩

/-- The turns of a concatenation are those of its two parts and the turn between them. -/
theorem turns_append {p q : List L} (hp : p ≠ []) (hq : q ≠ []) :
    turns Γ (p ++ q) =
      insert s(Γ.reverse (p.getLast hp), q.head hq) (turns Γ p ∪ turns Γ q) := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hq
  induction p with
  | nil => exact absurd rfl hp
  | cons a p ih =>
    rcases p with _ | ⟨a', p⟩
    · simp [turns_cons_cons, turns_singleton]
    · have := ih (List.cons_ne_nil _ _)
      rw [List.cons_append] at this
      rw [List.cons_append, List.cons_append, turns_cons_cons, this, turns_cons_cons,
        Set.insert_comm, Set.insert_union]
      rfl

/-- An edge path takes only turns, pairs of directions at one vertex. -/
theorem isTurn_of_mem_turns {x y : V} {p : List L} (hp : IsEdgePath Γ x p y) {t : Sym2 L}
    (ht : t ∈ turns Γ p) : IsTurn Γ t := by
  obtain ⟨q, a, b, r, rfl, rfl⟩ := ht
  obtain ⟨z, -, -, hb, -⟩ := (isEdgePath_append Γ).1 hp
  have h : Γ.source (Γ.reverse a) = Γ.source b := (source_reverse Γ a).trans hb.symm
  intro e he e' he'
  rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases Sym2.mem_iff.1 he' with rfl | rfl <;>
    simp [h]

/-- An edge path is reduced exactly if it takes no degenerate turn. -/
theorem isReduced_iff_turns (p : List L) : IsReduced Γ p ↔ ∀ t ∈ turns Γ p, ¬ t.IsDiag := by
  rw [IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · rintro h t ⟨q, a, b, r, hp, rfl⟩ hd
    exact h hp (Sym2.mk_isDiag_iff.1 hd).symm
  · intro h a b q r hp hb
    exact h _ ⟨q, a, b, r, hp, rfl⟩ (Sym2.mk_isDiag_iff.2 hb.symm)

end Graph

namespace GraphMap

variable {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

/-- The derivative of the reverse of an edge is the reverse of the last edge of its path. -/
theorem derivative_reverse (f : GraphMap Γ Δ) (hf : ∀ e, f.onEdge e ≠ []) (e : L) :
    f.derivative hf (Γ.reverse e) = Δ.reverse ((f.onEdge e).getLast (hf e)) := by
  simp only [derivative, f.onEdge_reverse, Graph.inverse, List.head_reverse, List.getLast_map]

/-- The turns of the image of an edge path. -/
theorem turns_mapPath (f : GraphMap Γ Δ) (hf : ∀ e, f.onEdge e ≠ []) (p : List L) :
    Graph.turns Δ (f.mapPath p) =
      (⋃ e ∈ p, Graph.turns Δ (f.onEdge e)) ∪ Sym2.map (f.derivative hf) '' Graph.turns Γ p := by
  induction p with
  | nil => simp [mapPath_nil, Graph.turns_nil]
  | cons a p ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [mapPath_singleton, Graph.turns_singleton]
    · have hb : f.mapPath (b :: p) ≠ [] := by simp [mapPath_cons, hf]
      have hh : (f.mapPath (b :: p)).head hb = f.derivative hf b := by
        simp only [mapPath_cons, derivative]
        exact List.head_append_of_ne_nil (hf b)
      rw [mapPath_cons, Graph.turns_append Δ (hf a) hb, ih, hh, Graph.turns_cons_cons,
        Set.image_insert_eq, Sym2.map_mk, derivative_reverse]
      ext t
      simp only [List.mem_cons, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (h | h | ⟨e, he, h⟩ | h)
        · exact .inr (.inl h)
        · exact .inl ⟨a, .inl rfl, h⟩
        · exact .inl ⟨e, .inr he, h⟩
        · exact .inr (.inr h)
      · rintro (⟨e, rfl | he, h⟩ | h | h)
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨e, he, h⟩))
        · exact .inl h
        · exact .inr (.inr (.inr h))

/-- The image of an edge under a power of a map is an edge path. -/
theorem exists_isEdgePath_iterate (f : GraphMap Γ Γ) (n : ℕ) (e : L) :
    ∃ x y, Graph.IsEdgePath Γ x (f.mapPath^[n] [e]) y := by
  induction n with
  | zero => exact ⟨_, _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨x, y, h⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨_, _, f.isEdgePath_mapPath h⟩

/-- The image of a turn of a path under a power of a map is a turn of the image of the path. -/
theorem map_iterate_mem_turns (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) (n : ℕ) {p : List L}
    {t : Sym2 L} (ht : t ∈ Graph.turns Γ p) :
    t.map (f.derivative hf)^[n] ∈ Graph.turns Γ (f.mapPath^[n] p) := by
  induction n generalizing p t with
  | zero => simpa using ht
  | succ n ih =>
    rw [Function.iterate_succ (f.derivative hf), ← Sym2.map_map, Function.iterate_succ_apply]
    exact ih (by rw [turns_mapPath f hf]; exact .inr ⟨t, ht, rfl⟩)

/-- A map is efficient exactly if the images of the edges under its powers take no degenerate
turn. -/
theorem isEfficient_iff_takenTurns (f : GraphMap Γ Γ) :
    f.IsEfficient ↔ ∀ t ∈ f.takenTurns, ¬ t.IsDiag := by
  simp only [IsEfficient, Graph.isReduced_iff_turns]
  exact ⟨fun h t ⟨n, e, ht⟩ => h n e t ht, fun h n e t ht => h t ⟨n, e, ht⟩⟩

/-- A map that takes no edge to a vertex is efficient exactly if the path over which it runs along
an edge takes no illegal turn. -/
theorem isEfficient_iff_isIllegal (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) :
    f.IsEfficient ↔ ∀ e, ∀ t ∈ Graph.turns Γ (f.onEdge e), ¬ f.IsIllegal hf t := by
  constructor
  · rintro h e t ht ⟨-, n, hn⟩
    refine (f.isEfficient_iff_takenTurns.1 h) _ ⟨n + 1, e, ?_⟩ hn
    rw [Function.iterate_succ_apply, mapPath_singleton]
    exact f.map_iterate_mem_turns hf n ht
  · intro h
    have key : ∀ n e, ∀ t ∈ Graph.turns Γ (f.mapPath^[n] [e]), ¬ f.IsIllegal hf t := by
      intro n e
      induction n with
      | zero => simp [Graph.turns_singleton]
      | succ n ih =>
        intro t ht
        rw [Function.iterate_succ_apply', turns_mapPath f hf] at ht
        rcases ht with ht | ⟨t, ht, rfl⟩
        · obtain ⟨e', -, ht⟩ := Set.mem_iUnion₂.1 ht
          exact h e' t ht
        · rintro ⟨-, k, hk⟩
          obtain ⟨x, y, hp⟩ := f.exists_isEdgePath_iterate n e
          refine ih t ht ⟨Graph.isTurn_of_mem_turns Γ hp ht, k + 1, ?_⟩
          rwa [Function.iterate_succ (f.derivative hf), ← Sym2.map_map]
    refine f.isEfficient_iff_takenTurns.2 fun t ⟨n, e, ht⟩ hd => key n e t ht ⟨?_, 0, by simpa⟩
    obtain ⟨x, y, hp⟩ := f.exists_isEdgePath_iterate n e
    exact Graph.isTurn_of_mem_turns Γ hp ht

/-- The turns that the images of edges under powers of a map take are the images of the turns over
which it runs along single edges. -/
theorem mem_takenTurns_iff (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) (t : Sym2 L) :
    t ∈ f.takenTurns ↔
      ∃ n e, ∃ t' ∈ Graph.turns Γ (f.onEdge e), t = t'.map (f.derivative hf)^[n] := by
  constructor
  · rintro ⟨n, e, ht⟩
    induction n generalizing t with
    | zero => simp [Graph.turns_singleton] at ht
    | succ n ih =>
      rw [Function.iterate_succ_apply', turns_mapPath f hf] at ht
      rcases ht with ht | ⟨t, ht, rfl⟩
      · obtain ⟨e', -, ht⟩ := Set.mem_iUnion₂.1 ht
        exact ⟨0, e', t, ht, by simp⟩
      · obtain ⟨k, e', t', ht', rfl⟩ := ih t ht
        refine ⟨k + 1, e', t', ht', ?_⟩
        rw [Function.iterate_succ', ← Sym2.map_map]
  · rintro ⟨n, e, t', ht', rfl⟩
    refine ⟨n + 1, e, ?_⟩
    rw [Function.iterate_succ_apply, mapPath_singleton]
    exact f.map_iterate_mem_turns hf n ht'

/-- The chain rule: the derivative of a composite is the composite of the derivatives. -/
theorem derivative_comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) (hg : ∀ e, g.onEdge e ≠ [])
    (hf : ∀ e, f.onEdge e ≠ []) (h : ∀ e, (g.comp f).onEdge e ≠ []) (e : L) :
    (g.comp f).derivative h e = g.derivative hg (f.derivative hf e) := by
  obtain ⟨k, p, hp⟩ := List.exists_cons_of_ne_nil (hf e)
  simp only [derivative, comp, hp, mapPath_cons, List.head_cons]
  exact List.head_append_of_ne_nil (hg k)

end GraphMap

end Published2
