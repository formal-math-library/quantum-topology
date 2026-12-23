import Canon.Published2.GraphMap.Subdivision

/-!
# The strands of a map of graphs

The strands that start at one vertex of the subdivision, and the map of the subdivided graph that
takes each strand to the edge over which it lies.
-/

namespace Published2

/-- Consecutive edges of an edge path meet. -/
theorem Graph.IsEdgePath.target_getElem {V L : Type*} {Γ : LinkGraph V L} {x y : V} {p : List L}
    (h : Graph.IsEdgePath Γ x p y) {i : ℕ} (hi : i + 1 < p.length) :
    Γ.target p[i] = Γ.source p[i + 1] := by
  induction p generalizing x i with
  | nil => simp at hi
  | cons e p ih =>
    cases i with
    | zero =>
      cases p with
      | nil => simp at hi
      | cons e' p => exact h.2.1.symm
    | succ i => exact ih h.2 (by simpa using hi)

/-- The first edge of an edge path starts where the path does. -/
theorem Graph.IsEdgePath.source_getElem_zero {V L : Type*} {Γ : LinkGraph V L} {x y : V}
    {p : List L} (h : Graph.IsEdgePath Γ x p y) (hp : 0 < p.length) : Γ.source p[0] = x := by
  cases p with
  | nil => simp at hp
  | cons e p => exact h.1

/-- A list of oriented edges that is not empty is an edge path if its first edge starts at `x`,
consecutive edges meet and its last edge ends at `y`. -/
theorem Graph.isEdgePath_of_getElem {V L : Type*} {Γ : LinkGraph V L} {x y : V} {p : List L}
    (hp : 0 < p.length) (h0 : Γ.source p[0] = x)
    (h : ∀ i (hi : i + 1 < p.length), Γ.target p[i] = Γ.source p[i + 1])
    (hy : Γ.target p[p.length - 1] = y) : Graph.IsEdgePath Γ x p y := by
  induction p generalizing x with
  | nil => simp at hp
  | cons e p ih =>
    refine ⟨h0, ?_⟩
    cases p with
    | nil => exact hy
    | cons e' p =>
      refine ih (by simp) (h 0 (by simp)).symm (fun i hi => h (i + 1) (by simpa using hi)) ?_
      simpa using hy

namespace GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- The edges of the path of a reversed edge. -/
theorem getElem_onEdge_reverse (e : L) {i : ℕ} (hi : i < (f.onEdge (Γ.reverse e)).length) :
    (f.onEdge (Γ.reverse e))[i] = Δ.reverse ((f.onEdge e)[(f.onEdge e).length - 1 - i]'(by
      rw [f.length_onEdge_reverse] at hi; omega)) := by
  have h := f.onEdge_reverse e
  rw [Graph.inverse] at h
  simp only [h, List.getElem_reverse, List.getElem_map, List.length_map]

/-- The reverse of a strand lies over the reverse of the edge over which the strand lies. -/
theorem over_reverse (s : f.Strand) : f.over (f.subdivision.reverse s) = Δ.reverse (f.over s) := by
  obtain ⟨e, i, hi⟩ := s
  refine (f.getElem_onEdge_reverse e _).trans (congrArg Δ.reverse ?_)
  have h : (f.onEdge e).length - 1 - ((f.onEdge e).length - 1 - i) = i := by omega
  simp only [subdivision, over, h]

/-- Two strands that are not the first ones of their edges start at one point of the subdivided
graph exactly if they are equal or point in opposite directions from one cut of an edge. -/
theorem mk_eq_mk_iff {s t : {s : f.Strand // 0 < s.index}} :
    (Sum.inr (Quot.mk _ s) : f.SubdivisionVertex) = .inr (Quot.mk _ t) ↔ t = s ∨
      t.1.edge = Γ.reverse s.1.edge ∧ t.1.index = (f.onEdge s.1.edge).length - s.1.index := by
  refine ⟨fun h => ?_, ?_⟩
  · have h := Sum.inr_injective h
    let P : (Quot fun s t : {s : f.Strand // 0 < s.index} =>
        t.1.edge = Γ.reverse s.1.edge ∧ t.1.index = (f.onEdge s.1.edge).length - s.1.index) →
        Prop :=
      Quot.lift (fun a => t = a ∨ t.1.edge = Γ.reverse a.1.edge ∧
        t.1.index = (f.onEdge a.1.edge).length - a.1.index) fun a b hab => by
          have ha := a.1.index_lt
          have ha' := a.2
          rw [hab.1, hab.2, Γ.reverse_reverse, f.length_onEdge_reverse, or_comm,
            show (f.onEdge a.1.edge).length - ((f.onEdge a.1.edge).length - a.1.index) =
              a.1.index by omega, Subtype.ext_iff, Subtype.ext_iff, Strand.ext_iff, Strand.ext_iff,
            hab.1, hab.2]
    have hP : P (Quot.mk _ t) := .inl rfl
    rwa [← h] at hP
  · rintro (h | h)
    · rw [h]
    · exact congrArg Sum.inr (Quot.sound h)

/-- The start of a strand that is not the first one of its edge. -/
theorem source_subdivision_of_pos (s : f.Strand) (h : 0 < s.index) :
    f.subdivision.source s = .inr (Quot.mk _ ⟨s, h⟩) := by
  have hs := s.index_lt
  have hl := f.length_onEdge_reverse s.edge
  have h' : (f.onEdge s.edge).length - 1 - s.index + 1 < (f.onEdge (Γ.reverse s.edge)).length := by
    omega
  refine (dif_pos h').trans ((f.mk_eq_mk_iff).2 (.inr ⟨(Γ.reverse_reverse _).symm, ?_⟩))
  dsimp only [subdivision]
  omega

/-- The start of the first strand of an edge. -/
theorem source_subdivision_of_eq_zero (s : f.Strand) (h : s.index = 0) :
    f.subdivision.source s = .inl (Γ.source s.edge) := by
  have hs := s.index_lt
  have hl := f.length_onEdge_reverse s.edge
  have h' : ¬ (f.onEdge s.edge).length - 1 - s.index + 1 <
      (f.onEdge (Γ.reverse s.edge)).length := by
    omega
  exact dif_neg h'

/-- Two strands start at one vertex of the subdivided graph exactly if they are the first strands
of edges with the same start, or start at the same cutting point of one edge. -/
theorem source_subdivision_eq_iff (s t : f.Strand) :
    f.subdivision.source s = f.subdivision.source t ↔
      s.index = 0 ∧ t.index = 0 ∧ Γ.source s.edge = Γ.source t.edge ∨
      0 < s.index ∧ (t = s ∨
        t.edge = Γ.reverse s.edge ∧ t.index = (f.onEdge s.edge).length - s.index) := by
  have hs := s.index_lt
  rcases Nat.eq_zero_or_pos s.index with h | h <;> rcases Nat.eq_zero_or_pos t.index with h' | h'
  · rw [source_subdivision_of_eq_zero f s h, source_subdivision_of_eq_zero f t h']
    simp only [h, h', true_and, lt_irrefl, false_and, or_false]
    exact ⟨fun h => Sum.inl_injective h, fun h => congrArg _ h⟩
  · rw [source_subdivision_of_eq_zero f s h, source_subdivision_of_pos f t h']
    simp only [h, h'.ne', false_and, and_false, lt_irrefl, or_false, iff_false]
    exact fun h => Sum.inl_ne_inr h
  · rw [source_subdivision_of_pos f s h, source_subdivision_of_eq_zero f t h']
    refine iff_of_false (fun h => Sum.inr_ne_inl h) ?_
    rintro (⟨h0, -⟩ | ⟨-, rfl | ⟨-, ht⟩⟩) <;> omega
  · rw [source_subdivision_of_pos f s h, source_subdivision_of_pos f t h', mk_eq_mk_iff,
      Subtype.ext_iff]
    simp only [h, h.ne', true_and, false_and, false_or]

/-- The image in `Δ` of a vertex of the subdivided graph. -/
def strandMapVertex : f.SubdivisionVertex → W :=
  Sum.elim f.onVertex <| Quot.lift (fun s => Δ.source (f.over s.1)) fun s t hst => by
    obtain ⟨⟨e, i, hi⟩, hi'⟩ := s
    obtain ⟨⟨e', i', ht⟩, ht'⟩ := t
    obtain ⟨rfl, rfl⟩ := hst
    dsimp only at hi' ⊢
    have h1 : (f.onEdge e).length - 1 - ((f.onEdge e).length - i) = i - 1 := by omega
    simp only [over, f.getElem_onEdge_reverse, h1, Graph.source_reverse]
    have h2 := (f.isEdgePath_onEdge e).target_getElem (i := i - 1) (by omega)
    simp only [show i - 1 + 1 = i by omega] at h2
    exact h2.symm

/-- The start of a strand is taken to the start of the edge over which the strand lies. -/
theorem strandMapVertex_source (s : f.Strand) :
    f.strandMapVertex (f.subdivision.source s) = Δ.source (f.over s) := by
  rcases Nat.eq_zero_or_pos s.index with h | h
  · rw [source_subdivision_of_eq_zero f s h]
    have := (f.isEdgePath_onEdge s.edge).source_getElem_zero (h ▸ s.index_lt)
    simp only [strandMapVertex, Sum.elim_inl, over, h, this]
  · rw [source_subdivision_of_pos f s h]
    rfl

/-- The map of the subdivided graph that takes each strand to the edge over which it lies. -/
def strandMap : GraphMap f.subdivision Δ where
  onVertex := f.strandMapVertex
  onEdge s := [f.over s]
  isEdgePath_onEdge s := by
    refine ⟨(f.strandMapVertex_source s).symm, ?_⟩
    have h := f.strandMapVertex_source (f.subdivision.reverse s)
    rw [over_reverse, Graph.source_reverse, Graph.source_reverse] at h
    exact h.symm
  onEdge_reverse s := by rw [over_reverse]; rfl

/-- The strands of an oriented edge, in order. -/
def strands (e : L) : List f.Strand :=
  List.ofFn fun i : Fin (f.onEdge e).length => ⟨e, i, i.2⟩

/-- The map of graphs that takes each edge to the path of its strands, if `f` takes no edge to a
vertex. -/
def cutMap (hf : ∀ e, f.onEdge e ≠ []) : GraphMap Γ f.subdivision where
  onVertex := Sum.inl
  onEdge := f.strands
  isEdgePath_onEdge e := by
    have h0 : 0 < (f.onEdge e).length := List.length_pos_iff.2 (hf e)
    refine Graph.isEdgePath_of_getElem (by simpa [strands] using h0) ?_ (fun i hi => ?_) ?_
    · simp only [strands, List.getElem_ofFn]
      exact source_subdivision_of_eq_zero f _ rfl
    · simp only [strands, List.length_ofFn] at hi
      simp only [strands, List.getElem_ofFn]
      rw [source_subdivision_of_pos f _ (Nat.succ_pos i)]
      exact dif_pos hi
    · simp only [strands, List.getElem_ofFn, List.length_ofFn]
      refine dif_neg ?_
      dsimp only
      omega
  onEdge_reverse e := by
    have hl := f.length_onEdge_reverse e
    refine List.ext_getElem (by simp [strands, Graph.inverse, hl]) fun i hi hi' => ?_
    simp only [strands, List.length_ofFn] at hi
    simp only [strands, Graph.inverse, List.getElem_map, List.getElem_ofFn,
      List.getElem_reverse, List.length_map, List.length_ofFn, subdivision]
    refine Strand.ext rfl ?_
    dsimp only
    omega

/-- If `f` takes no edge to a vertex, then it is the map that cuts the edges into their strands,
followed by the map that takes each strand to the edge over which it lies. -/
theorem strandMap_comp_cutMap (hf : ∀ e, f.onEdge e ≠ []) : f.strandMap.comp (f.cutMap hf) = f := by
  refine GraphMap.ext rfl (funext fun e => ?_)
  change (f.strands e).flatMap (fun s => [f.over s]) = f.onEdge e
  rw [← List.map_eq_flatMap]
  exact List.ext_getElem (by simp [strands]) fun i hi hi' => by simp [strands, over]

end GraphMap

end Published2
