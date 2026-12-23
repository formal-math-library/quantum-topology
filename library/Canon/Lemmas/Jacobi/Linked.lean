import Canon.Jacobi.TangleDiagram

/-!
# Connectivity of uni-trivalent graphs

Lemmas on the relation `Jacobi.Diagram.Linked` (same connected component), used to show that the
surgeries on Jacobi diagrams keep a leg in every component.
-/

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- Adjacency of vertices is symmetric. -/
theorem Adj.symm {D : Diagram V L} {a b : V ⊕ L} (h : D.Adj a b) : D.Adj b a := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨D.pair x, rfl, by rw [D.pair_pair]⟩

/-- The two ends of an edge are adjacent vertices. -/
theorem adj_pair (D : Diagram V L) (x : HalfEdge V L) :
    D.Adj (vertexOf x) (vertexOf (D.pair x)) :=
  ⟨x, rfl, rfl⟩

/-- Being in the same component is reflexive. -/
theorem Linked.refl (D : Diagram V L) (a : V ⊕ L) : D.Linked a a :=
  Relation.ReflTransGen.refl

/-- Being in the same component is transitive. -/
theorem Linked.trans {D : Diagram V L} {a b c : V ⊕ L} (h : D.Linked a b) (h' : D.Linked b c) :
    D.Linked a c :=
  Relation.ReflTransGen.trans h h'

/-- Being in the same component is symmetric. -/
theorem Linked.symm {D : Diagram V L} {a b : V ⊕ L} (h : D.Linked a b) : D.Linked b a := by
  induction h with
  | refl => exact Linked.refl D _
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Adjacent vertices are in the same component. -/
theorem Adj.linked {D : Diagram V L} {a b : V ⊕ L} (h : D.Adj a b) : D.Linked a b :=
  Relation.ReflTransGen.single h

/-- The two ends of an edge are in the same component. -/
theorem linked_pair (D : Diagram V L) (x : HalfEdge V L) :
    D.Linked (vertexOf x) (vertexOf (D.pair x)) :=
  (D.adj_pair x).linked

/-- Equal vertices are linked. -/
theorem Linked.of_eq {D : Diagram V L} {a b : V ⊕ L} (h : a = b) : D.Linked a b :=
  h ▸ Linked.refl D a

/-- A map of half-edges that carries edges to edges, and half-edges at one vertex into one
component, carries components into components. -/
theorem Linked.map {D : Diagram V L} {E : Diagram W M} (φ : HalfEdge V L → HalfEdge W M)
    (hpair : ∀ x, E.pair (φ x) = φ (D.pair x))
    (hvert : ∀ x y, vertexOf x = vertexOf y → E.Linked (vertexOf (φ x)) (vertexOf (φ y)))
    {a b : V ⊕ L} (h : D.Linked a b) (x y : HalfEdge V L) (hx : vertexOf x = a)
    (hy : vertexOf y = b) : E.Linked (vertexOf (φ x)) (vertexOf (φ y)) := by
  induction h generalizing y with
  | refl => exact hvert x y (hx.trans hy.symm)
  | tail _ hbc ih =>
    obtain ⟨z, hz, hz'⟩ := hbc
    refine (ih z hz).trans (Linked.trans ?_ (hvert _ _ (hz'.trans hy.symm)))
    rw [← hpair]
    exact E.linked_pair (φ z)

/-- Every vertex carries a half-edge. -/
theorem exists_vertexOf_eq (a : V ⊕ L) : ∃ x : HalfEdge V L, vertexOf x = a := by
  rcases a with v | l
  · exact ⟨Sum.inl (v, 0), rfl⟩
  · exact ⟨Sum.inr l, rfl⟩

section swap

variable [DecidableEq V] [DecidableEq L]

/-- If two half-edges exchange their partners and their vertices stay in one component, then no
component is split. -/
theorem Linked.conj_swap {D : Diagram V L} {a b : HalfEdge V L}
    (hab : (D.conj (Equiv.swap a b)).Linked (vertexOf a) (vertexOf b)) {p q : V ⊕ L}
    (h : D.Linked p q) : (D.conj (Equiv.swap a b)).Linked p q := by
  have key : ∀ x : HalfEdge V L,
      (D.conj (Equiv.swap a b)).Linked (vertexOf x) (vertexOf (Equiv.swap a b x)) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left]; exact hab
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right]; exact hab.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact Linked.refl _ _
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq p
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq q
  refine (key x).trans (Linked.trans ?_ (key y).symm)
  refine Linked.map (Equiv.swap a b) (fun z => ?_) (fun z z' hz => ?_) h x y rfl rfl
  · exact map_pair_apply _ _ _
  · exact (key z).symm.trans ((Linked.of_eq hz).trans (key z'))

/-- Exchanging two half-edges at one vertex splits no component. -/
theorem Linked.conj_swap_slots {D : Diagram V L} (v : V) (i j : Fin 3) {p q : V ⊕ L}
    (h : D.Linked p q) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked p q :=
  Linked.conj_swap (a := Sum.inl (v, i)) (b := Sum.inl (v, j))
    (Linked.refl (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) (Sum.inl v)) h

/-- Exchanging a half-edge of `v` with one of `w` splits no component, when slot `0` of `v` is
joined to slot `0` of `w` and neither of the two half-edges is one of these. -/
theorem Linked.conj_swap_ihx {D : Diagram V L} {v w : V}
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    {p q : V ⊕ L} (h : D.Linked p q) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).Linked p q := by
  refine Linked.conj_swap ?_ h
  have h0 : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0))
      = Sum.inl (w, 0) := by
    have e1 : Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (v, 0))
        = Sum.inl (v, 0) := by
      apply Equiv.swap_apply_of_ne_of_ne
      · simp [Ne.symm hi]
      · simp [Ne.symm hj]
    have e2 : Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (w, 0))
        = Sum.inl (w, 0) := by
      apply Equiv.swap_apply_of_ne_of_ne
      · simp [Ne.symm hi]
      · simp [Ne.symm hj]
    have := map_pair_apply (Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j))) D
      (Sum.inl (v, 0))
    rw [e1, hD, e2] at this
    exact this
  have := (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).linked_pair (Sum.inl (v, 0))
  rw [h0] at this
  exact this

end swap

end Diagram

end Jacobi
