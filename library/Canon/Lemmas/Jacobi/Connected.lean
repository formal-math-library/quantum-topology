import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Linked

/-!
# Connected diagrams: stability under the moves of the relations

Renaming the vertices, renaming the legs, exchanging two half-edges at a vertex, and the two
exchanges of the IHX relation neither split nor merge components, so each of them takes connected
diagrams to connected diagrams, and back.
-/

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- A transport along a bijection of half-edges that comes from bijections of the vertices and
of the legs takes linked vertices to linked vertices. -/
theorem Linked.map_equiv {D : Diagram V L} (f : V ≃ W) (e : L ≃ M) {a b : V ⊕ L}
    (h : D.Linked a b) :
    (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e)).Linked
      (Sum.map f e a) (Sum.map f e b) := by
  have key : ∀ x : HalfEdge V L,
      vertexOf (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e x) =
        Sum.map f e (vertexOf x) := by
    intro x; rcases x with ⟨v, i⟩ | l <;> rfl
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  rw [← key, ← key]
  refine Linked.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e)
    (fun z => map_pair_apply _ _ _) (fun z z' hz => ?_) h x y rfl rfl
  rw [key, key, hz]
  exact Linked.refl _ _

/-- A transport along bijections of the vertices and of the legs of a connected diagram is
connected. -/
theorem Connected.map_equiv {D : Diagram V L} (h : D.Connected) (f : V ≃ W) (e : L ≃ M) :
    (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e)).Connected := by
  refine ⟨h.1.map (Sum.map f e), fun a b => ?_⟩
  have ha : a = Sum.map f e (Sum.map f.symm e.symm a) := by rcases a with v | l <;> simp
  have hb : b = Sum.map f e (Sum.map f.symm e.symm b) := by rcases b with v | l <;> simp
  rw [ha, hb]
  exact (h.2 _ _).map_equiv f e

/-- A connected diagram has a half-edge. -/
theorem Connected.nonempty_halfEdge {D : Diagram V L} (h : D.Connected) :
    Nonempty (HalfEdge V L) :=
  h.1.map fun a => a.elim (fun v => Sum.inl (v, 0)) Sum.inr

/-- Renaming the vertices of a connected diagram gives a connected diagram. -/
theorem Connected.relabel {D : Diagram V L} (h : D.Connected) (f : V ≃ W) :
    (D.relabel f).Connected :=
  h.map_equiv f (Equiv.refl L)

/-- Renaming the vertices does not change whether a diagram is connected. -/
theorem connected_relabel_iff {D : Diagram V L} (f : V ≃ W) :
    (D.relabel f).Connected ↔ D.Connected := by
  refine ⟨fun h => ?_, fun h => h.relabel f⟩
  have h' := h.relabel f.symm
  rwa [relabel_relabel, Equiv.self_trans_symm, relabel_refl] at h'

/-- Renaming the legs of a connected diagram gives a connected diagram. -/
theorem Connected.relabelLegs {D : Diagram V L} (h : D.Connected) (e : L ≃ M) :
    (D.relabelLegs e).Connected :=
  h.map_equiv (Equiv.refl V) e

section swap

variable [DecidableEq V] [DecidableEq L]

/-- Exchanging the partners of two half-edges twice gives the diagram back. -/
theorem conj_swap_conj_swap (D : Diagram V L) (a b : HalfEdge V L) :
    (D.conj (Equiv.swap a b)).conj (Equiv.swap a b) = D := by
  rw [← conj_mul, Equiv.swap_mul_self, conj_one]

/-- Exchanging two half-edges at one vertex of a connected diagram gives a connected diagram. -/
theorem Connected.conj_swap_slots {D : Diagram V L} (h : D.Connected) (v : V) (i j : Fin 3) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Connected :=
  ⟨h.1, fun a b => (h.2 a b).conj_swap_slots v i j⟩

/-- Exchanging two half-edges at one vertex does not change whether a diagram is connected. -/
theorem connected_conj_swap_slots_iff {D : Diagram V L} (v : V) (i j : Fin 3) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Connected ↔ D.Connected := by
  refine ⟨fun h => ?_, fun h => h.conj_swap_slots v i j⟩
  have h' := h.conj_swap_slots v i j
  rwa [conj_swap_conj_swap] at h'

/-- An exchange of a half-edge of `v` with one of `w`, neither in slot `0`, keeps the edge that
joins the slots `0` of `v` and `w`. -/
theorem conj_swap_pair_zero {D : Diagram V L} {v w : V}
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0)) =
      Sum.inl (w, 0) := by
  have e1 : Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (v, 0))
      = Sum.inl (v, 0) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hi]) (by simp [Ne.symm hj])
  have e2 : Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (w, 0))
      = Sum.inl (w, 0) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hi]) (by simp [Ne.symm hj])
  rw [map_pair, Equiv.symm_swap, e1, hD, e2]

/-- The exchanges of the IHX relation take connected diagrams to connected diagrams. -/
theorem Connected.conj_swap_ihx {D : Diagram V L} (h : D.Connected) {v w : V}
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).Connected :=
  ⟨h.1, fun a b => (h.2 a b).conj_swap_ihx hD hi hj⟩

/-- The exchanges of the IHX relation do not change whether a diagram is connected. -/
theorem connected_conj_swap_ihx_iff {D : Diagram V L} {v w : V}
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).Connected ↔ D.Connected := by
  refine ⟨fun h => ?_, fun h => h.conj_swap_ihx hD hi hj⟩
  have h' := h.conj_swap_ihx (conj_swap_pair_zero hD hi hj) hi hj
  rwa [conj_swap_conj_swap] at h'

end swap

end Diagram

end Jacobi
