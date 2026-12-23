import Canon.Published2.GraphMap.EdgePath

/-!
# Concatenation and inversion of edge paths

Edge paths of a graph can be concatenated, cut at any place and run backwards.
-/

namespace Published2.Graph

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The reverse of an oriented edge starts where the edge ends. -/
theorem source_reverse (e : L) : Γ.source (Γ.reverse e) = Γ.target e := by
  rw [LinkGraph.source, Γ.reverse_reverse]

/-- The reverse of an oriented edge ends where the edge starts. -/
theorem target_reverse (e : L) : Γ.target (Γ.reverse e) = Γ.source e := rfl

/-- A list is an edge path if and only if it is one edge path followed by another, wherever it is
cut in two. -/
theorem isEdgePath_append {x z : V} {p q : List L} :
    IsEdgePath Γ x (p ++ q) z ↔ ∃ y, IsEdgePath Γ x p y ∧ IsEdgePath Γ y q z := by
  induction p generalizing x with
  | nil => simp [IsEdgePath]
  | cons e p ih => simp [IsEdgePath, ih, and_assoc]

/-- An oriented edge is an edge path of length one between its ends. -/
theorem isEdgePath_singleton {x y : V} {e : L} :
    IsEdgePath Γ x [e] y ↔ Γ.source e = x ∧ Γ.target e = y := Iff.rfl

/-- The inverse of a concatenation is the concatenation of the inverses in the opposite order. -/
theorem inverse_append (p q : List L) : inverse Γ (p ++ q) = inverse Γ q ++ inverse Γ p := by
  simp [inverse]

/-- The inverse of the inverse is the path itself. -/
theorem inverse_inverse (p : List L) : inverse Γ (inverse Γ p) = p := by
  simp [inverse, Function.comp_def, Γ.reverse_reverse]

/-- The inverse of a path with a first edge. -/
theorem inverse_cons (e : L) (p : List L) : inverse Γ (e :: p) = inverse Γ p ++ [Γ.reverse e] := by
  simp [inverse]

/-- The inverse of an edge path leads from its end to its start. -/
theorem IsEdgePath.inverse {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    IsEdgePath Γ y (inverse Γ p) x := by
  induction p generalizing x with
  | nil => exact Eq.symm h
  | cons e p ih =>
    rw [inverse_cons, isEdgePath_append]
    exact ⟨_, ih h.2, source_reverse Γ e, h.1⟩

/-- The start and the end of an edge path that is not empty are determined by it. -/
theorem IsEdgePath.eq_of_ne_nil {x y x' y' : V} {p : List L} (hp : p ≠ [])
    (h : IsEdgePath Γ x p y) (h' : IsEdgePath Γ x' p y') : x = x' ∧ y = y' := by
  induction p generalizing x x' with
  | nil => exact absurd rfl hp
  | cons e p ih =>
    refine ⟨h.1.symm.trans h'.1, ?_⟩
    rcases eq_or_ne p [] with rfl | hp'
    · exact Eq.trans (Eq.symm h.2) h'.2
    · exact (ih hp' h.2 h'.2).2

/-- An edge path and its start determine its end. -/
theorem IsEdgePath.right_unique {x y y' : V} {p : List L} (h : IsEdgePath Γ x p y)
    (h' : IsEdgePath Γ x p y') : y = y' := by
  induction p generalizing x with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons e p ih => exact ih h.2 h'.2

end Published2.Graph
