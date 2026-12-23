import Canon.Jacobi.Diagram

/-!
# The half-edges of a family of uni-trivalent graphs

## Main definitions

* `Published2.UniTrivalent.halfEdgeEquiv`: the half-edges of all the graphs of a family are those of
  a graph on all their vertices and legs.
-/

namespace Published2.UniTrivalent

open Jacobi

/-- The half-edges of all the graphs of a family are those of a graph on all their vertices and
legs. -/
def halfEdgeEquiv {ι : Type*} (V L : ι → Type*) :
    (Σ i, HalfEdge (V i) (L i)) ≃ HalfEdge (Σ i, V i) (Σ i, L i) where
  toFun x := x.2.map (fun v => (⟨x.1, v.1⟩, v.2)) fun l => ⟨x.1, l⟩
  invFun := Sum.elim (fun v => ⟨v.1.1, .inl (v.1.2, v.2)⟩) fun l => ⟨l.1, .inr l.2⟩
  left_inv x := by rcases x with ⟨i, ⟨v, k⟩ | l⟩ <;> rfl
  right_inv x := by rcases x with ⟨⟨i, v⟩, k⟩ | ⟨i, l⟩ <;> rfl

end Published2.UniTrivalent
