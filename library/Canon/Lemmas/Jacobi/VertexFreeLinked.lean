import Canon.Jacobi.TangleDiagram
import Canon.Lemmas.Jacobi.Linked

/-!
# Components of a graph without trivalent vertices

In a uni-trivalent graph without trivalent vertices every connected component is one edge: a
leg is joined by chains of edges only to itself and to the other end of its edge.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- In a graph without trivalent vertices, a vertex joined to a leg by a chain of edges is the
leg itself or the other end of its edge. -/
theorem Linked.eq_or_eq_of_isEmpty [IsEmpty V] {D : Diagram V L} {l : L} {b : V ⊕ L}
    (h : D.Linked (Sum.inr l) b) : b = Sum.inr l ∨ b = vertexOf (D.pair (Sum.inr l)) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨x, hx, hx'⟩ := hbc
    rcases x with ⟨v, _⟩ | m
    · exact isEmptyElim v
    · rcases ih with ih | ih
      · have hm : m = l := Sum.inr_injective (hx.trans ih)
        rw [hm] at hx'
        exact Or.inr hx'.symm
      · have hy : ∀ y : HalfEdge V L, D.pair (Sum.inr l) = y → Sum.inr m = vertexOf y →
            vertexOf (D.pair (Sum.inr m)) = Sum.inr l := by
          rintro (⟨v, _⟩ | m') hy hm
          · exact isEmptyElim v
          · have hm' : m = m' := Sum.inr_injective hm
            rw [hm', ← hy, D.pair_pair]
            rfl
        exact Or.inl (hx'.symm.trans (hy _ rfl (hx.trans ih)))

end Diagram

end Jacobi
