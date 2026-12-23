/-
Renamed legs and the shape of a diagram.
-/
import Canon.Lemmas.Jacobi.Strands.Symmetry.Rename

/-!
# Renamed legs

Renaming the legs keeps the absence of small loops and the connectedness of a diagram, and can be
undone.
-/

open Function

noncomputable section

namespace Jacobi.Strands

theorem isLoopFree_relabelLegs {t s : ℕ} {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    (π : Equiv.Perm (Fin s)) : (D.relabelLegs π).IsLoopFree := by
  intro h'
  obtain ⟨h, rfl⟩ := (Diagram.legEquiv (Fin t) π).surjective h'
  have key : ∀ x : HalfEdge (Fin t) (Fin s), Diagram.vertexOf (Diagram.legEquiv (Fin t) π x) =
      Sum.map id π (Diagram.vertexOf x) := by rintro (⟨a, i⟩ | l) <;> rfl
  rw [pair_relabelLegs, key, key]
  exact (Sum.map_injective.2 ⟨injective_id, π.injective⟩).ne (hD h)

theorem linked_relabelLegs {t s : ℕ} {D : Diagram (Fin t) (Fin s)} (π : Equiv.Perm (Fin s))
    {a b : Fin t ⊕ Fin s} (h : D.Linked a b) :
    (D.relabelLegs π).Linked (Sum.map id π a) (Sum.map id π b) := by
  have key : ∀ x : HalfEdge (Fin t) (Fin s), Diagram.vertexOf (Diagram.legEquiv (Fin t) π x) =
      Sum.map id π (Diagram.vertexOf x) := by rintro (⟨a, i⟩ | l) <;> rfl
  obtain ⟨x, rfl⟩ := Diagram.exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := Diagram.exists_vertexOf_eq b
  rw [← key, ← key]
  exact h.map (Diagram.legEquiv (Fin t) π) (pair_relabelLegs D π)
    (fun x y hxy => Diagram.Linked.of_eq (by rw [key, key, hxy])) x y rfl rfl

theorem connected_relabelLegs {t s : ℕ} {D : Diagram (Fin t) (Fin (s + 1))}
    (hD : ∀ w, D.Linked w (Sum.inr 0)) (π : Equiv.Perm (Fin (s + 1))) (w : Fin t ⊕ Fin (s + 1)) :
    (D.relabelLegs π).Linked w (Sum.inr 0) := by
  obtain ⟨w, rfl⟩ := (Equiv.sumCongr (Equiv.refl (Fin t)) π).surjective w
  have h := linked_relabelLegs π ((hD w).trans (hD (Sum.inr (π.symm 0))).symm)
  simpa using h

end Jacobi.Strands

end
