/-
The numbers of vertices and edges of a trivalent graph of a given loop degree.
-/
import Canon.Jacobi.LoopPart

/-!
# The Euler characteristic of a loop graph

A marked open diagram without circles glues the three half-edges of each vertex to the ends of
its edges one to one.  So a connected trivalent graph with `n` loops has `2 n - 2` vertices and
`3 n - 3` edges, and `edges - vertices + 1 = n` is its first Betti number.

## Main results

* `Jacobi.MarkedOpenDiagram.three_mul_card_vertices`: three times the vertices is twice the edges.
* `Jacobi.MarkedOpenDiagram.IsLoopGraph.card_edges`: a graph with `n` loops has `3 n - 3` edges.
* `Jacobi.MarkedOpenDiagram.IsLoopGraph.betti`: `vertices + n = edges + 1`.
* `Jacobi.MarkedOpenDiagram.isLoopGraph_iff_betti`: the graphs with `n` loops are the connected ones
  of first Betti number `n`.
-/

namespace Jacobi.MarkedOpenDiagram

variable {k : Type*} [CommRing k] {M : MarkedOpenDiagram k}

/-- Without circles every end of an edge is at a vertex. -/
theorem exists_glue_end_eq_slot (h : ∀ e, M.glue (Sum.inr (e, 0)) ≠ Sum.inr (e, 1))
    (x : M.E × Fin 2) : ∃ y, M.glue (Sum.inr x) = Sum.inl y := by
  obtain ⟨e, i⟩ := x
  cases hg : M.glue (Sum.inr (e, i)) with
  | inl y => exact ⟨y, rfl⟩
  | inr y =>
    obtain ⟨h₁, h₂⟩ := glue_end_eq hg
    fin_cases i
    · exact absurd h₁ (h e)
    · exact absurd h₂ (h e)

/-- In a diagram without circles three times the number of vertices is twice the number of
edges. -/
theorem three_mul_card_vertices (h : ∀ e, M.glue (Sum.inr (e, 0)) ≠ Sum.inr (e, 1)) :
    3 * Fintype.card M.V = 2 * Fintype.card M.E := by
  choose f hf using exists_glue_end_eq_slot h
  have hslot : ∀ y, ∃ x, M.glue (Sum.inl y) = Sum.inr x := fun y => by
    cases hg : M.glue (Sum.inl y) with
    | inl z => exact absurd hg (M.glue_slot _ _)
    | inr x => exact ⟨x, rfl⟩
  choose g hg using hslot
  let e : M.V × Fin 3 ≃ M.E × Fin 2 :=
    { toFun := g
      invFun := f
      left_inv := fun y => Sum.inl_injective (by rw [← hf, ← hg, M.glue_glue])
      right_inv := fun x => Sum.inr_injective (by rw [← hg, ← hf, M.glue_glue]) }
  have := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- The pairing of a graph with legs attached is `attachFun`. -/
theorem attachGraph_pair (n : M.E → ℕ) (x) : (M.attachGraph n).pair x = attachFun M.glue n x :=
  rfl

/-- In a connected diagram with a vertex no edge is a circle. -/
theorem glue_ne_of_connected [Nonempty M.V] (h : (M.attachGraph fun _ => 1).Connected) (e : M.E) :
    M.glue (Sum.inr (e, 0)) ≠ Sum.inr (e, 1) := by
  intro hg
  obtain ⟨v⟩ := ‹Nonempty M.V›
  have hg' : M.glue (Sum.inr (e, 1)) = Sum.inr (e, 0) := by rw [← hg, M.glue_glue]
  -- the new vertex on the circle and its leg make up a component
  let P : (M.V ⊕ Σ _e : M.E, Fin 1) ⊕ (Σ _e : M.E, Fin 1) → Prop := fun a =>
    a = Sum.inl (Sum.inr ⟨e, 0⟩) ∨ a = Sum.inr ⟨e, 0⟩
  have hP : ∀ a b, (M.attachGraph fun _ => 1).Linked a b → P a → P b := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hadj ih =>
      intro ha
      obtain ⟨x, hx, rfl⟩ := hadj
      rcases ih ha with hb | hb <;> rw [hb] at hx <;>
        rcases x with ⟨w | ⟨f, i⟩, j⟩ | ⟨f, i⟩ <;>
        simp only [Diagram.vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hx
      · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hx
        obtain rfl : i = 0 := eq_of_heq hi
        rw [attachGraph_pair]
        fin_cases j <;>
          simp [attachFun, across, hg, hg', P, Diagram.vertexOf]
      · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hx
        obtain rfl : i = 0 := eq_of_heq hi
        exact Or.inl rfl
  rcases hP _ _ (h.2 (Sum.inl (Sum.inr ⟨e, 0⟩)) (Sum.inl (Sum.inl v))) (Or.inl rfl) with h | h <;>
    simp at h

/-- A connected trivalent graph with `n ≥ 2` loops has `3 n - 3` edges. -/
theorem IsLoopGraph.card_edges {n : ℕ} (h : M.IsLoopGraph n) (hn : 2 ≤ n) :
    Fintype.card M.E + 3 = 3 * n := by
  have h2 := h.2
  have : Nonempty M.V := Fintype.card_pos_iff.1 (by omega)
  have := three_mul_card_vertices (glue_ne_of_connected h.1)
  omega

/-- The first Betti number `edges - vertices + 1` of a graph with `n ≥ 2` loops is `n`. -/
theorem IsLoopGraph.betti {n : ℕ} (h : M.IsLoopGraph n) (hn : 2 ≤ n) :
    Fintype.card M.V + n = Fintype.card M.E + 1 := by
  have := h.card_edges hn
  have := h.2
  omega

/-- A trivalent graph with a vertex is a graph with `n` loops if and only if it is connected and its
first Betti number `edges - vertices + 1` is `n`. -/
theorem isLoopGraph_iff_betti [Nonempty M.V] {n : ℕ} :
    M.IsLoopGraph n ↔ (M.attachGraph fun _ => 1).Connected ∧
      Fintype.card M.V + n = Fintype.card M.E + 1 := by
  refine and_congr_right fun h => ?_
  have := three_mul_card_vertices (glue_ne_of_connected h)
  omega

end Jacobi.MarkedOpenDiagram
