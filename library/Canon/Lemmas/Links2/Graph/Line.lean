import Canon.Published2.Graph.Tree

/-!
# The line

The infinite graph with the integers as vertices is a tree.

## Main definitions

* `Published2.Graph.line`: the line.
-/

namespace Published2.Graph

/-- The line: an edge `inl n` runs from each vertex `n` to the vertex `n + 1`, and `inr n` is its
reverse. -/
def line : LinkGraph ℤ (ℤ ⊕ ℤ) where
  reverse := Sum.swap
  reverse_reverse := Sum.swap_swap
  reverse_ne e := by cases e <;> simp
  target := Sum.elim (· + 1) id

/-- A reduced edge path of the line runs in one direction. -/
theorem line_eq {x y : ℤ} {e : ℤ ⊕ ℤ} {p : List (ℤ ⊕ ℤ)} (h : IsEdgePath line x (e :: p) y)
    (hr : IsReduced line (e :: p)) : y = x + (if e.isLeft then 1 else -1) * (p.length + 1) := by
  induction p generalizing x e with
  | nil =>
    obtain ⟨h1, h2⟩ := h
    obtain n | n := e <;> simp [line, LinkGraph.source, IsEdgePath] at h1 h2 ⊢ <;> omega
  | cons f p ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, hr⟩ := List.isChain_cons_cons.1 hr
    have h4 := ih h2 hr
    have h5 := h2.1
    obtain n | n := e <;> obtain m | m := f <;>
      simp [line, LinkGraph.source] at h1 h3 h4 h5 ⊢ <;> omega

/-- The line is a tree. -/
theorem isTree_line : IsTree line := by
  have h (x : ℤ) (n : ℕ) : ∃ p, IsEdgePath line x p (x + n) := by
    induction n generalizing x with
    | zero => exact ⟨[], by simp [IsEdgePath]⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih (x + 1)
      exact ⟨.inl x :: p, rfl, by
        rw [Nat.cast_succ, add_comm (n : ℤ), ← add_assoc]
        exact hp⟩
  have h' (x : ℤ) (n : ℕ) : ∃ p, IsEdgePath line x p (x - n) := by
    induction n generalizing x with
    | zero => exact ⟨[], by simp [IsEdgePath]⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih (x - 1)
      exact ⟨.inr (x - 1) :: p, by simp [line, LinkGraph.source], by
        rw [Nat.cast_succ, add_comm (n : ℤ), ← sub_sub]
        exact hp⟩
  refine ⟨inferInstance, fun x y => ?_, fun {x p} hp hr => ?_⟩
  · rcases le_total x y with hxy | hxy
    · simpa [Int.toNat_sub_of_le hxy] using h x (y - x).toNat
    · simpa [Int.toNat_sub_of_le hxy] using h' x (x - y).toNat
  · cases p with
    | nil => rfl
    | cons e p =>
      have := line_eq hp hr
      split_ifs at this <;> omega

end Published2.Graph
