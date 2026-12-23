import Canon.Lemmas.Grid.StabilizationMaslov

/-!
# The Maslov count of a placement of decorations

`Grid.maslovSum f x` counts, with signs, the pairs of points of a placement `x` of one point on
every vertical circle and of a placement `f` of one decoration in every column. When `x` and `f` are
permutations, `x` is a grid state and `f` is the placement of the decorations `O` of a grid diagram
(as soon as the grid number is not `1`), and the count is the official Maslov function minus one.

## Main results

* `Published3.Links.MaslovCount.maslovSum_O_eq_maslov_sub_one`
* `Published3.Links.MaslovCount.exists_diagram_maslovSum_eq`
-/

namespace Published3.Links.MaslovCount

open Equiv Grid

variable {n : ℕ}

/-- On the placement of the decorations `O` of a grid diagram and on a grid state, the count is the
Maslov function minus one. -/
theorem maslovSum_O_eq_maslov_sub_one (G : Diagram n) (x : Perm (Fin n)) :
    maslovSum G.O x = G.maslov x - 1 :=
  eq_sub_of_add_eq (G.maslov_eq_maslovSum x).symm

/-- If the grid number is not `1`, every permutation places the decorations `O` of some grid
diagram. -/
theorem exists_diagram_O_eq (hn : n ≠ 1) (σ : Perm (Fin n)) : ∃ G : Diagram n, G.O = σ := by
  obtain _ | _ | n := n
  · exact ⟨⟨σ, σ, fun i => i.elim0⟩, rfl⟩
  · exact absurd rfl hn
  · exact ⟨⟨σ, (finRotate _).trans σ, fun i h => by
      have h' : i = finRotate (n + 2) i := σ.injective h
      rw [finRotate_apply] at h'
      simp at h'⟩, rfl⟩

/-- If the grid number is not `1`, the count of any two permutations is the Maslov function, minus
one, of a grid state of a grid diagram: the first permutation places the decorations `O`, and the
second is the state. -/
theorem exists_diagram_maslovSum_eq (hn : n ≠ 1) (σ x : Perm (Fin n)) :
    ∃ G : Diagram n, G.O = σ ∧ maslovSum σ x = G.maslov x - 1 := by
  obtain ⟨G, rfl⟩ := exists_diagram_O_eq hn σ
  exact ⟨G, rfl, maslovSum_O_eq_maslov_sub_one G x⟩

end Published3.Links.MaslovCount
