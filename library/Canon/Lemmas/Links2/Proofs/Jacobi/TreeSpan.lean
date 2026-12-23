/-
The span of the trees with a given number of legs and the spaces of coloured trees.
-/
import Canon.Jacobi.TreeSpace
import Canon.Lemmas.Jacobi.TreeBracketEquiv

/-!
# Trees counted by legs and by trivalent vertices

`Jacobi.treeSpan k m n` is spanned by the trees with `n + 1` legs of `m` colours, and
`Jacobi.treeSpace k m j` by those with `j` trivalent vertices.  A tree with `j` trivalent vertices
has `j + 2` legs, so the two agree for `n = j + 1`, and the first is zero for `n = 0`.

## Main statements

* `Published2.Links.Jacobi.treeSpan_succ`: the two submodules agree for `n = j + 1`.
* `Published2.Links.Jacobi.treeSpan_zero`: no tree has a single leg.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi

variable (k : Type*) [Field k] (m : ℕ)

/-- The submodule spanned by the trees with `j + 2` legs is the space of the trees with `j`
trivalent vertices, for every field, every number of colours and every `j`. -/
theorem treeSpan_succ (j : ℕ) : treeSpan k m (j + 1) = treeSpace k m j :=
  treeSpan_succ_eq_span_card_vertices j

/-- The submodule spanned by the trees with one leg, the only one of its family that is not a space
of trees with a given number of trivalent vertices, is zero: there are no such trees. -/
theorem treeSpan_zero : treeSpan k m 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨D, hD, hc, -⟩
  have := hD.card_add_two_eq_card
  omega

end Published2.Links.Jacobi

end
