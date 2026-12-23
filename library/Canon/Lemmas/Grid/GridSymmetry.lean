/-
The reflection of a grid diagram in the diagonal and the components of its link.
-/
import Canon.Lemmas.Grid.Diagram
import Mathlib.Tactic.Group

/-!
# Reflection in the diagonal and the components of the link

The reflection of the torus in the diagonal exchanges the rows and the columns of a grid diagram
`G`: the diagram with the decorations `G.O⁻¹` and `G.X⁻¹`.  The `O` of the column `i` of `G`
becomes the `O` of the column `G.O i`, and the reflection keeps the components of the link
(`Grid.Diagram.comp_eq_comp_iff_of_inv`).
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- After the reflection of a diagram in the diagonal, the columns of the new diagram that were
the rows of the `O`s of two columns carry the same component exactly when the two columns
do. -/
theorem comp_eq_comp_iff_of_inv {G G' : Diagram n} (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (i j : Fin n) : G'.comp (G.O i) = G'.comp (G.O j) ↔ G.comp i = G.comp j := by
  have h : G'.next = G.O * G.next⁻¹ * G.O⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_conj,
    Equiv.Perm.sameCycle_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Diagram

end Grid
