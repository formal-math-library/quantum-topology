/-
Bijections between the sets of components of two grid diagrams.
-/
import Canon.Lemmas.Grid.GridSymmetry
import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Lemmas.Grid.Transpose

/-!
# Bijections of the components of grid diagrams

A map of the columns of a grid diagram onto the columns of another one that carries components
to components induces a bijection of the components
(`Grid.Diagram.exists_equiv_component_of_comp_iff`).  This is applied to the transpose of a
diagram (`Grid.Diagram.exists_equiv_component_transpose`) and to a diagram in which a row is
split and a new column is inserted (`Grid.Diagram.IsSplitAt.exists_equiv_component`); there the
new column lies on the component of the column of the `X` of the split row
(`Grid.Diagram.IsSplitAt.comp_new`).
-/

namespace Grid

namespace Diagram

open Equiv

variable {n n' : ℕ}

/-- A map `σ` of the columns of a diagram `G` onto the columns of a diagram `G'` under which two
columns lie on the same component exactly when their images do induces a bijection of the
components, the component of the column `i` going to the component of the column `σ i`. -/
theorem exists_equiv_component_of_comp_iff {G : Diagram n} {G' : Diagram n'} {σ : Fin n → Fin n'}
    (hσ : Function.Surjective σ)
    (h : ∀ i j, G'.comp (σ i) = G'.comp (σ j) ↔ G.comp i = G.comp j) :
    ∃ ε : G.Component ≃ G'.Component, ∀ i, ε (G.comp i) = G'.comp (σ i) := by
  have hmap : ∀ a b, (Perm.SameCycle.setoid G.next).r a b →
      (Perm.SameCycle.setoid G'.next).r (σ a) (σ b) :=
    fun a b hab => Quotient.exact ((h a b).2 (Quotient.sound hab))
  have hinj : Function.Injective (Quotient.map σ hmap) := by
    intro x y
    induction x using Quotient.inductionOn with | _ a => ?_
    induction y using Quotient.inductionOn with | _ b => ?_
    intro hxy
    rw [Quotient.map_mk, Quotient.map_mk] at hxy
    exact (h a b).1 hxy
  have hsurj : Function.Surjective (Quotient.map σ hmap) := by
    intro y
    induction y using Quotient.inductionOn with | _ b => ?_
    obtain ⟨a, rfl⟩ := hσ b
    exact ⟨G.comp a, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i => rfl⟩

/-- The components of a grid diagram correspond to those of its transpose, the component of the
column `i` going to the component of the column of the transpose through the `O` of the column
`i`. -/
theorem exists_equiv_component_transpose (G : Diagram n) :
    ∃ ε : G.Component ≃ G.transpose.Component, ∀ i, ε (G.comp i) = G.transpose.comp (G.O i) :=
  exists_equiv_component_of_comp_iff G.O.surjective
    (comp_eq_comp_iff_of_inv (G := G) (G' := G.transpose) rfl rfl)

variable {G : Diagram n} {j : Fin n} {rO rX : Fin n.succ}

/-- In a diagram with a split row, the link passes from the new column to the column of the `X`
of the split row. -/
theorem IsSplitAt.next_new {q : Fin n.succ} {D : Diagram n.succ} (hD : G.IsSplitAt j rO rX q D) :
    D.next q = q.succAbove (G.X.symm j) := by
  rw [next_apply, Equiv.symm_apply_eq, hD.2.2.1, hD.2.1, Equiv.apply_symm_apply, splitRow,
    if_pos rfl]

/-- In a diagram with a split row, the new column lies on the component of the column of the `X`
of the split row. -/
theorem IsSplitAt.comp_new {q : Fin n.succ} {D : Diagram n.succ} (hD : G.IsSplitAt j rO rX q D) :
    D.comp q = D.comp (q.succAbove (G.X.symm j)) := by
  rw [← hD.next_new, comp_next]

/-- The components of a diagram correspond to those of the diagram with a split row, the
component of a column going to the component of the same column of the new diagram. -/
theorem IsSplitAt.exists_equiv_component {q : Fin n.succ} {D : Diagram n.succ}
    (hD : G.IsSplitAt j rO rX q D) :
    ∃ ε : G.Component ≃ D.Component, ∀ i, ε (G.comp i) = D.comp (q.succAbove i) :=
  exists_equiv_component_of_splitRow q j rO rX (fun r => if r < j then r.castSucc else r.succ)
    hD.1 hD.2.1 hD.2.2.1 hD.2.2.2

end Diagram

end Grid
