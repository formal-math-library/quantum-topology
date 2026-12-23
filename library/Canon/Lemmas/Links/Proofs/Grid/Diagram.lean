import Canon.Other.Proofs.Floer.Grid.Basic
import Canon.Topology.Knot.Grid.Diagram

/-!
# Grid diagrams and the components of their links

A grid diagram records, for every column of an `n × n` grid, the row of its `O` and the row of its
`X`.  The type `Canon.GridDiagram n` asks in addition that `n` be positive, while `GridDiagram 0`
has one member, the empty diagram.  For positive `n` the two types are the same, and so are the
components of the link of a diagram, which are recorded by the columns that they pass through.

## Main results

* `Published.Links.GridDiagram.equiv`: for positive `n` the two types of diagrams are in bijection.
* `Published.Links.GridDiagram.isEmpty_zero`, `Published.Links.GridDiagram.existsUnique_zero`: for
  `n = 0` they have no member and one member.
* `Published.Links.GridDiagram.existsUnique_component`: the components correspond, in exactly one
  way that keeps the columns.
-/

namespace Published.Links.GridDiagram

variable {n : ℕ}

/-- For positive `n` the grid diagrams `Canon.GridDiagram n` are the grid diagrams `GridDiagram n`,
with the same markings. -/
@[simps]
def equiv [NeZero n] : Canon.GridDiagram n ≃ GridDiagram n where
  toFun G := ⟨G.O, G.X, G.O_ne_X⟩
  invFun G := ⟨G.O, G.X, G.ne, NeZero.pos n⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- No grid diagram `Canon.GridDiagram` has grid number zero. -/
theorem isEmpty_zero : IsEmpty (Canon.GridDiagram 0) :=
  ⟨fun G => G.pos.false⟩

/-- There is one grid diagram `GridDiagram` of grid number zero. -/
theorem existsUnique_zero : ∃! _G : GridDiagram 0, True := by
  refine ⟨⟨1, 1, isEmptyElim⟩, trivial, fun ⟨O, X, _⟩ _ => ?_⟩
  obtain rfl : O = 1 := Subsingleton.elim _ _
  obtain rfl : X = 1 := Subsingleton.elim _ _
  rfl

variable [NeZero n] (G : Canon.GridDiagram n)

/-- The components `Canon.GridDiagram.Component` of the link of a grid diagram are the components
`GridDiagram.Component`: both are classes of columns under following the link from one column to
the next. -/
def componentEquiv : G.Component ≃ (equiv G).Component :=
  Equiv.refl _

/-- The correspondence of components takes the component through a column to the component through
that column. -/
theorem componentEquiv_component (i : Fin n) :
    componentEquiv G (G.component i) = (equiv G).componentOf i :=
  rfl

/-- `Canon.GridDiagram.Component` agrees with `GridDiagram.Component`: exactly one bijection of the
two sets of components takes the component through each column to the component through it. -/
theorem existsUnique_component :
    ∃! e : G.Component ≃ (equiv G).Component,
      ∀ i : Fin n, e (G.component i) = (equiv G).componentOf i :=
  ⟨componentEquiv G, componentEquiv_component G, fun e he => Equiv.ext fun c => by
    obtain ⟨i, rfl⟩ := G.component_surjective c
    exact he i⟩

end Published.Links.GridDiagram
