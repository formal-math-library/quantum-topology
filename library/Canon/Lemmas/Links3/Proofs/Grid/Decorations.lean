/-
States, rectangles, choices of markings and one-step moves in two treatments of grid diagrams.
-/
import Canon.Grid.State
import Canon.Lemmas.Links3.Proofs.Grid.Commutation
import Canon.Lemmas.Links3.Proofs.Grid.Rectangle
import Canon.Published3.Grid.ElementaryMoves
import Canon.Published3.Grid.MarkingChoice
import Canon.Published3.Grid.Multiplicity
import Canon.Published3.Grid.Symmetry

/-!
# Grid diagrams and their markings, twice

The grid diagrams `Canon.GridDiagram n` are the official ones
(`Published3.Links.gridDiagramEquiv`).  Here their states, the ends of their rectangles, the
multiplicities of the markings, the choices of a marking on each component, the one-step moves and
the transpose are compared with the official notions.

## Main results

* `Published3.Links.GridDecorations.connects_iff`: the state at which a rectangle ends.
* `Published3.Links.GridDecorations.markingChoiceEquiv`: the choices of markings.
* `Published3.Links.GridDecorations.isCyclicShift_iff`,
  `Published3.Links.GridDecorations.isColumnCommutation_iff`: the moves.
-/

namespace Published3.Links.GridDecorations

open Equiv

variable {n : ℕ}

/-- **Grid states.**  The grid states are the official ones: a state is the permutation taking a
vertical circle to the horizontal circle that it meets in a point of the state. -/
theorem gridState_eq (n : ℕ) : Canon.GridState n = Grid.State n := rfl

/-- **The end of a rectangle.**  The rectangle with the sides of `r` connects the state from which
`r` starts to exactly one state, the one at which `r` ends. -/
theorem connects_iff (r : Canon.GridRectangle n) (y : Grid.State n) :
    (gridRectangle r).Connects r.src y ↔ y = r.tgt :=
  ⟨fun h => (rectangleFrom_tgt h).symm, fun h => h ▸ gridRectangle_connects r⟩

/-- **Choices of markings.**  The choices of an `O` on each component of the link of a grid diagram
are the official ones, with the same columns. -/
def markingChoiceEquiv (G : Canon.GridDiagram n) :
    G.MarkingChoice ≃ Published3.Grid.MarkingChoice (gridDiagram G) where
  toFun u := ⟨u.1, u.2⟩
  invFun u := ⟨u.column, u.comp_column⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The multiplicity of an `O`.**  The multiplicity of the `O` of a column in a rectangle is its
official multiplicity in the chain of the cells of the rectangle. -/
theorem oMultiplicity_eq (r : Canon.GridRectangle n) (G : Canon.GridDiagram n) (i : Fin n) :
    (r.oMultiplicity G i : ℤ) = Published3.Grid.oMultiplicity (gridDiagram G)
      (fun c => if c ∈ (gridRectangle r).squares then 1 else 0) i := by
  rw [Canon.GridRectangle.oMultiplicity, gridRectangle_domain, Nat.cast_ite]
  rfl

/-- **The multiplicity of an `X`.**  The multiplicity of the `X` of a column in a rectangle is its
official multiplicity in the chain of the cells of the rectangle. -/
theorem xMultiplicity_eq (r : Canon.GridRectangle n) (G : Canon.GridDiagram n) (i : Fin n) :
    (r.xMultiplicity G i : ℤ) = Published3.Grid.xMultiplicity (gridDiagram G)
      (fun c => if c ∈ (gridRectangle r).squares then 1 else 0) i := by
  rw [Canon.GridRectangle.xMultiplicity, gridRectangle_domain, Nat.cast_ite]
  rfl

/-- **Elementary cyclic shifts.**  One outer row or column is moved to the opposite side in the one
sense exactly when it is in the other. -/
theorem isCyclicShift_iff (G G' : Canon.GridDiagram n) :
    G.IsCyclicShift G' ↔ Published3.Grid.IsElementaryShift (gridDiagram G) (gridDiagram G') := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr rfl, Or.inr h⟩
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inr rfl, Or.inl h⟩
  · rintro ⟨_, rfl | rfl, h | h⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)

/-- **Commutations of columns.**  Two columns are exchanged by a commutation in the one sense
exactly when they are in the other. -/
theorem isColumnCommutation_iff (G G' : Canon.GridDiagram n) :
    G.IsColumnCommutation G' ↔
      Published3.Grid.IsColumnCommutation (gridDiagram G) (gridDiagram G') := by
  have h : ∀ i j : Fin n, (j - i).val = 1 ↔ finRotate n i = j := fun i j => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      have hi := G.O_ne_X i
      exact ⟨n - 2, by by_contra; exact hi (Fin.ext (by omega))⟩
    rw [finRotate_apply, eq_comm (b := j), ← sub_eq_iff_eq_add', Fin.ext_iff]
    rfl
  simp only [Canon.GridDiagram.IsColumnCommutation, Published3.Grid.IsColumnCommutation, h,
    nonInterleaved_iff]
  rfl

/-- **The transpose.**  The transpose of a grid diagram is the official one. -/
theorem transpose_eq (G : Canon.GridDiagram n) :
    gridDiagram G.transpose = Published3.Grid.transpose (gridDiagram G) := rfl

end Published3.Links.GridDecorations
