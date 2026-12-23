import Canon.Jacobi.Primitive
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The state sum of the Alexander–Conway weight system on closed diagrams

A closed diagram with a state, a sign at every trivalent vertex, is a ribbon graph: the Wilson
loop is one fat vertex, and at a trivalent vertex the three half-edges follow each other in the
order of the vertex if the sign is `true` and in the opposite order if it is `false`. The state
sum counts, with the product of the signs, the states whose ribbon graph has one boundary circle.
On a chord diagram there is one state, and the boundary circles are the circles that are left
when all the chords are smoothed; this is the value of the symbol of the Conway polynomial.

## Main definitions

* `Jacobi.TangleDiagram.ribbonRot`, `Jacobi.TangleDiagram.ribbonFace`: the rotation of the
  half-edges in a state and the boundary walk of the ribbon graph.
* `Jacobi.TangleDiagram.stateSign`, `Jacobi.TangleDiagram.conwayState`: the sign of a state and
  the state sum.
* `Jacobi.smoothingPerm`: the boundary walk of a chord diagram, on the places of a Gauss word.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- The rotation of the half-edges of a closed diagram in the state `s`: at a trivalent vertex
`v` slot `i` goes to slot `i + 1` if `s v` is true and to slot `i - 1` otherwise; a leg goes to
the leg before it on the Wilson loop, the first one to the last. -/
def ribbonRot (D : TangleDiagram Unit) (s : D.V → Bool) : Equiv.Perm (HalfEdge D.V D.L) :=
  Equiv.sumCongr
    (Equiv.prodShear (Equiv.refl D.V) fun v => if s v then finRotate 3 else (finRotate 3).symm)
    ((D.legs ()).formPerm)⁻¹

/-- The boundary walk of the ribbon graph of a closed diagram in the state `s`: from a half-edge
go to the other half of its edge and then to the next half-edge in the rotation. -/
def ribbonFace (D : TangleDiagram Unit) (s : D.V → Bool) : Equiv.Perm (HalfEdge D.V D.L) :=
  D.ribbonRot s * D.graph.pair

/-- The sign of a state: the product of `1` for `true` and `-1` for `false`. -/
def stateSign (D : TangleDiagram Unit) (s : D.V → Bool) : ℤ :=
  ∏ v, if s v then 1 else -1

/-- The state sum of the Alexander–Conway weight system: the sum of the signs of the states in
which the boundary walk runs through all half-edges in one cycle. -/
def conwayState (D : TangleDiagram Unit) : ℤ :=
  ∑ s : D.V → Bool, if ∀ x y, (D.ribbonFace s).SameCycle x y then D.stateSign s else 0

/-- The state sum of a closed diagram without trivalent vertices and without legs is `1`. -/
theorem conwayState_eq_one_of_card_eq_zero (D : TangleDiagram Unit)
    (h : Fintype.card D.V + Fintype.card D.L = 0) : D.conwayState = 1 := by
  have hV : IsEmpty D.V := Fintype.card_eq_zero_iff.mp (by omega)
  have hL : IsEmpty D.L := Fintype.card_eq_zero_iff.mp (by omega)
  have hH : IsEmpty (HalfEdge D.V D.L) := ⟨fun x => x.elim (fun y => hV.false y.1) hL.false⟩
  have hs : ∀ s : D.V → Bool, ∀ x y, (D.ribbonFace s).SameCycle x y := fun s x => hH.elim x
  simp only [conwayState, hs, stateSign]
  simp

end TangleDiagram

/-- Smoothing all the chords of a Gauss word: from a place go to the other place with the same
letter and then to the place before it, cyclically. -/
def smoothingPerm (w : List ℕ) (h : ∀ a ∈ w, w.count a = 2) : Equiv.Perm (Fin w.length) :=
  ((List.finRange w.length).formPerm)⁻¹ * (chordPartner_involutive h).toPerm

end Jacobi
