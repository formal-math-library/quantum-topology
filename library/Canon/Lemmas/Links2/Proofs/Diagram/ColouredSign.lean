import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Links2.Proofs.Diagram.Erasure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Orientation

/-!
# The sign of a crossing between coloured strands

In the proofs about the Kauffman polynomial an orientation is a colouring of the slots, and
`Canon.UnorientedDiagram.crossingSign` reads the sign of a crossing off from the colours of its
first two slots and from a mark that says which strand is the lower one. This is the local writhe
`Diagram.PD.sign` of an oriented diagram, and the sign `BarNatan.OrientedTangleDiagram.sign` of a
crossing of an oriented tangle diagram.

## Main results

* `Published2.Links.Diagram.crossingSign_eq_sign`: for an orientation of all strands of a planar
  code, the signs are the local writhes of the oriented diagram.
* `Published2.Links.Diagram.crossingSign_eq_sign_of_eq`, `crossingSign_eq_tangleSign_of_eq`: the
  sign of one crossing is that of every crossing, of a link or tangle diagram, with the same
  directions and the same upper strand; for instance when other crossings have been smoothed.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)

variable (D : UnorientedDiagram) {col : Fin D.numCrossings × Fin 4 → Bool}
  {o : Fin D.numCrossings → Bool} {c : Fin D.numCrossings}

/-- A crossing of a coloured code has the sign of every crossing of an oriented link diagram whose
strands have the same directions and lie over each other in the same way. -/
theorem crossingSign_eq_sign_of_eq {P : PD} {O : P.Orientation} {x : P.Crossing}
    (h₀ : O.out (x, 0) = col (c, 0)) (h₁ : O.out (x, 1) = col (c, 1))
    (ho : P.oddOver x = !o c) : D.crossingSign col o c = P.sign O x := by
  rw [UnorientedDiagram.crossingSign, PD.sign, h₀, h₁, ho]
  cases col (c, 0) <;> cases col (c, 1) <;> cases o c <;> rfl

/-- A crossing of a coloured code has the sign of every crossing of an oriented tangle diagram whose
strands have the same directions and lie over each other in the same way. -/
theorem crossingSign_eq_tangleSign_of_eq {s : List Bool} {T : BarNatan.OrientedTangleDiagram s}
    {x : Fin T.numCrossings} (h₀ : T.start (Sum.inr ⟨x, 0⟩) = col (c, 0))
    (h₁ : T.start (Sum.inr ⟨x, 1⟩) = col (c, 1)) (ho : T.oddOver x = !o c) :
    D.crossingSign col o c = T.sign x := by
  rw [UnorientedDiagram.crossingSign, BarNatan.OrientedTangleDiagram.sign, h₀, h₁, ho]
  cases col (c, 0) <;> cases col (c, 1) <;> cases o c <;> rfl

variable {D}

/-- The orientation given by a colouring of the slots for which every edge and every strand at a
crossing has one end of each colour. The crossings in `S` may be changed, and the circles without
crossings may have any directions. -/
def orientationOfColouring (h : D.IsPlanar) (hcol : D.IsOrientation (fun _ => 2) col)
    (S : Finset (Fin D.numCrossings)) (dir : Fin D.numFreeCircles → Bool) :
    ((ofUnoriented D h).crossingChanges S).Orientation where
  out := col
  out_edge d := (hcol d).1
  out_opp d := by
    have h1 := (hcol d).2
    rwa [UnorientedDiagram.resolve_const_two] at h1
  loopDir := dir

/-- **Signs of crossings.** Let the slots of a planar code be coloured by an orientation of all its
strands, and let the slots `1` and `3` be the lower ones at the crossings marked by `o`. Then the
sign of a crossing is its local writhe in the oriented diagram in which the marked crossings have
been changed. -/
theorem crossingSign_eq_sign (h : D.IsPlanar) (hcol : D.IsOrientation (fun _ => 2) col)
    (o : Fin D.numCrossings → Bool) (dir : Fin D.numFreeCircles → Bool) (c : Fin D.numCrossings) :
    let S : Finset (Fin D.numCrossings) := Finset.univ.filter fun c => o c = true
    D.crossingSign col o c =
      ((ofUnoriented D h).crossingChanges S).sign (orientationOfColouring h hcol S dir) c := by
  intro S
  refine crossingSign_eq_sign_of_eq D rfl rfl ?_
  have hS : c ∈ S ↔ o c = true := by simp [S]
  show (if c ∈ S then !(ofUnoriented D h).isOver (c, 1) else (ofUnoriented D h).isOver (c, 1)) = _
  rw [isOver_ofUnoriented]
  cases ho : o c <;> simp [hS, ho]

end Published2.Links.Diagram
