import Canon.Lemmas.Links3.Proofs.Diagram.AbstractDiagrams
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic
import Canon.Published3.Diagram.ReflectedDiagram

/-!
# Reflected diagrams

The proof that cables of a diagram with reflected crossings are reflected cables uses
`Canon.UnorientedDiagram.reflect`, which exchanges the slots `1` and `3` at every crossing of a code
of an unoriented diagram. On the abstract link diagram of the code this is the official reflection
`Published3.AbstractLinkDiagram.reflect`.
-/

namespace Published3.Links

/-- **Reflected diagrams.** The code with the slots `1` and `3` exchanged is the code of the
reflected diagram. -/
theorem reflect_agreement (D : Canon.UnorientedDiagram) :
    AbstractDiagram.ofCode D.reflect = (AbstractDiagram.ofCode D).reflect := by
  have hneg : ∀ i : Fin 4, Equiv.swap (1 : Fin 4) 3 i = -i := by decide
  have hmap : ∀ y : Fin D.numCrossings × Fin 4,
      (Prod.map id (Equiv.swap 1 3) y : Fin D.numCrossings × Fin 4) = (y.1, -y.2) :=
    fun y => Prod.ext rfl (hneg y.2)
  have he : (AbstractDiagram.ofCode D.reflect).edge = (AbstractDiagram.ofCode D).reflect.edge :=
    funext fun x => (hmap _).trans
      (congrArg (fun y => ((D.edge y).1, -(D.edge y).2)) (hmap x))
  have ho : (AbstractDiagram.ofCode D.reflect).isOver =
      (AbstractDiagram.ofCode D).reflect.isOver := by
    have key : ∀ i : ZMod 4, decide (i = 1 ∨ i = 3) = decide (-i = 1 ∨ -i = 3) := by decide
    exact funext fun x => key x.2
  exact congr(AbstractLinkDiagram.mk _ $he _ _ $ho _ _)

end Published3.Links
