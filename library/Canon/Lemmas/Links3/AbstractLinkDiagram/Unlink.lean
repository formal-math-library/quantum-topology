import Canon.Published2.StandardDiagram
import Canon.Published3.Diagram.AbstractLinkDiagram

/-!
# The diagram of disjoint circles

The abstract link diagram of disjoint circles is the code of the standard diagram of the unlink in
the plane.
-/

namespace Published3.AbstractLinkDiagram

open Published2.StandardDiagram

/-- The abstract link diagram of `n` circles is given by the code of the standard diagram of the
unlink with `n` components. -/
theorem circles_eq_unlink (n : ℕ) :
    (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram =
      ⟨(unlink n).numCrossings, (unlink n).edge, (unlink n).edge_edge, (unlink n).edge_ne,
        (unlink n).isOver, (unlink n).isOver_rot, (unlink n).loops⟩ := by
  have h : (fun _ : Fin 0 × ZMod 4 => true) = fun _ => false := funext fun d => d.1.elim0
  simp only [OrientedAbstractLinkDiagram.circles, unlink, h]
  rfl

end Published3.AbstractLinkDiagram
