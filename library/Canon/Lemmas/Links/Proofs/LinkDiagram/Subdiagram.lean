/-
The plane diagram of a sublink.
-/
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Published.LinkDiagram.Subdiagram

/-!
# The plane diagram of a sublink

The diagram of some of the components of a plane diagram of a link is
`Diagram.PlaneDiagram.subdiagram`, and `Published.LinkDiagram.subdiagram`.

## Main results

* `subdiagram`: the two diagrams are equal.
-/

namespace Published.Links.Subdiagram

/-- **Diagrams of sublinks.** The diagrams `Diagram.PlaneDiagram.subdiagram` and
`Published.LinkDiagram.subdiagram` of some of the components of a plane diagram are equal: they have
the same branches and the same overcrossings. -/
theorem subdiagram {m n : ℕ} (D : Diagram.PlaneDiagram n) (f : Fin m ↪ Fin n) :
    D.subdiagram f = LinkDiagram.subdiagram D f :=
  rfl

end Published.Links.Subdiagram
