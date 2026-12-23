import Canon.Lemmas.Homfly.Examples
import Canon.Published.KnotDiagram.FigureEight

/-!
# The diagram of the figure-eight knot

The standard diagram of the figure-eight knot is `LinkPoly.HomflyExample.figureEight` among the
examples for the HOMFLY-PT polynomial, and `Published.KnotDiagram.figureEight` by its planar diagram
notation. They are the same code.

## Main result

* `Published.Links.FigureEight.figureEight_eq`
-/

open Diagram

namespace Published.Links.FigureEight

/-- **The diagrams `LinkPoly.HomflyExample.figureEight` and `Published.KnotDiagram.figureEight` of
the figure-eight knot are equal**: they have the same numbers of crossings and of loops, the same
arcs and the same overcrossings. -/
theorem figureEight_eq :
    LinkPoly.HomflyExample.figureEight = Published.KnotDiagram.figureEight := by
  have h : ∀ d, @Eq (Fin 4 × ZMod 4) (LinkPoly.HomflyExample.figureEight.edge d)
      (Published.KnotDiagram.figureEight.edge d) := fun (d : Fin 4 × ZMod 4) => by
    obtain ⟨c, i⟩ := d
    fin_cases c <;> fin_cases i <;> rfl
  have h' : ∀ d, LinkPoly.HomflyExample.figureEight.isOver d =
      Published.KnotDiagram.figureEight.isOver d := fun (d : Fin 4 × ZMod 4) => by
    obtain ⟨c, i⟩ := d
    fin_cases c <;> fin_cases i <;> rfl
  unfold LinkPoly.HomflyExample.figureEight Published.KnotDiagram.figureEight at h h' ⊢
  simp only [PD.mk.injEq, heq_eq_eq, true_and, and_true]
  exact ⟨funext h, funext h'⟩

end Published.Links.FigureEight
