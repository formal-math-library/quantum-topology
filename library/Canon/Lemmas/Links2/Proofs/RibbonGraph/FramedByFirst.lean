import Canon.Bridge.Proofs.Skein.Ribbon.FigureCores
import Canon.Published2.ColouredRibbonGraph.Blackboard

/-!
# The blackboard framing and the first coordinate

The figures of expressions in elementary ribbon graphs are drawn in the cube for a viewer on the
axis of the first coordinate.  That their framing vectors point along the first coordinate says that
they have the blackboard framing for this viewer.
-/

universe v u

namespace Published2.Links.RibbonGraph

open CategoryTheory

/-- A figure of space is framed by the first coordinate exactly when it has the **blackboard
framing** for the viewer in the direction `(1, 0, 0)`. -/
theorem isFramedByFirst_iff_isBlackboardFramed {C : Type u} [Category.{v} C]
    {T : RibbonGraphB.Figure C} :
    RibbonSkein.OtherBridge.IsFramedByFirst T ↔
      ColouredRibbonGraph.IsBlackboardFramed (1, 0, 0) T :=
  Iff.rfl

end Published2.Links.RibbonGraph
