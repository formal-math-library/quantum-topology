import Canon.Lemmas.RibbonGraph.FullTwistTube
import Canon.RibbonDiagram.Figure

/-!
# The ribbon with one full twist

The proofs use the vertical ribbon `RibbonGraphB.Diagram.fullTwist` over the centre of the square,
whose framing makes one full turn. It is the official drawing of the full twist of one strand.

## Main results

* `Published2.Links.RibbonGraph.figure_fullTwist`: the figures agree, for every colour and both
  directions of the ribbon.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ribbon with one full twist is the drawing of the full twist of one strand**, for every
colour `X` of the strand and both directions `ε`. -/
theorem figure_fullTwist (X : C) (ε : Bool) :
    (Diagram.fullTwist X ε).figure =
      (RibbonDiagramB.twist (FreeMonoidalCategory.of (X, ε))).figure :=
  Diagram.fullTwist_figure X ε

end Published2.Links.RibbonGraph
