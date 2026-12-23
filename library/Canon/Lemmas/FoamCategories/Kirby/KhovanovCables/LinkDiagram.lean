/-
The links that framed tangle diagrams without ends draw.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.FoamCategories.Kirby.Satellite

/-!
# Diagrams of links with named components

A framed tangle diagram without ends is a diagram of a link in `ℝ³` whose components are numbered:
the strands with the name `i` draw the component number `i`.

## Main definitions

* `FoamCat.FramedTangle.IsDiagramOf`: the diagram draws the link.
-/

open Diagram Diagram.Layered
open scoped Manifold

namespace FoamCat

variable {r : ℕ}

/-- A layer with the directions of its strands, without their names. -/
def TangleLayer.dropNames (l : TangleLayer r) : CautisKamnitzer.TangleLayer :=
  (l.1.map Prod.snd,
    match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl x) => .cap x.2
    | .inr (.inr (.inl x)) => .cup x.2
    | .inr (.inr (.inr (x, y, o))) => .cross x.2 y.2 o,
    l.2.2.map Prod.snd)

namespace FramedTangle

variable (T : FramedTangle r [] [])

/-- The rows of a diagram without ends, from the top down, as a sliced word. -/
def rows : List (List Elementary) :=
  (T.layers.map fun l => CautisKamnitzer.layerRow (TangleLayer.dropNames l)).reverse

/-- The strand at the end `g` of a piece in the rows of `T`. -/
def strandAtEnd (g : ℕ × Bool × ℕ) : Option (TangleStrand r) :=
  (levelWord [] T.layers (T.layers.length - if g.2.1 then g.1 else g.1 + 1))[g.2.2]?

/-- **The framed tangle `T` without ends is a diagram of the link `L`** in `ℝ³`, component by
component: the code that its rows draw is read off a plane diagram of `L` in such a way that the
strands named `i` lie on the `i`-th component and are directed like it. -/
def IsDiagramOf (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r) : Prop :=
  ∃ (o : (Sliced.toPD T.rows).Orientation) (D : PlaneDiagram r)
    (comp : (Sliced.toPD T.rows).Dart → Fin r) (par : (Sliced.toPD T.rows).Dart → ℝ),
    (Sliced.toPD T.rows).IsMarking o D comp par ∧ D.IsDiagramOf L ∧
      ∀ c i, let g := (Sliced.dartEnds T.rows).getD (4 * c.val + i.val) (0, false, 0)
        ∃ up : Bool, T.strandAtEnd g = some (some (comp (c, i)), up) ∧
          o.out (c, i) = (g.2.1 == up)

end FramedTangle

end FoamCat
