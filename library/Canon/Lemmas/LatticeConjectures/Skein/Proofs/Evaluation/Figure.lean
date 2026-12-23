/-
The colours of a closed diagram as labels.
-/
import Canon.Bridge.Proofs.CGP.Graph.Figure

/-!
# The colours of a closed diagram as labels

A coupon of a closed diagram is labelled by its signed colours and its morphism as an arrow, so
that the figure of the diagram determines the labels.

## Main definitions

* `LatticeConjectures.Skein.arrowLabelling`: the colours of a diagram as labels.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of a diagram as labels of its ribbons and coupons. -/
def arrowLabelling (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    D.graph.Labelling C (fun _ _ => Arrow C) where
  col := D.colouring.ribbon
  lab c := Canon.CouponLabel.mk
    ((D.graph.legs c false).map fun b => (D.colouring.ribbon b.1, D.graph.upward b true))
    ((D.graph.legs c true).map fun b => (D.colouring.ribbon b.1, D.graph.upward b false))
    (Arrow.mk (D.colouring.coupon c))
  bottom_eq _ := rfl
  top_eq _ := rfl

end LatticeConjectures.Skein
