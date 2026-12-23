/-
Two round circles with different colours and directions.
-/
import Canon.Lemmas.RibbonGraph.RoundPair

/-!
# Two round circles with different colours and directions

The two parallel circles of `RibbonGraphB.Diagram.roundPair`, each with its own colour and its own
direction.

## Main definitions

* `Published2.RibbonGraph.twoCircles X Y d e`: the diagram of the two circles in the cube.
* `Published2.RibbonGraph.twoCirclesDrawing X Y d e`: the two circles drawn in the 3-sphere.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published2.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of two annuli with the directions `d` and `e`. -/
def twoCirclesGraph (d e : Bool) : RibbonGraphB where
  ribbons := 2
  coupons := 0
  dir := ![d, e]
  annular _ := true
  legs c _ := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- The diagram of two round annuli at the heights `1/2` and `3/4`: the lower one has the colour `X`
and the direction `d`, the upper one the colour `Y` and the direction `e`. -/
def twoCircles (X Y : C) (d e : Bool) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := twoCirclesGraph d e
  colouring := ⟨![X, Y], fun c => c.elim0⟩
  strand := pairStrand
  framing _ _ := (0, 0, 1)
  plaque c := c.elim0
  boundary_covered := (Diagram.roundPair X d).boundary_covered
  plaque_upward c := c.elim0
  strand_contDiff := (Diagram.roundPair X d).strand_contDiff
  framing_contDiff := (Diagram.roundPair X d).framing_contDiff
  plaque_contDiff c := c.elim0
  framing_independent := (Diagram.roundPair X d).framing_independent
  plaque_immersion c := c.elim0
  annular_periodic := (Diagram.roundPair X d).annular_periodic
  strand_injective := (Diagram.roundPair X d).strand_injective
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  strand_mem_openCube := (Diagram.roundPair X d).strand_mem_openCube
  plaque_mem_openCube c := c.elim0
  free_end _ hb := absurd hb.1 Bool.true_eq_false_eq_False

/-- The two circles drawn in the 3-sphere by `RibbonGraphB.roundChart`. -/
def twoCirclesDrawing (X Y : C) (d e : Bool) :
    InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  InManifold.Drawing.mk (twoCircles X Y d e) univ roundChart isOpen_univ (subset_univ _)
    contMDiff_roundChart.contMDiffOn injective_roundChart.injOn fun p _ => preserves_roundChart p

end Published2.RibbonGraph
