/-
Ribbon graphs of space drawn by closed diagrams.
-/
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Published2.ColouredRibbonGraph.Presented

/-!
# Ribbon graphs of space drawn by closed diagrams

`Published2.ColouredRibbonGraph.presentedIn` is the ribbon graph that a closed diagram presents in a
coordinate cube of an oriented 3-manifold.  For space itself, with the identity as coordinate cube,
it is the ribbon graph of the proofs.

## Main results

* `Published2.Links.RibbonGraph.spaceGraph_eq_presentedIn`: for a diagram.
* `Published2.Links.RibbonGraph.drawnGraph_eq_presentedIn`: for an expression in elementary graphs.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

open Published2.ColouredRibbonGraph (presentedIn)
open RibbonGraphB (Boundary Diagram drawnGraph spaceGraph)
open RibbonSkein (isOrientedCube_id)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The ribbon graph of space given by a closed diagram of the cube is the one that the diagram
presents in space, with the identity as coordinate cube, for every closed diagram. -/
theorem spaceGraph_eq_presentedIn (Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    spaceGraph Λ = presentedIn isOrientedCube_id Λ :=
  RibbonGraphB.InManifold.ext_figure rfl

/-- The ribbon graph of space drawn by a closed expression in elementary graphs is the one that any
diagram with the figure of the expression presents in space. -/
theorem drawnGraph_eq_presentedIn
    {D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit} (hD : D.IsDrawn)
    {Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty} (h : Λ.figure = D.figure) :
    drawnGraph D hD = presentedIn isOrientedCube_id Λ :=
  RibbonGraphB.InManifold.ext_figure
    ((RibbonGraphB.figure_drawnGraph D hD).trans (congrArg _ h.symm))

end Published2.Links.RibbonGraph
