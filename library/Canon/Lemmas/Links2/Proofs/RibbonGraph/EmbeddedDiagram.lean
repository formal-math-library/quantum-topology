/-
Ribbon graphs given by an embedded diagram and any labelling of it.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Labelling
import Canon.Published2.ColouredRibbonGraph.Presented
import Canon.Published2.GraphsIn.Map

/-!
# Ribbon graphs given by embedded diagrams

A closed diagram of the cube and an embedding of a neighbourhood of it into an oriented 3-manifold
give a ribbon graph.  The official graph is the image (`Published2.GraphsIn.map`) of the graph of
space that the diagram presents, and in a coordinate cube
`Published2.ColouredRibbonGraph.presentedIn`.  The proofs form a graph by framed curves and squares,
`RibbonGraphB.Diagram.Realisation.embedded`, with any colours of the ribbons and labels of the
coupons.  For colours and labels in a category with duals the official graph is its picture.

## Main definitions and results

* `Published2.Links.RibbonGraph.coloured`: a closed diagram with other colours.
* `Published2.Links.RibbonGraph.isPictureOf_embedded_map`: images under an embedding.
* `Published2.Links.RibbonGraph.isPictureOf_embedded_presentedIn`: graphs in a coordinate cube.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Published2.ColouredRibbonGraph (presentedIn)
open RibbonGraphB RibbonSkein.OtherBridge

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The closed diagram `D` with the colours `K`. -/
def coloured (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (K : D.graph.Colouring V) :
    Diagram (Boundary.empty : Boundary V) Boundary.empty where
  __ := D
  colouring := K
  boundary_covered top a ha := by cases top <;> simp [Boundary.empty] at ha
  free_end b hb := (D.not_isFree_empty b hb).elim

/-- The labels of a diagram with the colours `K` are those of `K`. -/
private theorem colourLabelling_coloured
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (K : D.graph.Colouring V) :
    (coloured D K).colourLabelling = (labellingEquivColouring V D.graph).symm K := by
  refine labelling_ext rfl (funext fun c => ?_)
  refine congrArg (Canon.CouponLabel.mk _ _) ?_
  simp only [Diagram.endsColour, Category.assoc]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ψ : ℝ × ℝ × ℝ → M}
  {U : Set (ℝ × ℝ × ℝ)} {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The image of the ribbon graph of space that a diagram presents is the image of its figure. -/
private theorem figure_map_spaceGraph {D : Diagram (Boundary.empty : Boundary V) Boundary.empty}
    (hψ : IsEmbeddingOn (𝓡 3) ψ U) (hU : D.support ⊆ U)
    (h : GraphsIn.EmbedsNear spaceManifoldOrientation o ψ (spaceGraph D).support) :
    (GraphsIn.map (spaceGraph D) ψ h).figure = Figure.image (𝓡 3) ψ D.figure :=
  (Figure.image_comp id ψ D.figure (fun _ _ => mdifferentiableAt_id) fun _ hz =>
    (hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds (hU
      (D.fst_mem_support_of_mem_figure hz)))).mdifferentiableAt (by simp)).symm

/-- **A diagram moved into an oriented three-manifold.**  Let `ψ` embed a neighbourhood of the
closed diagram `D` and keep the orientation, and let the ribbons and coupons of `D` have the colours
`K`. The image under `ψ` of the ribbon graph of space that `D` presents is a picture of the graph by
curves and squares that the proofs form from `D`, for every normal form `R` of `D`. -/
theorem isPictureOf_embedded_map (R : D.Realisation) (K : D.graph.Colouring V)
    (hψ : IsEmbeddingOn (𝓡 3) ψ U) (hU : D.support ⊆ U)
    (ho : ∀ p ∈ U, spaceManifoldOrientation.PreservesAt o ψ p)
    (h : GraphsIn.EmbedsNear spaceManifoldOrientation o ψ (spaceGraph (coloured D K)).support) :
    IsPictureOf (R.embedded ((labellingEquivColouring V D.graph).symm K) hψ hU D.not_isFree_empty)
      (GraphsIn.map (spaceGraph (coloured D K)) ψ h) := by
  let P : InManifold.Drawing V o :=
    InManifold.Drawing.mk (coloured D K) U ψ hψ.isOpen hU hψ.smooth hψ.injOn ho
  let R' : (coloured D K).Realisation :=
    { R with isSquareShear := ⟨R.isSquareShear.contDiff, R.isSquareShear.side, R.isSquareShear.pos,
        R.isSquareShear.port, R.isSquareShear.slope⟩ }
  have h1 := isPictureOf_embedded P R' hψ
  rw [show P.diagram.colourLabelling = _ from colourLabelling_coloured D K] at h1
  rw [show GraphsIn.map (spaceGraph (coloured D K)) ψ h = P.graph from
    InManifold.ext_figure
      ((figure_map_spaceGraph (D := coloured D K) hψ hU h).trans P.figure_graph.symm)]
  exact ⟨h1.carrier_eq, h1.coupons_eq, h1.exists_strand, h1.strand_mem⟩

/-- **The same in an oriented coordinate cube** `ψ`: the ribbon graph that the diagram presents in
the cube is a picture of the graph by curves and squares. -/
theorem isPictureOf_embedded_presentedIn (R : D.Realisation) (K : D.graph.Colouring V)
    (hψ : IsEmbeddingOn (𝓡 3) ψ U) (hU : D.support ⊆ U) (hc : IsOrientedCube o ψ) :
    IsPictureOf (R.embedded ((labellingEquivColouring V D.graph).symm K) hψ hU D.not_isFree_empty)
      (presentedIn hc (coloured D K)) := by
  have h : GraphsIn.EmbedsNear spaceManifoldOrientation o ψ
      (spaceGraph (coloured D K)).support := by
    refine ⟨U, hψ.isOpen, ?_, hψ.smooth, hψ.injOn, fun p _ => hc.2.1 p⟩
    rw [InManifold.support_eq_carrier]
    exact (image_id _).subset.trans hU
  rw [show presentedIn hc (coloured D K) = GraphsIn.map (spaceGraph (coloured D K)) ψ h from
    InManifold.ext_figure (figure_map_spaceGraph (D := coloured D K) hψ hU h).symm]
  exact isPictureOf_embedded_map R K hψ hU (fun p _ => hc.2.1 p) h

end Published2.Links.RibbonGraph

end
