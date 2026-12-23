import Canon.Lemmas.Links2.Proofs.RibbonGraph.ImageGraph
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion
import Canon.Published2.RibbonSkein.GraphImage

/-!
# Ribbon graphs of an open piece of a manifold

The proofs see a ribbon graph of an open piece of a 3-manifold as a graph of the manifold.  This is
the official image of the graph under the inclusion.

## Main result

* `Published2.Links.RibbonGraph.isPictureOf_pieceGraph_iff`
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour pieceGraph)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {U : TopologicalSpace.Opens M}
  {oU : Manifold.Orientation (𝓡 3) U}

/-- **Graphs of an open piece.**  Let the open piece `U` of the oriented 3-manifold `M` have the
orientation of `M`.  A ribbon graph `T` of `U` is a picture of the graph `G` by curves and squares
exactly when the official image of `T` in `M` is a picture of the graph `G` seen in `M`. -/
theorem isPictureOf_pieceGraph_iff (ho : oU.Preserves o (Subtype.val : U → M))
    {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) U}
    {T : RibbonGraphB.InManifold V oU} :
    IsPictureOf (pieceGraph G)
        (Published2.RibbonSkein.graphImage T contMDiff_subtype_val Subtype.val_injective ho) ↔
      IsPictureOf G T :=
  isPictureOf_map_iff ⟨univ, isOpen_univ, subset_univ _, contMDiff_subtype_val.contMDiffOn,
    Subtype.val_injective.injOn, fun p _ => ho p⟩ contMDiff_subtype_val Subtype.val_injective _

end Published2.Links.RibbonGraph
