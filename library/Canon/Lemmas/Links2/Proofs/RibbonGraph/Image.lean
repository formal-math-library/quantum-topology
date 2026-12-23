/-
The points of ribbon graphs given by curves and squares.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective

/-!
# The points of a ribbon graph in a manifold

The proofs give a closed ribbon graph by framed curves and squares, `Canon.EmbeddedRibbonGraph`
without free ends.  A ribbon graph `RibbonGraphB.InManifold` is a picture of such a graph when
both have the same coupons and the same strands, with their colours, directions and bands.  We
show that `Canon.EmbeddedRibbonGraph.image`, the union of the curves and of the squares, is then
the set of points of the ribbon graph.  For graphs with free ends, which lie in a bordism, the
same is `CGP.CobordismGraph.image_toOther`.

## Main results

* `Published2.Links.RibbonGraph.support_eq_image`: the points of a graph and of its picture.
* `Published2.Links.RibbonGraph.exists_image_eq_support`: every ribbon graph is a picture, and
  its points are those of the curves and squares.
* `Published2.Links.RibbonGraph.exists_support_eq_image`: in a closed oriented 3-manifold every
  graph given by curves and squares has a picture, and the points are the same.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonSkein.OtherBridge (IsPictureOf)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The points of a ribbon graph.** The points of a ribbon graph in a manifold are the points of
the curves and squares of every graph of which it is the picture. -/
theorem support_eq_image {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {T' : RibbonGraphB.InManifold V o} (h : IsPictureOf T T') :
    T'.support = Canon.EmbeddedRibbonGraph.image T.1 :=
  T'.support_eq_carrier.trans h.carrier_eq

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Every ribbon graph in an oriented 3-manifold is the picture of a graph given by curves and
squares, and its points are the points of these curves and squares. -/
theorem exists_image_eq_support (T' : RibbonGraphB.InManifold V o) :
    ∃ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, IsPictureOf T T' ∧
      Canon.EmbeddedRibbonGraph.image T.1 = T'.support :=
  let ⟨T, hT⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf T'
  ⟨T, hT, (support_eq_image hT).symm⟩

/-- In a closed oriented 3-manifold every graph given by curves and squares has a picture, and
the points of the picture are the points of these curves and squares. -/
theorem exists_support_eq_image [T2Space M] [CompactSpace M] [Nonempty M]
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    ∃ T' : RibbonGraphB.InManifold V o, IsPictureOf T T' ∧
      T'.support = Canon.EmbeddedRibbonGraph.image T.1 :=
  let ⟨_, hφ⟩ := RibbonSkein.OtherBridge.exists_isUprightIn o T
  let ⟨T', hT'⟩ := RibbonSkein.OtherBridge.exists_isPictureOf hφ
  ⟨T', hT', support_eq_image hT'⟩

end Published2.Links.RibbonGraph

end
