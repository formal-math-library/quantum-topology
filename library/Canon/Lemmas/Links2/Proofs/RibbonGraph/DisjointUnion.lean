/-
Disjoint unions of ribbon graphs, for graphs by curves and squares and for official graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.ImageGraph
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Union
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphSum

/-!
# Disjoint unions of ribbon graphs

`Published2.GraphsIn.disjointUnion` puts ribbon graphs of two oriented 3-manifolds side by side in
the disjoint union of the manifolds.  `Canon.EmbeddedRibbonGraph.disjointSum` does so for graphs
given by curves and squares.  The two agree.

## Main result

* `Published2.Links.RibbonGraph.hasPicture_disjointUnion_iff`
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

open Canon (CouponColour EmbeddedRibbonGraph)
open Canon.Skein (RibbonPicture)
open RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o' : Manifold.Orientation (𝓡 3) N}
  {T : InManifold V o} {T' : InManifold V o'}

/-- **Disjoint unions of graphs by curves and squares.**  Let the ribbon graphs `T` and `T'` of two
manifolds cover the points of the graphs `G` and `G'`.  The disjoint union of `T` and `T'` has the
picture of the graphs `G` and `G'` side by side exactly when `T` has the picture of `G` and `T'` has
that of `G'`. -/
theorem hasPicture_disjointUnion_iff {G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {G' : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) N} (hT : T.support = G.image)
    (hT' : T'.support = G'.image) :
    HasPicture (GraphsIn.disjointUnion T T') (RibbonPicture.ofGraph (G.disjointSum G')) ↔
      HasPicture T (RibbonPicture.ofGraph G) ∧ HasPicture T' (RibbonPicture.ofGraph G') :=
  (hasPicture_union_iff (by rw [GraphsIn.support_map, hT, G.image_mapInl])
    (by rw [GraphsIn.support_map, hT', G'.image_mapInr]) _ _).trans
      (and_congr (hasPicture_map_iff _ _ _ _) (hasPicture_map_iff _ _ _ _))

end Published2.Links.RibbonGraph
