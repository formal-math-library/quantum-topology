/-
Pictures of ribbon graphs in space and the official ribbon graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Embedded
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Isotopy

/-!
# Pictures of ribbon graphs in space

The proofs about drawings of ribbon graphs use pictures in space (`Canon.Skein.SpacePicture`): the
points of the ribbons with framing, direction and colour, and the coupons.  The pictures that belong
to official coloured ribbon graphs are those of the graphs without free ends, and the official graph
is determined by the picture up to isotopy.

## Main results

* `Published2.Links.RibbonGraph.exists_hasPicture_space_iff`: the pictures of official graphs.
* `Published2.Links.RibbonGraph.isotopic_of_hasPicture`: graphs with the same picture.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Manifold

namespace Published2.Links.RibbonGraph

open Canon (EmbeddedRibbonGraph CouponColour)
open Canon.Skein (RibbonPicture SpacePicture)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {P : SpacePicture V (CouponColour V)}
  {G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  (hP : RibbonPicture.ofGraph G = P)
include hP

/-- **Pictures in space.**  The picture of a graph in space is the picture of an official coloured
ribbon graph exactly if the graph has no free end.  Every official graph has such a picture, by
`exists_ofGraph_hasPicture`. -/
theorem exists_hasPicture_space_iff :
    (∃ T : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3), HasPicture T P) ↔
      G.numEnds = 0 := by
  subst hP
  exact ⟨fun ⟨T, h⟩ => h.numEnds_eq_zero, fun h => exists_hasPicture_closedGraph ⟨G, h⟩⟩

/-- Official ribbon graphs of space that have the same picture are isotopic. -/
theorem isotopic_of_hasPicture
    {T T' : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)} (h : HasPicture T P)
    (h' : HasPicture T' P) : RibbonSkein.EmbeddedRibbonGraph.Isotopic T T' := by
  subst hP
  have hG := h.numEnds_eq_zero
  exact (isIsotopic_iff_isotopic_space (S := ⟨G, hG⟩) (hasPicture_ofGraph_iff.1 h)
    (hasPicture_ofGraph_iff.1 h')).1 (Relation.EqvGen.refl _)

end Published2.Links.RibbonGraph
