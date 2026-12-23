/-
The crossings of the shadow of a tangle over a surface.
-/
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular
import Canon.Published2.LinkProjection.Crossings

/-!
# The crossings of a tangle over a surface

In the proofs a tangle over a surface `F` consists of framed loops and arcs in `F × (0, 1)`, and
`Canon.Skein.Tangle.shadowCrossings` is the set of the points of `F` under two of its points.  These
are the official crossing points of the projection to `F` of the union of its loops and arcs.

## Main results

* `Published2.Links.Skein.tangleShadowCrossings_eq`: the crossings of the set of points of a tangle.
* `Published2.Links.Skein.tangleShadowCrossings_eq_crossings_union`: the same with the loops and
  the arcs.
-/

open Set
open Canon.Skein (Tangle)
open Published2.LinkProjection (crossings)
open scoped Manifold ContDiff

namespace Published2.Links.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The crossings of a tangle over a surface are the official crossing points of the projection of
its set of points to the surface. -/
theorem tangleShadowCrossings_eq (T : Tangle F) : T.shadowCrossings = crossings Prod.fst T.image :=
  rfl

/-- The crossings of a tangle over a surface are the official crossing points of the projection of
the union of its loops and arcs, without their framings. -/
theorem tangleShadowCrossings_eq_crossings_union (T : Tangle F) :
    T.shadowCrossings = crossings Prod.fst ((⋃ i, range fun t => (T.loop i t).proj) ∪
      ⋃ j, (fun t => (T.arc j t).proj) '' Icc 0 1) := by
  rw [tangleShadowCrossings_eq, Tangle.image, Tangle.support, image_union, image_iUnion,
    image_iUnion]
  simp only [image_image, ← range_comp, Function.comp_def]

end Published2.Links.Skein
