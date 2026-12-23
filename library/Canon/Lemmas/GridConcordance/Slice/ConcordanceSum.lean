/-
The sum of a knot with the reversed mirror image of a concordant knot bounds a disc in the ball.
-/
import Canon.Knot.SliceKnot
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.ConcordanceGroup.Basic
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Knot.SphereReflection

/-!
# Sums with reversed mirror images

In the concordance group the class of `K.sphereMirror.reverse` is the negative of the class of
the knot `K` of the three-sphere.  Hence every connected sum of `K₀` and `K₁.sphereMirror.reverse`
is concordant to the unknot when `K₀` and `K₁` are concordant, and a knot concordant to the
unknot bounds a disc in the four-ball.

## Main results

* `GridConcordance.map_sphereMirror_reverse`: the class of the reversed mirror image.
* `GridConcordance.concordant_iff_sum_concordant_unknot`: two knots are concordant exactly when
  their difference is concordant to the unknot.
* `GridConcordance.isSlice_of_concordant`: the difference of concordant knots is slice.
-/

open scoped Manifold
open Metric

namespace GridConcordance

variable {K K₀ K₁ J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable {G : Type*} [AddCommGroup G]
  {c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}

/-- In the concordance group the class of the reversed mirror image of a knot of the sphere is
the negative of the class of the knot. -/
theorem map_sphereMirror_reverse (h : Knot.IsConcordanceGroup G c)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    c K.sphereMirror.reverse = -c K := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  have hm : K.sphereMirror.reverse.IsotopicB k.mirror.reverse.toSphere := by
    rw [Knot.Link.toSphere_reverse, Braid.mirror_toSphere_eq_mapDiffeo,
      Knot.Link.sphereMirror_eq_reflected]
    exact (hk.mapDiffeo Braid.reflectDiffeomorph).reverse
  rw [h.map_eq_of_isotopic hm, h.map_mirror_reverse, ← h.map_eq_of_isotopic hk]

/-- Two knots are concordant exactly when a connected sum of the first with the reversed mirror
image of the second is concordant to the unknot. -/
theorem concordant_iff_sum_concordant_unknot
    (hJ : Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse J) :
    Knot.Concordant K₀ K₁ ↔ Knot.Concordant J Knot.unknot.toSphere := by
  obtain ⟨_, _, _, hc⟩ := Knot.exists_isConcordanceGroup
  rw [← hc.eq_iff_concordant, ← hc.map_eq_zero_iff, hc.map_connectedSum _ _ _ hJ,
    map_sphereMirror_reverse hc, add_neg_eq_zero]

/-- A knot concordant to the unknot is slice. -/
theorem isSlice_of_concordant_unknot (h : Knot.Concordant K Knot.unknot.toSphere) :
    Knot.IsSlice K :=
  h.sliceGenus_eq_zero

/-- Every connected sum of a knot with the reversed mirror image of a knot concordant to it is
slice. -/
theorem isSlice_of_concordant (h : Knot.Concordant K₀ K₁)
    (hJ : Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse J) : Knot.IsSlice J :=
  isSlice_of_concordant_unknot ((concordant_iff_sum_concordant_unknot hJ).1 h)

end GridConcordance
