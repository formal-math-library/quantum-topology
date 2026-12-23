/-
Mirror images of links in space and in the sphere.
-/
import Canon.Knot.SphereMirror
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Sphere

/-!
# Mirror images in the sphere

The mirror image of a link of `ℝ³` goes to that of its stereographic image, isotopic links have
isotopic mirror images, and the mirror image of the mirror image is the link.

## Main results

* `LinkPoly.MortonCromwell.toSphere_mirror`
* `LinkPoly.MortonCromwell.isotopic_sphereMirror`
* `LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq`
-/

open scoped Manifold

namespace LinkPoly.MortonCromwell

/-- The stereographic image of the mirror image is the mirror image of the stereographic image. -/
theorem toSphere_mirror {k : ℕ}
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    K.mirror.toSphere = K.toSphere.sphereMirror := by
  refine Knot.Link.ext fun i t => Subtype.ext ?_
  have hs : (K.toSphere.sphereMirror i t : EuclideanSpace ℝ (Fin 4)) =
      Knot.sphereMirrorMap (K.toSphere i t) := rfl
  rw [hs, Knot.sphereMirrorMap_apply, Knot.Link.toSphere_apply, Knot.Link.toSphere_apply,
    Knot.stereoInv_apply, Knot.stereoInv_apply]
  have hm : K.mirror i t = !₂[K i t 0, K i t 1, -K i t 2] := Knot.mirrorMap_apply _
  have hn : ‖K.mirror i t‖ ^ 2 = ‖K i t‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, Knot.norm_sq_eq_sum_three, hm]
    simp
  rw [hn, hm]
  ext j
  fin_cases j <;> simp [neg_div]

/-- Isotopic links have isotopic mirror images. -/
theorem isotopic_sphereMirror {k : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : L.IsotopicB L') : L.sphereMirror.IsotopicB L'.sphereMirror :=
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  h.map (Manifold.sphereEquiv Knot.sphereMirrorMap)
    ((Manifold.contMDiff_sphereEquiv Knot.sphereMirrorMap).of_le le_top)
    (Manifold.sphereEquiv Knot.sphereMirrorMap).injective
    (Knot.Link.injective_mfderiv_sphereEquiv Knot.sphereMirrorMap)

/-- Reflecting twice gives the link back. -/
theorem sphereMirror_sphereMirror_eq {k : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    K.sphereMirror.sphereMirror = K :=
  Knot.Link.ext fun i t => Subtype.ext <| by
    show Knot.sphereMirrorMap (Knot.sphereMirrorMap (K i t)) = (K i t : EuclideanSpace ℝ (Fin 4))
    rw [Knot.sphereMirrorMap_apply, Knot.sphereMirrorMap_apply]
    ext j
    fin_cases j <;> simp

end LinkPoly.MortonCromwell
