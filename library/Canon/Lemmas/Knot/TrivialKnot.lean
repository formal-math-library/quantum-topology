/-
Trivial knots in coordinate balls of Euclidean 3-space and of the 3-sphere are unknotted.
-/
import Canon.Lemmas.Knot.SkeinTripleSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Skein.BallStandard

/-!
# Trivial knots in coordinate balls are unknotted

A trivial knot of an oriented 3-manifold is the image of the standard unknot under an oriented
coordinate ball (`Knot.IsTrivialKnot`).  In Euclidean 3-space and in the 3-sphere every trivial
knot is isotopic to the standard unknot.

## Main results

* `Knot.IsTrivialKnot.isotopic_unknot`: the trivial knots of `ℝ³`.
* `Knot.IsTrivialKnot.isotopic_unknot_toSphere`: the trivial knots of the 3-sphere.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **A trivial knot of `ℝ³` is isotopic to the standard unknot.**  A slide carries its
coordinate ball to the identity chart, hence the knot to the standard unknot with its
parametrization. -/
theorem IsTrivialKnot.isotopic_unknot {T : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) : T.IsotopicB unknot := by
  obtain ⟨φ, hφ, hT⟩ := h
  obtain ⟨J, hJ, hJφ⟩ := Skein.BallStandard.exists_isSlide_comp_eq hφ
  have hmap : hJ.mapLink T = unknot := Link.ext fun i t => by
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi, hJ.mapLink_apply, hT, hJφ _ (unknot_mem_standardBall t)]
  exact hmap ▸ hJ.isotopic_mapLink T

/-- **A trivial knot of the 3-sphere is isotopic to the standard unknot.**  A stereographic
projection from a point off the coordinate ball of the knot carries it to a trivial knot of
`ℝ³`, which is isotopic to the standard unknot. -/
theorem IsTrivialKnot.isotopic_unknot_toSphere
    {T : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTrivialKnot (Manifold.sphereOrientation 3) T) : T.IsotopicB unknot.toSphere := by
  obtain ⟨K, hK, hTK⟩ := h.exists_toSphere
  exact hTK.trans hK.isotopic_unknot.toSphere

end Knot
