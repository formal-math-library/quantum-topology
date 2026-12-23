/-
A Seifert surface of a knot of Euclidean 3-space is two-sided.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.NormalTransport
import Canon.Lemmas.Knot.SeifertModelNormal
import Canon.Lemmas.Knot.UnitNormalEdge

/-!
# Seifert surfaces are two-sided

A Seifert surface `F` of a knot `K` of `ℝ³` is, as a topological space, a surface of some genus
with one boundary circle: it is homeomorphic to the complement of an open disc in a standard
surface.  This file shows that such a surface is two-sided in `ℝ³`: it carries a continuous field
of unit normals.  Orientability is thus carried from the model to the embedded surface.

The proof has three steps.  The standard surface is a regular level set, with the normalised
gradient of its equation as unit normal.  A homeomorphism between two smooth surfaces of `ℝ³`
carries a continuous unit normal field from one to the other
(`Knot.exists_isUnitNormal_of_homeomorph`, through the local degree of homeomorphisms of the
plane); this gives a normal field on `F` without the knot.  It extends continuously to the points
of the knot (`Knot.exists_isUnitNormal_of_diff`).

## Main result

* `Knot.IsSeifertSurface.exists_isOrientedSpan`: a Seifert surface of a knot of `ℝ³` is a
  two-sided spanning surface of the knot.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- **A Seifert surface is two-sided.**  A Seifert surface `F` of a knot `K` of `ℝ³` carries a
continuous field of unit normals, so it is a two-sided spanning surface of `K` in the sense of
`Knot.IsOrientedSpan`. -/
theorem IsSeifertSurface.exists_isOrientedSpan
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface K F) : ∃ ν, IsOrientedSpan K F ν := by
  obtain ⟨g, O, hO, ⟨e⟩⟩ := h.exists_homeomorph_standard_inter
  obtain ⟨N, hN⟩ := exists_isUnitNormal_standard g
  obtain ⟨ν, hν⟩ := exists_isUnitNormal_of_homeomorph
    (fun p hp => (h.2.1 p hp).diff_of_isClosed K.isClosed_carrier hp.2)
    (fun p hp => isSurfaceAt_standard_inter g hO hp) e (hN.mono inter_subset_left)
  obtain ⟨ν', hν'⟩ := exists_isUnitNormal_of_diff h.2.1 h.2.2 hν
  exact ⟨ν', IsOrientedSpan.of_isSeifertSurface h hν'.continuousOn hν'.norm_eq_one
    hν'.inner_eq_zero⟩

end Knot
