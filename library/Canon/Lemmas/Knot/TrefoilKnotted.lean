/-
The trefoil knots are not isotopic to the unknot.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.TrefoilGroup

/-!
# The trefoil is knotted

The left trefoil `Knot.leftTrefoil` and its mirror image `Knot.rightTrefoil` are not isotopic to
the unknot `Knot.unknot`; their images are neither ambient isotopic nor coarsely equivalent to the
plane circle.

The proof has three parts, each in its own file:

* an isotopy of links in `ℝ³` extends to a homeomorphism of `ℝ³`
  (`Canon.Lemmas.Knot.IsotopyExtensionLink`);
* the fundamental group of the complement of the plane circle is commutative
  (`Canon.Lemmas.Knot.PlaneCircleComplement`);
* the fundamental group of the complement of the trefoil curve is not commutative
  (`Canon.Lemmas.Knot.TrefoilLoops`, `Canon.Lemmas.Knot.TrefoilGroup`).

## Main results

* `Knot.not_isotopic_leftTrefoil_unknot`, `Knot.not_isotopic_rightTrefoil_unknot`: the two
  trefoils are non-trivial knots.
* `Knot.not_coarseEquivalent_leftTrefoil_unknot`, `Knot.not_ambientIsotopic_leftTrefoil_unknot` and
  their analogues for the right trefoil: the statements for the images.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The image of the unknot is the image of the curve `t ↦ (cos t, sin t, 0)`. -/
theorem carrier_unknot_eq_range : unknot.carrier = Set.range unknotCurve := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- The image of the left trefoil is the image of the trefoil curve. -/
theorem carrier_leftTrefoil_eq_range : leftTrefoil.carrier = Set.range trefoilCurve := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- The image of the right trefoil is the mirror image of the image of the left trefoil. -/
theorem carrier_rightTrefoil_eq_image :
    rightTrefoil.carrier = mirrorMap '' leftTrefoil.carrier := by
  unfold rightTrefoil Link.mirror
  exact Link.carrier_map _ _ _ _ _

/-- No homeomorphism of `ℝ³` maps the image of the left trefoil onto the image of the unknot: the
two sets are not coarsely equivalent. -/
theorem not_coarseEquivalent_leftTrefoil_unknot :
    ¬ CoarseEquivalent leftTrefoil.carrier unknot.carrier := by
  rw [carrier_leftTrefoil_eq_range, carrier_unknot_eq_range]
  exact not_exists_homeomorph_image_range_trefoilCurve

/-- No homeomorphism of `ℝ³` maps the image of the right trefoil onto the image of the unknot: the
two sets are not coarsely equivalent. -/
theorem not_coarseEquivalent_rightTrefoil_unknot :
    ¬ CoarseEquivalent rightTrefoil.carrier unknot.carrier := by
  rintro ⟨φ, hφ⟩
  refine not_coarseEquivalent_leftTrefoil_unknot
    ⟨mirrorMap.toHomeomorph.trans φ, ?_⟩
  rw [carrier_rightTrefoil_eq_image, Set.image_image] at hφ
  exact hφ

/-- The image of the left trefoil is not ambient isotopic to the image of the unknot. -/
theorem not_ambientIsotopic_leftTrefoil_unknot :
    ¬ AmbientIsotopic leftTrefoil.carrier unknot.carrier := by
  rintro ⟨h, -, -, h1⟩
  exact not_coarseEquivalent_leftTrefoil_unknot ⟨h 1, h1⟩

/-- The image of the right trefoil is not ambient isotopic to the image of the unknot. -/
theorem not_ambientIsotopic_rightTrefoil_unknot :
    ¬ AmbientIsotopic rightTrefoil.carrier unknot.carrier := by
  rintro ⟨h, -, -, h1⟩
  exact not_coarseEquivalent_rightTrefoil_unknot ⟨h 1, h1⟩

/-- **The trefoil is knotted.** The left trefoil is not isotopic to the unknot. -/
theorem not_isotopic_leftTrefoil_unknot : ¬ leftTrefoil.IsotopicB unknot := fun h =>
  not_coarseEquivalent_leftTrefoil_unknot h.coarseEquivalent_carrier

/-- The right trefoil is not isotopic to the unknot. -/
theorem not_isotopic_rightTrefoil_unknot : ¬ rightTrefoil.IsotopicB unknot := fun h =>
  not_coarseEquivalent_rightTrefoil_unknot h.coarseEquivalent_carrier

end Knot
