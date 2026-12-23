/-
The fundamental group of the complement of the trefoil curve is not commutative; no homeomorphism
of space carries the trefoil curve onto the plane circle.
-/
import Canon.Lemmas.Knot.TrefoilLoops
import Canon.Lemmas.Knot.PlaneCircleComplement

/-!
# The trefoil curve is knotted

The trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of
`Canon.Lemmas.Knot.StandardCurves` and the plane circle `t ↦ (cos t, sin t, 0)` have different
complements in `ℝ³`:

* in the complement of the trefoil curve there are two loops that do not commute up to homotopy
  (`Canon.Lemmas.Knot.TrefoilLoops`: a continuous map of the complement to the space of monic
  cubics with distinct roots, and the permutations of the roots along the two loops);
* in the complement of the plane circle any two loops commute up to homotopy
  (`Canon.Lemmas.Knot.PlaneCircleComplement`).

Hence the two complements are not homeomorphic, and no homeomorphism of `ℝ³` onto itself maps the
trefoil curve onto the plane circle.

## Main results

* `Knot.exists_mul_ne_mul_fundamentalGroup_compl_range_trefoilCurve`: the fundamental group of the
  complement of the trefoil curve is not commutative.
* `Knot.not_nonempty_homeomorph_compl_range_trefoilCurve`: the complements of the trefoil curve and
  of the plane circle are not homeomorphic.
* `Knot.not_exists_homeomorph_image_range_trefoilCurve`: no homeomorphism of `ℝ³` carries the
  trefoil curve onto the plane circle.
-/

open Set

namespace Knot

/-- The curve studied in `Canon.Lemmas.Knot.TrefoilCoordinates` is the trefoil curve. -/
theorem trefoilComplement_curve_eq : TrefoilComplement.curve = trefoilCurve := rfl

/-- The fundamental group of the complement of the trefoil curve in `ℝ³`, based at the origin of
`ℝ³`, is not commutative. -/
theorem exists_mul_ne_mul_fundamentalGroup_compl_range_trefoilCurve :
    ∃ (x : ↥(Set.range trefoilCurve)ᶜ) (p q : FundamentalGroup ↥(Set.range trefoilCurve)ᶜ x),
      p * q ≠ q * p := by
  refine ⟨TrefoilComplement.origin, ?_⟩
  by_contra h
  push Not at h
  exact TrefoilComplement.not_homotopic_core_beta
    (FundamentalGroup.mul_comm_iff_homotopic.1 h _ _)

/-- The complement of the trefoil curve in `ℝ³` is not homeomorphic to the complement of the plane
circle. -/
theorem not_nonempty_homeomorph_compl_range_trefoilCurve :
    ¬ Nonempty (↥(Set.range trefoilCurve)ᶜ ≃ₜ ↥(Set.range unknotCurve)ᶜ) := by
  rintro ⟨e⟩
  obtain ⟨x, p, q, hpq⟩ := exists_mul_ne_mul_fundamentalGroup_compl_range_trefoilCurve
  exact hpq (FundamentalGroup.mul_comm_of_homeomorph e
    mul_comm_fundamentalGroup_compl_range_unknotCurve x p q)

/-- No homeomorphism of `ℝ³` onto itself maps the trefoil curve onto the plane circle. -/
theorem not_exists_homeomorph_image_range_trefoilCurve :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      φ '' Set.range trefoilCurve = Set.range unknotCurve := by
  rintro ⟨φ, hφ⟩
  have h : φ '' (Set.range trefoilCurve)ᶜ = (Set.range unknotCurve)ᶜ := by
    rw [Set.image_compl_eq φ.bijective, hφ]
  exact not_nonempty_homeomorph_compl_range_trefoilCurve
    ⟨(φ.image (Set.range trefoilCurve)ᶜ).trans (Homeomorph.setCongr h)⟩

end Knot
