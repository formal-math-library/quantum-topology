/-
The group of the trefoil knot as the group of the torus knot T(2, 3).
-/
import Canon.Lemmas.APolynomial.Examples
import Canon.Published3.Knot.TorusKnotGroup
import Canon.Skein.CharacterVariety.TorusKnot

/-!
# The group of the trefoil

The proofs about the trefoil use the group `⟨x, y | x² = y³⟩`.  It is the official group of the
torus knot `T(2, 3)`, with the same generators, and the official group of `T(2, 2n+1)` for `n = 1`.
The meridian and the longitude of the proofs are those of `T(2, 2n+1)`, conjugated by one element.

## Main definitions

* `Published3.Links.TorusKnotGroup.trefoilEquiv`: the isomorphism with the group of `T(2, 3)`.
* `Published3.Links.TorusKnotGroup.trefoilEquivOne`: the isomorphism with the group of `T(2, 2n+1)`
  for `n = 1`.

## Main results

* `Published3.Links.TorusKnotGroup.relator_eq`: the relator.
* `Published3.Links.TorusKnotGroup.trefoilEquiv_x`,
  `Published3.Links.TorusKnotGroup.trefoilEquiv_y`: the generators.
* `Published3.Links.TorusKnotGroup.trefoilEquivOne_meridian`,
  `Published3.Links.TorusKnotGroup.trefoilEquivOne_longitude`: the meridian and the longitude.
-/

namespace Published3.Links.TorusKnotGroup

open Published3 (TorusKnotGroup)

/-- The relator of the trefoil in the proofs is the official relator of the torus knot `T(p, q)` for
`p = 2` and `q = 3`. -/
theorem relator_eq : TrefoilPresentation.relator = TorusKnotGroup.relator 2 3 :=
  rfl

/-- The group of the trefoil in the proofs is the official group of the torus knot `T(2, 3)`. -/
def trefoilEquiv : TrefoilPresentation.Grp ≃* TorusKnotGroup 2 3 :=
  QuotientGroup.quotientMulEquivOfEq
    (congrArg (fun r => Subgroup.normalClosure {r}) relator_eq)

/-- The generator `x` of the trefoil group of the proofs is the official first generator `a`, for
the torus knot `T(2, 3)`. -/
theorem trefoilEquiv_x : trefoilEquiv TrefoilPresentation.x = TorusKnotGroup.a 2 3 :=
  rfl

/-- The generator `y` of the trefoil group of the proofs is the official second generator `b`, for
the torus knot `T(2, 3)`. -/
theorem trefoilEquiv_y : trefoilEquiv TrefoilPresentation.y = TorusKnotGroup.b 2 3 :=
  rfl

/-- The group of the trefoil in the proofs is the official group of the torus knot `T(2, 2n+1)` for
`n = 1`, with the same generators. -/
def trefoilEquivOne : TrefoilPresentation.Grp ≃* _root_.TorusKnotGroup 1 :=
  trefoilEquiv.trans (MulEquiv.refl _)

/-- The meridian `y⁻¹ x` of the trefoil in the proofs is the official meridian `a b⁻¹` of the torus
knot `T(2, 2n+1)` for `n = 1`, conjugated by `b⁻¹`. -/
theorem trefoilEquivOne_meridian :
    trefoilEquivOne TrefoilPresentation.meridian =
      MulAut.conj (.of 1)⁻¹ (_root_.TorusKnotGroup.meridian 1) := by
  rw [_root_.TorusKnotGroup.meridian, TrefoilPresentation.meridian, map_mul, map_inv,
    MulAut.conj_apply]
  change (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 = _
  group

/-- The longitude of the trefoil in the proofs is the official longitude of the torus knot
`T(2, 2n+1)` for `n = 1`, conjugated by `b⁻¹` like the meridian. -/
theorem trefoilEquivOne_longitude :
    trefoilEquivOne TrefoilPresentation.longitude =
      MulAut.conj (.of 1)⁻¹ (_root_.TorusKnotGroup.longitude 1) := by
  have hab : (.of 0 ^ 2 : _root_.TorusKnotGroup 1) = .of 1 ^ 3 := by
    have h := congrArg trefoilEquivOne TrefoilPresentation.x_sq_eq_y_cube
    rwa [map_pow, map_pow] at h
  have ha : MulAut.conj (.of 1)⁻¹ (.of 0 ^ 2 : _root_.TorusKnotGroup 1) = .of 0 ^ 2 := by
    rw [hab, MulAut.conj_apply]
    group
  have h6 : (-4 * 1 - 2 : ℤ) = -(6 : ℕ) := rfl
  rw [TrefoilPresentation.longitude, map_mul, map_pow, map_pow, map_inv, trefoilEquivOne_meridian,
    _root_.TorusKnotGroup.longitude, map_mul, ha, map_zpow, h6, zpow_neg, zpow_natCast, inv_pow]
  rfl

end Published3.Links.TorusKnotGroup
