/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.SphereThreePlane

/-!
# The hyperbolic plane covers the sphere with three punctures isometrically

The sphere with three punctures is the plane without `0` and `1`. The level two group acts on the
hyperbolic plane by isometries, and its orbits are the fibres of a covering map onto the sphere
with three punctures, so this covering is isometric.

## Main definitions and results

* `Hyperbolic.ThricePuncturedSphere.proj`: the covering.
* `Hyperbolic.ThricePuncturedSphere.isIsometricCovering_proj`: it is isometric.
-/

open Topology
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace Hyperbolic.ThricePuncturedSphere

open Pleated Surface.PointPush FareySet.Modular

/-- The covering of the plane without `0` and `1` by the hyperbolic plane. -/
def proj (a : Space 2) : twicePuncturedPlane :=
  planeProj (upperHalfPlaneIsometryEquiv.symm a)

/-- The covering is isometric: its fibres are the orbits of the level two group. -/
theorem isIsometricCovering_proj : IsIsometricCovering proj where
  isCoveringMap :=
    (isCoveringMap_sphereProj.homeomorph_comp spherePlaneHomeo).comp_homeomorph
      upperHalfPlaneIsometryEquiv.symm.toHomeomorph
  surjective := spherePlaneHomeo.surjective.comp
    (isQuotientMap_sphereProjFun.surjective.comp upperHalfPlaneIsometryEquiv.symm.surjective)
  exists_deck a b h := by
    obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 (spherePlaneHomeo.injective h).symm
    let γℝ : SL(2, ℝ) :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ))
    have hsmul : ∀ z : ℍ, γℝ • z = γ • z := fun z => rfl
    refine ⟨upperHalfPlaneIsometryEquiv.symm.trans
      ((IsometryEquiv.constSMul γℝ).trans upperHalfPlaneIsometryEquiv), ?_, fun c => ?_⟩
    · change upperHalfPlaneIsometryEquiv (γℝ • upperHalfPlaneIsometryEquiv.symm a) = b
      rw [hsmul, hγ]
      exact upperHalfPlaneIsometryEquiv.apply_symm_apply b
    · change spherePlaneHomeo (sphereProj (upperHalfPlaneIsometryEquiv.symm
        (upperHalfPlaneIsometryEquiv (γℝ • upperHalfPlaneIsometryEquiv.symm c)))) = _
      rw [upperHalfPlaneIsometryEquiv.symm_apply_apply, hsmul]
      exact congrArg spherePlaneHomeo (sphereProj_eq_iff.2 ⟨γ, rfl⟩)

end Hyperbolic.ThricePuncturedSphere

end
