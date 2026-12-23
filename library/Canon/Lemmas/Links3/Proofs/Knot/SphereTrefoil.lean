import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Knot.Complement
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Links3.Proofs.Knot.Trefoil
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.SmoothTube

/-!
# The trefoil of the 3-sphere, its complement and its tube

Some proofs use the trefoil `ζ ↦ (4/5 ζ², 3/5 ζ³)` of the 3-sphere, its stereographic image in
`ℝ³`, its complement and a closed solid torus around it.  They are the official torus knot
`T(3, 2)` of the Clifford torus and the official right trefoil up to isotopy, the official
complement, and an official zero-framed tube.

## Main results

* `Published3.Links.SphereTrefoil.trefoilPoint_agreement`: the curve in the 3-sphere.
* `Published3.Links.SphereTrefoil.trefoilCurve_agreement`: the curve in `ℝ³`.
* `Published3.Links.SphereTrefoil.trefoilComplement_agreement`: the complement.
* `Published3.Links.SphereTrefoil.trefoilTube_agreement`: the solid torus.
-/

noncomputable section

open Canon.KnotExample Metric Real
open scoped Manifold

namespace Published3.Links.SphereTrefoil

/-- The trefoil `t ↦ (4/5 ζ², 3/5 ζ³)`, where `ζ = exp (it)`, as an official knot of the
3-sphere. -/
def trefoil : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  (Knot.Link.ofPeriodOne trefoilKnot (Equiv.refl (Fin 1))).toSphere

/-- The curve of this knot, run with period one, is `trefoilPoint`. -/
theorem trefoil_apply (t : ℝ) : trefoil 0 (2 * π * t) = trefoilPoint t := by
  rw [← toSphereThree_trefoilCurve, Knot.toSphereThree_eq_stereoInv]
  show Knot.stereoInv (trefoilCurve ((2 * π)⁻¹ * (2 * π * t))) = _
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- **The trefoil curve of the 3-sphere.**  The closed curve `trefoilPoint` is a smooth knot, and it
is isotopic to the official torus knot `T(3, 2)`. -/
theorem trefoilPoint_agreement (h : Int.gcd 3 2 = 1) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, K 0 (2 * π * t) = trefoilPoint t) ∧ K.IsotopicB (Knot.torusKnot 3 2 h) :=
  ⟨trefoil, trefoil_apply, (Knot.Link.isotopic_toSphere_iff.2 isotopicB_rightTrefoil).trans
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot h)⟩

/-- **The trefoil curve of space.**  The closed curve `trefoilCurve` is a smooth knot of `ℝ³`, and
it is isotopic to the official right trefoil. -/
theorem trefoilCurve_agreement :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 (2 * π * t) = trefoilCurve t) ∧ K.IsotopicB Knot.rightTrefoil :=
  ⟨Knot.Link.ofPeriodOne trefoilKnot (Equiv.refl (Fin 1)), fun t => by
    show trefoilCurve ((2 * π)⁻¹ * (2 * π * t)) = _
    rw [inv_mul_cancel_left₀ (by positivity)], isotopicB_rightTrefoil⟩

/-- The points of the trefoil in the 3-sphere are those of the official knot. -/
theorem sphereImage_trefoilKnot : trefoilKnot.sphereImage = trefoil.carrier :=
  Knot.Link.sphereImage_eq_carrier_toSphere trefoilKnot (Equiv.refl (Fin 1))

/-- **The complement of the trefoil.**  The space `TrefoilComplement` is the official complement of
the knot with curve `trefoilPoint`, point by point; and a homeomorphism of the 3-sphere carries it
onto the official complement of the torus knot `T(3, 2)`. -/
theorem trefoilComplement_agreement (h : Int.gcd 3 2 = 1) :
    (∃ e : TrefoilComplement ≃ₜ trefoil.complement, ∀ x, (e x : Canon.SphereThree) = x) ∧
      ∃ (Φ : Canon.SphereThree ≃ₜ Canon.SphereThree)
        (e : TrefoilComplement ≃ₜ (Knot.torusKnot 3 2 h).complement),
        ∀ x, (e x : Canon.SphereThree) = Φ x := by
  refine ⟨⟨Homeomorph.setCongr (congrArg compl sphereImage_trefoilKnot), fun _ => rfl⟩, ?_⟩
  obtain ⟨K, hK, hiso⟩ := trefoilPoint_agreement h
  obtain rfl : K = trefoil := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0, ← mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0) t, hK,
      trefoil_apply]
  obtain ⟨Φ, hΦ⟩ := hiso.equivalent.unorientedEquivalent.ambientIsotopic_carrier.exists_homeomorph
  refine ⟨Φ, Φ.subtype fun x => ?_, fun _ => rfl⟩
  rw [sphereImage_trefoilKnot]
  show x ∉ trefoil.carrier ↔ Φ x ∉ (Knot.torusKnot 3 2 h).carrier
  rw [← hΦ, Φ.injective.mem_set_image]

/-- **The solid torus around the trefoil.**  The embedding `trefoilTube` of `S¹ × D²` is the solid
torus of an official tube of the knot with curve `trefoilPoint`; this tube is zero-framed and
preserves the orientation of the 3-sphere. -/
theorem trefoilTube_agreement :
    ∃ T : Knot.Tube trefoil,
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), T 0 (t, w) = trefoilTube (Circle.exp t, w)) ∧
        T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨h, hl⟩ := isSeifertFramedTube_trefoilTubeMap
  have hK : h.link = trefoil := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0, ← mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0) t, trefoil_apply,
      ← standardTubeMap_twoStrand]
    show trefoilTubeMap (Circle.exp _, 0) = _
    simp [trefoilTubeMap, circleTripleTwist]
  have ho : Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3) =
      Manifold.sphereOrientation 3 :=
    congrArg Manifold.Orientation.ofOther (Manifold.toOther_sphereOrientation 3).symm
  have hT : h.tube.PreservesOrientation (Manifold.sphereOrientation 3) :=
    ho ▸ h.preservesOrientation_tube
  have h0 : h.tube.IsZeroFramed := (h.tube.isZeroFramed_iff_isSeifertFramedTube hT).2 fun i => by
    rw [h.range_link, h.circleTube_tube, Manifold.toOther_sphereOrientation]
    exact ⟨h, hl⟩
  exact hK ▸ ⟨h.tube, fun _ _ => rfl, h0, hT⟩

end Published3.Links.SphereTrefoil
