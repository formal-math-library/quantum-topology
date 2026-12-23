/-
The sphere image of a link of period one and the associated link of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Knot.AssociatedSphereLink

/-!
# The sphere image of a link is the image of its associated link

`Canon.Link.sphereImage` carries a link of period one in `ℝ³` to a subset of the 3-sphere,
`Knot.Link.associatedSphereLink` carries a link of period `2π` in `ℝ³` to a link of the 3-sphere.
After the change of parameter the two curves agree point by point, so the subset is the image of
the associated link, and the components correspond.

## Main results

* `Published3.Links.SphereImage.associatedSphereLink_ofPeriodOne_apply`
* `Published3.Links.SphereImage.sphereImage_eq_carrier_associatedSphereLink`
* `Published3.Links.SphereImage.carrier_associatedSphereLink`
-/

open scoped Manifold Real

noncomputable section

namespace Published3.Links.SphereImage

variable {n : ℕ}

/-- The associated link of the 3-sphere is the link `Knot.Link.toSphere`: both have the same
coordinates in `ℝ⁴`. -/
theorem associatedSphereLink_eq_toSphere
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : L.associatedSphereLink = L.toSphere :=
  Knot.Link.eq_of_coe_apply_eq fun i t =>
    (Classical.choose_spec L.exists_sphere_apply_eq i t).trans (Knot.stereoInv_coe (L i t)).symm

/-- The associated link of the form of period `2π` of a link of period one runs, at the parameter
`t`, through the point of the 3-sphere that lies over the point of the link at `t / 2π`: the two
ways into the sphere agree on every component, with its direction. -/
theorem associatedSphereLink_ofPeriodOne_apply (L : Canon.Link) (e : Fin n ≃ Fin L.numComponents)
    (i : Fin n) (t : ℝ) :
    (Knot.Link.ofPeriodOne L e).associatedSphereLink i t =
      Canon.toSphereThree (L.curve (e i) ((2 * π)⁻¹ * t)) := by
  rw [associatedSphereLink_eq_toSphere, Knot.toSphereThree_eq_stereoInv]
  rfl

/-- The sphere image of a link of period one is the image of the link of the 3-sphere associated to
its form of period `2π`, for any numbering of its components. -/
theorem sphereImage_eq_carrier_associatedSphereLink (L : Canon.Link)
    (e : Fin n ≃ Fin L.numComponents) :
    L.sphereImage = (Knot.Link.ofPeriodOne L e).associatedSphereLink.carrier := by
  rw [associatedSphereLink_eq_toSphere]
  exact Knot.Link.sphereImage_eq_carrier_toSphere L e

/-- The image of the link of the 3-sphere associated to a link of period `2π` is the sphere image
of the form of period one of that link. -/
theorem carrier_associatedSphereLink (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.associatedSphereLink.carrier = L.toPeriodOne.sphereImage := by
  rw [associatedSphereLink_eq_toSphere]
  exact L.sphereImage_toPeriodOne.symm

end Published3.Links.SphereImage
