/-
The two charts of the Riemann sphere: the version of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphere
import Canon.Published2.RiemannSphere.Atlas

/-!
# The charts of the Riemann sphere

The proofs on surfaces use the coordinates `z` and `1 / z` of `OnePoint ℂ`, with values in `ℂ` and
in the Euclidean plane.  Each of these four charts has the domain of the official chart of the same
name and equals it there.  They are equal as charts (`OpenPartialHomeomorph.EqOnSource`), not as
functions: at the one point outside its domain a chart of the proofs has an unspecified value and
the official chart the value `0`.

## Main results

* `Published2.Links.RiemannSphere.coordinate_eqOnSource`, `coordinateAtInfinity_eqOnSource`.
* `Published2.Links.RiemannSphere.finiteChart_eqOnSource`, `infiniteChart_eqOnSource`.
-/

open OnePoint Set

namespace Published2.Links.RiemannSphere

/-- The coordinate `z` of the proofs is the official one: the domains agree, and so do the values
on them. -/
theorem coordinate_eqOnSource :
    Canon.RiemannSphere.coordinate ≈ Published2.RiemannSphere.coordinate := by
  refine ⟨Canon.RiemannSphere.source_coordinate, fun x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hx
  | coe z => exact Canon.RiemannSphere.coordinate_coe z

/-- The coordinate `1 / z` of the proofs is the official one: the domains agree, and so do the
values on them. -/
theorem coordinateAtInfinity_eqOnSource :
    Canon.RiemannSphere.coordinateAtInfinity ≈ Published2.RiemannSphere.coordinateAtInfinity := by
  refine ⟨Canon.RiemannSphere.source_coordinateAtInfinity, fun x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp [Canon.RiemannSphere.inversion, Published2.RiemannSphere.coordinateAtInfinity]
  | coe z =>
    have hz : z ≠ 0 := by simpa using hx
    simp [Canon.RiemannSphere.inversion, hz, Published2.RiemannSphere.coordinateAtInfinity]

/-- The chart of the finite points in the Euclidean plane is the official one: the domains agree,
and so do the values on them. -/
theorem finiteChart_eqOnSource :
    Canon.RiemannSphere.finiteChart ≈ Published2.RiemannSphere.finiteChart := by
  rw [Published2.RiemannSphere.finiteChart, OpenPartialHomeomorph.transHomeomorph_eq_trans]
  exact coordinate_eqOnSource.trans' (Setoid.refl _)

/-- The chart at infinity in the Euclidean plane is the official one: the domains agree, and so do
the values on them. -/
theorem infiniteChart_eqOnSource :
    Canon.RiemannSphere.infiniteChart ≈ Published2.RiemannSphere.infiniteChart := by
  rw [Published2.RiemannSphere.infiniteChart, OpenPartialHomeomorph.transHomeomorph_eq_trans]
  have h : Canon.RiemannSphere.infiniteChart = Canon.RiemannSphere.coordinateAtInfinity.trans
      Canon.RiemannSphere.planeEquiv.toHomeomorph.toOpenPartialHomeomorph :=
    (OpenPartialHomeomorph.trans_assoc _ _ _).symm
  rw [h]
  exact coordinateAtInfinity_eqOnSource.trans' (Setoid.refl _)

end Published2.Links.RiemannSphere
