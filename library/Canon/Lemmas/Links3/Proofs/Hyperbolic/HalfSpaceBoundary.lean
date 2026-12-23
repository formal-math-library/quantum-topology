/-
The boundary actions of the isometries in the two half-space models of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrbitLimits
import Canon.Lemmas.Links3.Proofs.Hyperbolic.SphereAtInfinity

/-!
# The boundary action in the half-space models

The isometries of the half-space of `ℝ³` act on `ℝ² ∪ {∞}` in the proofs, by taking limits.  This is
the official action on the Riemann sphere.

## Main definitions and results

* `Published3.Links.HalfSpaceBoundary.toBoundary`: the Riemann sphere as `ℝ² ∪ {∞}`.
* `Published3.Links.HalfSpaceBoundary.boundaryMap_conjUpperHalfSpace`: the actions.
-/

open Filter Hyperbolic Hyperbolic.HalfSpaceModel Published3.HyperboloidModel
open scoped Topology

noncomputable section

namespace Published3.Links.HalfSpaceBoundary

/-- The Riemann sphere `ℂ ∪ {∞}` as `ℝ² ∪ {∞}`. -/
def toBoundary : OnePoint ℂ ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.onePointCongr

/-- The points near a boundary point are the same in the two models. -/
theorem comap_boundaryNhds (w : OnePoint ℂ) :
    comap upperHalfSpaceIsometryEquiv (boundaryNhds (toBoundary w)) = idealNhds w := by
  set H := OrbitLimits.coordHomeomorph.onePointCongr
  have h : (toBoundary w).map (fun a => joinCoord a 0) =
      H (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe b =>
      refine congrArg OnePoint.some ?_
      ext i
      fin_cases i <;> rfl
  have h1 : 𝓝 (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) =
      comap H (𝓝 (H (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)))) := by
    rw [H.comap_nhds_eq, H.symm_apply_apply]
  rw [boundaryNhds, idealNhds, comap_comap, h, h1, comap_comap]
  rfl

/-- **The boundary action** in the proofs is the official one. -/
theorem boundaryMap_conjUpperHalfSpace
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (w : OnePoint ℂ) :
    boundaryMap (conjUpperHalfSpace g) (toBoundary w) = toBoundary (boundaryAction g w) := by
  refine boundaryMap_eq _ ?_
  rw [← map_comap_of_surjective upperHalfSpaceIsometryEquiv.surjective
    (boundaryNhds (toBoundary w)), comap_boundaryNhds, tendsto_map'_iff]
  have h := tendsto_sphereMap g w
  rw [SphereAtInfinity.sphereMap_eq, ← comap_boundaryNhds (boundaryAction g w),
    tendsto_comap_iff] at h
  exact h.congr fun x => (conjUpperHalfSpace_apply g x).symm

end Published3.Links.HalfSpaceBoundary
