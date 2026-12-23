/-
Links of the 3-sphere whose components are given, in coordinates of `ℝ⁴`, over a link of `ℝ³`.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.Stereographic

/-!
# Links of the 3-sphere with given components over a link of `ℝ³`

The inverse stereographic projection from the pole `(0, 0, 0, 1)` sends a point `x` of `ℝ³` to the
point `(2x, ‖x‖² - 1) / (‖x‖² + 1)` of the unit sphere of `ℝ⁴`.  This file shows that for a link
of `ℝ³` there is a link of the 3-sphere whose components are these points, that such a link is
determined by them, and that the same holds for the projection from the opposite pole, whose
points are `(2x, 1 - ‖x‖²) / (‖x‖² + 1)`.

## Main results

* `Knot.Link.eq_of_coe_apply_eq`: a link of the 3-sphere is determined by the points of `ℝ⁴` on
  its components.
* `Knot.Link.exists_sphere_apply_eq`: the link with the points `(2x, ‖x‖² - 1) / (‖x‖² + 1)`.
* `Knot.Link.exists_sphere_apply_eq_reflect`: the link with the points
  `(2x, 1 - ‖x‖²) / (‖x‖² + 1)`, the mirror image of the former in the hyperplane `x₃ = 0`.
-/

open scoped Manifold

open Metric Module

namespace Knot

namespace Link

variable {n : ℕ}

/-- Two links of the 3-sphere whose components pass through the same points of `ℝ⁴` at every
parameter are equal. -/
theorem eq_of_coe_apply_eq {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) = K' i t) : K = K' :=
  Link.ext fun i t => Subtype.ext (h i t)

/-- For a link `L` of `ℝ³` there is a link of the 3-sphere whose `i`-th component is at the point
`(2x, ‖x‖² - 1) / (‖x‖² + 1)` when the `i`-th component of `L` is at `x`: the image of `L` under
the inverse stereographic projection from the pole `(0, 0, 0, 1)`. -/
theorem exists_sphere_apply_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, ∀ (i : Fin n) (t : ℝ),
      (K i t : EuclideanSpace ℝ (Fin 4)) =
        (‖L i t‖ ^ 2 + 1)⁻¹ • !₂[2 * L i t 0, 2 * L i t 1, 2 * L i t 2, ‖L i t‖ ^ 2 - 1] :=
  ⟨L.toSphere, fun i t => stereoInv_coe (L i t)⟩

/-- For a link `L` of `ℝ³` there is a link of the 3-sphere whose `i`-th component is at the point
`(2x, 1 - ‖x‖²) / (‖x‖² + 1)` when the `i`-th component of `L` is at `x`: the image of `L` under
the inverse stereographic projection from the pole `(0, 0, 0, -1)`, which is the mirror image in
the hyperplane `x₃ = 0` of the image under the projection from `(0, 0, 0, 1)`. -/
theorem exists_sphere_apply_eq_reflect (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, ∀ (i : Fin n) (t : ℝ),
      (K i t : EuclideanSpace ℝ (Fin 4)) =
        (‖L i t‖ ^ 2 + 1)⁻¹ • !₂[2 * L i t 0, 2 * L i t 1, 2 * L i t 2, 1 - ‖L i t‖ ^ 2] := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin 4 =>
      if j = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  refine ⟨L.toSphere.rotate R, fun i t => ?_⟩
  rw [coe_rotate_apply, show L.toSphere i t = stereoInv (L i t) from rfl, stereoInv_coe]
  ext j
  fin_cases j <;> simp [R, stereoVec]

end Link

end Knot
