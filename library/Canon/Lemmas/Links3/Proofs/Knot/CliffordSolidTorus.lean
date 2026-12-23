import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Published3.Topology.CliffordTorus

/-!
# The parametrised solid torus of the Clifford splitting

The proofs about the exterior of the unknot parametrise the solid torus `x₂² + x₃² ≥ 1/2` of the
3-sphere by `(v, z) ↦ (z / √2, √(1 - |z|² / 2) v)`. The official homeomorphism of this solid torus
onto `S¹ × D²` is `(z₁, z₂) ↦ (z₂ / |z₂|, z₁ / |z₂|)`. One follows the other by the radial map
`z ↦ z / √(2 - |z|²)` of the disc, which fixes the boundary circle.

## Main results

* `Published3.Links.cliffordLower_eq`: both are homeomorphisms with the same subset of the sphere.
* `Published3.Links.cliffordLowerHomeomorph_circleProdExterior`: they differ by the radial map.
* `Published3.Links.cliffordLowerHomeomorph_circleProdExterior_of_norm_eq_one`: on the boundary
  torus they are inverse to each other.
-/

noncomputable section

open Metric

namespace Published3.Links

/-- The official solid torus `x₀² + x₁² ≤ 1/2` is the region `x₂² + x₃² ≥ 1/2`. -/
theorem cliffordLower_eq : cliffordLower = {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  ext y
  have h := mem_sphere_zero_iff_norm.1 y.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  show y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 / 2 ↔ 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2
  constructor <;> intro _ <;> linarith

/-- The parametrisation of the solid torus by the proofs and the official homeomorphism onto
`S¹ × D²` differ by the radial homeomorphism `z ↦ z / √(2 - |z|²)` of the disc. -/
theorem cliffordLowerHomeomorph_circleProdExterior (v : Circle) (z : closedBall (0 : ℂ) 1) :
    ∃ h : (Surgery.Unknot.circleProdExterior (v, z)).1 ∈ cliffordLower,
      (cliffordLowerHomeomorph ⟨_, h⟩).1 = v ∧
        ((cliffordLowerHomeomorph ⟨_, h⟩).2 : ℂ) = z / √(2 - ‖(z : ℂ)‖ ^ 2) := by
  refine ⟨cliffordLower_eq.ge (Surgery.Unknot.circleProdExterior (v, z)).2, ?_⟩
  set r := Complex.cliffordRadius z
  have hr : 0 < r := Complex.cliffordRadius_pos z
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h₁ : ((((z : ℂ) / (√2 : ℝ)).re : ℝ) + (((z : ℂ) / (√2 : ℝ)).im : ℝ) * Complex.I : ℂ) =
      z / (√2 : ℝ) := Complex.re_add_im _
  have h₂ : ((((r : ℂ) * v).re : ℝ) + (((r : ℂ) * v).im : ℝ) * Complex.I : ℂ) = r * v :=
    Complex.re_add_im _
  have hn : ‖(r * v : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · refine Circle.ext ?_
    show ((((r : ℂ) * v).re : ℝ) + (((r : ℂ) * v).im : ℝ) * Complex.I : ℂ) /
      ‖((((r : ℂ) * v).re : ℝ) + (((r : ℂ) * v).im : ℝ) * Complex.I : ℂ)‖ = v
    rw [h₂, hn, mul_div_cancel_left₀ _ hr']
  · show ((((z : ℂ) / (√2 : ℝ)).re : ℝ) + (((z : ℂ) / (√2 : ℝ)).im : ℝ) * Complex.I : ℂ) /
      ‖((((r : ℂ) * v).re : ℝ) + (((r : ℂ) * v).im : ℝ) * Complex.I : ℂ)‖ = _
    have h : √(2 - ‖(z : ℂ)‖ ^ 2) = √2 * r := by
      rw [show 2 - ‖(z : ℂ)‖ ^ 2 = 2 * r ^ 2 by rw [Complex.cliffordRadius_sq]; ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq hr.le]
    rw [h₁, h₂, hn, h, div_div]
    push_cast
    rfl

/-- On the boundary torus the parametrisation of the proofs is the inverse of the official
homeomorphism. -/
theorem cliffordLowerHomeomorph_circleProdExterior_of_norm_eq_one (v : Circle)
    (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    ∃ h : (Surgery.Unknot.circleProdExterior (v, z)).1 ∈ cliffordLower,
      cliffordLowerHomeomorph ⟨_, h⟩ = (v, z) := by
  obtain ⟨h, h₁, h₂⟩ := cliffordLowerHomeomorph_circleProdExterior v z
  refine ⟨h, Prod.ext h₁ (Subtype.ext (h₂.trans ?_))⟩
  rw [hz]
  norm_num

end Published3.Links
