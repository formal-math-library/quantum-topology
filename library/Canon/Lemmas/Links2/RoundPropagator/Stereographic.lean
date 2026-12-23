import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Stereographic coordinates on the three-sphere

The stereographic projection from `(0, 0, 0, 1)` in explicit coordinates, and its inverse.
-/

noncomputable section

namespace Published2.RoundPropagator

open scoped Manifold ContDiff RealInnerProductSpace

/-- The coordinates of the stereographic projection from `(0, 0, 0, 1)`. -/
def coordinates (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  (1 - x.1 3)⁻¹ • !₂[x.1 0, x.1 1, x.1 2]

/-- The point of `ℝ⁴` with given stereographic coordinates. -/
def lift (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (‖x‖ ^ 2 + 1)⁻¹ • !₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1]

theorem lift_mem (x : EuclideanSpace ℝ (Fin 3)) :
    lift x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have h1 : ‖!₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1]‖ ^ 2 = (‖x‖ ^ 2 + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    rw [h]
    ring
  have h2 : ‖!₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1]‖ = ‖x‖ ^ 2 + 1 :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  rw [mem_sphere_zero_iff_norm, lift, norm_smul, h2, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- The point of the sphere with given stereographic coordinates. -/
def point : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict lift _ lift_mem

theorem coordinates_point (x : EuclideanSpace ℝ (Fin 3)) : coordinates (point x) = x := by
  have h : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [coordinates, point, lift] <;> field_simp <;> ring

theorem contMDiff_point : ContMDiff (𝓡 3) (𝓡 3) ∞ point := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ContMDiff.codRestrict_sphere (ContDiff.contMDiff ?_) lift_mem
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ ^ 2 + 1)⁻¹ :=
    ((contDiff_norm_sq ℝ).add contDiff_const).inv fun x => by positivity
  refine h.smul (contDiff_euclidean.mpr fun i => ?_)
  fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val]
  · fun_prop
  · fun_prop
  · fun_prop
  · exact (contDiff_norm_sq ℝ).sub contDiff_const

theorem mdifferentiableAt_coordinates {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x.1 3 ≠ 1) : MDifferentiableAt (𝓡 3) (𝓡 3) coordinates x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => (1 - y 3)⁻¹ • !₂[y 0, y 1, y 2])
      x.1 := by
    have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 3) x.1 := by fun_prop
    refine ContDiffAt.smul (h1.inv (sub_ne_zero.mpr hx.symm))
      (contDiffAt_euclidean.mpr fun i => ?_)
    fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  exact (h.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt).mdifferentiableAt (by simp)

end Published2.RoundPropagator

end
