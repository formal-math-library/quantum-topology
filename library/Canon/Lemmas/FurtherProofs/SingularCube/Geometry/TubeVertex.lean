/-
The structures of a system of tubes when the curves stand still.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeStructure

/-!
# Systems of tubes at rest

When the curves of a system of tubes stand still, its metric is the product of the time and a metric
of the 3-sphere.

## Main definitions and results

* `TubeSystem.spaceMetric`: the metric of the 3-sphere.
* `TubeSystem.metric_eq_productGram`: the metric is a product.
-/

open SingularInstanton Matrix
open scoped Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

/-- The metric of a system of tubes on the 3-sphere, at given times. -/
def spaceMetric (τ : ι → ℝ) : Gram := fun x => (T.metric τ x).submatrix Fin.succ Fin.succ

variable {T}

omit [Fintype κ] in
/-- The complex equation of a curve at rest does not change with the time. -/
theorem zetaForm_time {τ : ι → ℝ} {j : κ} (hr : ∀ x, (T.curve j).rate τ x = 0) (x : ℍ[ℝ]) :
    T.zetaForm j τ x (Pi.single 0 1) = 0 := by
  have e : (fun k : Fin 3 => (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) k.succ) = 0 := by
    ext k
    simp
  have h0 : Diagram.vertProj 0 = 0 := map_zero Diagram.vertProjL
  rw [zetaForm, PlaneCurve.zetaDeriv, e, mulVec_zero, hr, WithLp.toLp_zero, h0, map_zero, map_zero]
  refine Complex.ext ?_ ?_ <;> simp

/-- **The metric of curves at rest** is a product with the time. -/
theorem metric_eq_productGram {τ : ι → ℝ} (hr : ∀ j x, (T.curve j).rate τ x = 0) (x : ℍ[ℝ]) :
    T.metric τ x = productGram (T.spaceMetric τ x) := by
  have h1 (μ ν : Fin 4) : T.metric τ x μ ν = productGram ((T.frame τ x)ᵀ * T.frame τ x) μ ν +
      ∑ j, T.weight 8 j τ (T.chart x) * T.coneGram j τ x μ ν := by
    simp only [metric, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 (j : κ) (μ : Fin 4) : T.coneGram j τ x μ 0 = 0 ∧ T.coneGram j τ x 0 μ = 0 := by
    simp [coneGram, zetaForm_time (hr j)]
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  · rw [h1]
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · rw [h1]
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · rw [h1]
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · rfl

/-- Near a curve at rest the direction of the vector field in the frame. -/
theorem direction_of_le {τ : ι → ℝ} {j : κ} (hr : ∀ x, (T.curve j).rate τ x = 0) {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) :
    let l := fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (T.chart x))
    T.direction τ x = ![l (EuclideanSpace.single 1 1) / ‖T.field τ (T.chart x)‖,
        -l (EuclideanSpace.single 0 1) / ‖T.field τ (T.chart x)‖, 0] ∧
      ‖T.field τ (T.chart x)‖ ^ 2 =
        l (EuclideanSpace.single 0 1) ^ 2 + l (EuclideanSpace.single 1 1) ^ 2 := by
  intro l
  constructor
  · ext k
    rw [direction, field_of_le h]
    fin_cases k <;> simp [PlaneCurve.velocity, hr, l]
  · rw [EuclideanSpace.real_norm_sq_eq, field_of_le h, Fin.sum_univ_three]
    simp [PlaneCurve.velocity, hr, l]
    ring

end FurtherProofs.SingularCube.TubeSystem
