/-
The vector field on the 3-sphere of a system of tubes at rest.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSmooth
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeVertex

/-!
# The vector field of curves at rest

The complex structure of a system of tubes carries `∂/∂t` to a vector field on the 3-sphere.  When
the curves stand still, the vector field is tangent to them.

## Main definitions and results

* `TubeSystem.unitVector`: the components of the vector field.
* `TubeSystem.complex_succ_zero`: the complex structure carries `∂/∂t` to the vector field.
* `TubeSystem.eq_smul_unitVector`: vectors tangent to the curves are multiples of the vector field.
-/

open Set SingularInstanton Matrix Metric
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

/-- The components of the vector field of a system of tubes in the left-invariant frame. -/
def unitVector (τ : ι → ℝ) (x : ℍ[ℝ]) : Fin 3 → ℝ := (T.frame τ x)⁻¹.mulVec (T.direction τ x)

variable {T} {τ : ι → ℝ}

/-- The vector field is smooth. -/
theorem smoothOn_unitVector (a : Fin 3) : SmoothOn (fun x => T.unitVector τ x a) (sphere 0 1) := by
  have h0 : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} ⊆ {x | x ≠ 0} := fun x hx h => by
    simp [h] at hx
  have h1 : ContDiff ℝ ∞ fun x : ℍ[ℝ] => (τ, x) := contDiff_const.prodMk contDiff_id
  have h2 (i k : Fin 3) : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => T.frame τ (‖x‖⁻¹ • x) i k)
      {x | x ≠ 0} := by
    have h3 := (T.contDiffOn_frame i k).comp h1.contDiffOn (s := {x : ℍ[ℝ] | x ≠ 0}) fun x hx => hx
    exact h3
  have h3 (k : Fin 3) : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => T.direction τ (‖x‖⁻¹ • x) k)
      {x | x ≠ 0} := by
    have h4 := (T.contDiffOn_direction k).comp h1.contDiffOn (s := {x : ℍ[ℝ] | x ≠ 0})
      fun x hx => hx
    exact h4
  have h4 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => ∑ k, (T.frame τ (‖x‖⁻¹ • x))⁻¹ a k *
      T.direction τ (‖x‖⁻¹ • x) k) {x | x ≠ 0} := ContDiffOn.sum fun k _ =>
    (contDiffOn_inv_apply h2 (fun x _ => (det_frame_pos τ _).ne') a k).mul (h3 k)
  exact h4.mono h0

/-- The vector field has no zeros. -/
theorem unitVector_ne_zero (x : ℍ[ℝ]) : T.unitVector τ x ≠ 0 := fun h => by
  have h1 := congrArg (T.frame τ x).mulVec h
  rw [unitVector, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_frame_pos τ x).ne'),
    one_mulVec, mulVec_zero] at h1
  have h2 := direction_dotProduct (T := T) τ x
  simp [h1] at h2

/-- The complex structure carries `∂/∂t` to the vector field. -/
theorem complex_succ_zero (τ : ι → ℝ) (x : ℍ[ℝ]) (k : Fin 3) :
    T.complex τ x k.succ 0 = T.unitVector τ x k := by
  have h1 : (fun j : Fin 3 => (Pi.single 0 1 : Fin 4 → ℝ) j.succ) = 0 := by
    ext j
    simp
  have h2 := congrFun (frameStructure_mulVec (A := T.frame τ x) (n := T.direction τ x)
    (Pi.single 0 1)) k.succ
  rw [mulVec_single_one, h1, mulVec_zero] at h2
  simpa [complex, unitVector] using h2

/-- **Vectors tangent to a curve at rest** are multiples of the vector field. -/
theorem eq_smul_unitVector {j : κ} (hr : ∀ x, (T.curve j).rate τ x = 0) {x : ℍ[ℝ]}
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) {c : Fin 3 → ℝ}
    (hc : T.zetaForm j τ x (vecCons 0 c) = 0) :
    c = (T.direction τ x ⬝ᵥ (T.frame τ x).mulVec c) • T.unitVector τ x := by
  have hN : ‖T.field τ (T.chart x)‖ ≠ 0 := norm_ne_zero_iff.2 (field_ne_zero τ _)
  obtain ⟨h1, h2⟩ := direction_of_le hr h
  have h3 := (zetaForm_eq h _).symm.trans hc
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp only [cons_val_succ, cons_val_zero, hr, Complex.zero_re, Complex.zero_im, mul_eq_zero, hN,
    false_or] at h4 h5
  have h6 : (T.frame τ x).mulVec c =
      (T.direction τ x ⬝ᵥ (T.frame τ x).mulVec c) • T.direction τ x := by
    rw [h1]
    set l := fderiv ℝ ((T.curve j).equation τ) (Diagram.vertProj (T.chart x))
    ext k
    fin_cases k
    · simp [dotProduct, Fin.sum_univ_three]
      field_simp
      linear_combination (T.frame τ x).mulVec c 0 * h2 -
        l (EuclideanSpace.single 0 1) * h5
    · simp [dotProduct, Fin.sum_univ_three]
      field_simp
      linear_combination (T.frame τ x).mulVec c 1 * h2 -
        l (EuclideanSpace.single 1 1) * h5
    · simpa using h4
  rw [unitVector, ← mulVec_smul, ← h6, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_frame_pos τ x).ne'), one_mulVec]

end FurtherProofs.SingularCube.TubeSystem
