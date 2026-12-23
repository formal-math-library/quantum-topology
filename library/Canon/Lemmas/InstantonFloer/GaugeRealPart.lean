/-
Gauge transformations keep the real part of a connection form.
-/
import Canon.InstantonFloer.Frame
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The real part of a transformed connection form

On the sphere a gauge transformation with unit values changes a form by terms with real part
zero, so paths of forms can be told apart by their real parts.
-/

open scoped Quaternion
open Metric

namespace SingularInstanton

/-- A gauge transformation with unit values keeps the real part of the components. -/
theorem re_gaugeTransform {g : ℍ[ℝ] → ℍ[ℝ]} (hg : ∀ y ∈ sphere (0 : ℍ[ℝ]) 1, ‖g y‖ = 1)
    (A : Form) (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (gaugeTransform g A a x).re = (A a x).re := by
  have hgx : ‖g x‖ = 1 := hg x (mem_sphere_zero_iff_norm.2 hx)
  have hinv : (g x)⁻¹ = star (g x) := inv_eq_of_mul_eq_one_right (mul_star_of_norm_eq_one hgx)
  set c := fun s : ℝ => g (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
  have hc : ∀ s, ‖c s‖ = 1 := fun s =>
    hg _ (mem_sphere_zero_iff_norm.2 ((norm_frameCurve a x s).trans hx))
  have h0 : c 0 = g x := by simp [c]
  have hd : (star (g x) * deriv c 0).re = 0 := by
    by_cases h : DifferentiableAt ℝ c 0
    · have h1 := h.hasDerivAt.norm_sq
      have h2 : HasDerivAt (fun s => ‖c s‖ ^ 2) 0 (0 : ℝ) := by
        simpa [hc] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      have h3 := h1.unique h2
      rw [h0, inner_eq_components] at h3
      simp [Quaternion.re_mul]
      linarith
    · simp [deriv_zero_of_not_differentiableAt h]
  have hconj : ((g x)⁻¹ * A a x * g x).re = (A a x).re := by
    have e : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by
      simp [Quaternion.re_mul]; ring
    rw [e, ← mul_assoc, hinv, mul_star_of_norm_eq_one hgx, one_mul]
  rw [gaugeTransform, Quaternion.re_add, hconj, hinv]
  show _ + (star (g x) * deriv c 0).re = _
  rw [hd, add_zero]

end SingularInstanton
