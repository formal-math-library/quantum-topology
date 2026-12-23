/-
The turns round a point of a function given by a coordinate up to a factor.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn

/-!
# Turns round the zeros of a coordinate

Round the centre of a chart a function without zeros does not turn, and the coordinate and its
conjugate, up to such a factor, turn once forwards and once backwards.

## Main results

* `FurtherNotions.SuturedTransfer.winds_chart_of_ne_zero`, `FurtherNotions.SuturedTransfer.winds_chart`,
  `FurtherNotions.SuturedTransfer.winds_chart_conj`: the turns.
-/

open Set Metric Function PoleDegree ComplexConjugate FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {S : Type*} [TopologicalSpace S] {φ : OpenPartialHomeomorph S ℂ} {u : ℂ} {r : ℝ}
  (hr : 0 < r) (hrt : closedBall u r ⊆ φ.target) {h μ : S → ℂ}
  (hμ : ContinuousOn μ (φ.symm '' closedBall u r)) (h0 : ∀ q ∈ φ.symm '' closedBall u r, μ q ≠ 0)

include hr in
/-- The circle lies in the ball. -/
theorem add_mul_rim_mem (θ : ℝ) : u + r * rim θ ∈ closedBall u r := by
  simp [mem_closedBall, dist_eq_norm, norm_rim, abs_of_pos hr]

include hr hrt hμ h0

/-- A function without zeros on a ball of a chart does not turn along its rim. -/
theorem winds_chart_of_ne_zero : Winds (fun θ => μ (φ.symm (u + r * rim θ))) 0 :=
  winds_zero_of_convex (convex_closedBall u r) (μ := μ ∘ φ.symm)
    (hμ.comp (φ.continuousOn_symm.mono hrt) (mapsTo_image _ _))
    (fun z hz => h0 _ (mem_image_of_mem _ hz)) (η := fun θ => u + r * rim θ)
    (by unfold rim; fun_prop) (add_mul_rim_mem hr) fun θ => by
      simp only [rim]
      rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The coordinate, up to a factor without zeros, turns once. -/
theorem winds_chart (hh : ∀ q ∈ φ.symm '' closedBall u r, h q = μ q * (φ q - u)) :
    Winds (fun θ => h (φ.symm (u + r * rim θ))) 1 := by
  convert (winds_chart_of_ne_zero hr hrt hμ h0).mul
    (winds_mul_rim (a := (r : ℂ)) (mod_cast hr.ne')) using 2 with θ
  · rw [hh _ (mem_image_of_mem _ (add_mul_rim_mem hr θ)),
      φ.right_inv (hrt (add_mul_rim_mem hr θ)), add_sub_cancel_left]
  · simp

/-- The conjugate coordinate, up to a factor without zeros, turns once backwards. -/
theorem winds_chart_conj (hh : ∀ q ∈ φ.symm '' closedBall u r, h q = μ q * conj (φ q - u)) :
    Winds (fun θ => h (φ.symm (u + r * rim θ))) (-1) := by
  convert (winds_chart_of_ne_zero hr hrt hμ h0).mul
    (winds_mul_rim (a := (r : ℂ)) (mod_cast hr.ne')).conj using 2 with θ
  · rw [hh _ (mem_image_of_mem _ (add_mul_rim_mem hr θ)),
      φ.right_inv (hrt (add_mul_rim_mem hr θ)), add_sub_cancel_left]
  · simp

end FurtherNotions.SuturedTransfer

end
