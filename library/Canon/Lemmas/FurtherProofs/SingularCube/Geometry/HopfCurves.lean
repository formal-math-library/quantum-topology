/-
The two circles of the Hopf link of a ball in space as curves over the plane.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSystem

/-!
# The Hopf link of a ball in space

In the unit ball lie a horizontal and a vertical circle.  After a turn both of them are graphs over
the plane, so that they are moving curves that do not move.

## Main definitions and results

* `hopfTurn`, `hopfChart a`: the turned unit ball around the point `a`, in space and in the
  3-sphere.
* `hopfCurve a`: its two circles.
* `zeta_hopfCurve_eq_zero_iff`: the zeros of their equations.
-/

open SingularInstanton
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- A linear map of space that turns the two circles of the Hopf link of the unit ball to graphs
over the plane. -/
def hopfTurn (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 - p 2, p 1 + p 2]

/-- The turned unit ball around the point `a`, in the 3-sphere. -/
def hopfChart (a p : EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv (a + hopfTurn p)

/-- The two circles of the Hopf link of this ball, as curves over the plane that do not move. -/
def hopfCurve {ι : Type*} (a : EuclideanSpace ℝ (Fin 3)) (b : Bool) : PlaneCurve ι where
  equation _ x := 1 / 16 - (x 0 - a 0 - if b then 1 / 4 else 0) ^ 2 - (x 1 - a 1) ^ 2
  rate _ _ := 0
  height x := a 2 + (if b then -1 else 1) * (x 1 - a 1)

/-- A point of a circle with the radius `1 / 4`. -/
private theorem exists_angle {u v : ℝ} (h : 1 / 16 - u ^ 2 - v ^ 2 = 0) :
    ∃ θ : ℝ, u = Real.cos θ / 4 ∧ v = Real.sin θ / 4 := by
  have h1 : ‖(⟨4 * u, 4 * v⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    linarith
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
  have h2 := congrArg Complex.re hθ
  have h3 := congrArg Complex.im hθ
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h2 h3
  exact ⟨θ, by linarith, by linarith⟩

/-- **The zeros of the equations** are the points of the circles. -/
theorem zeta_hopfCurve_eq_zero_iff {ι : Type*} (a : EuclideanSpace ℝ (Fin 3)) (b : Bool)
    (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : (hopfCurve a b).zeta τ p = 0 ↔ ∃ θ : ℝ,
      p = a + hopfTurn (if b then ballDisk (Complex.exp (θ * Complex.I)) else ballCircle θ) := by
  have h0 : (hopfCurve a b).zeta τ p = 0 ↔
      p 2 - (a 2 + (if b then -1 else 1) * (p 1 - a 1)) = 0 ∧
        1 / 16 - (p 0 - a 0 - if b then 1 / 4 else 0) ^ 2 - (p 1 - a 1) ^ 2 = 0 := by
    rw [Complex.ext_iff]
    simp only [PlaneCurve.zeta, hopfCurve, Complex.zero_re, Complex.zero_im, neg_eq_zero]
    rfl
  rw [h0]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, h3, h4⟩ := exists_angle h2
    refine ⟨θ, ?_⟩
    ext k
    cases b <;> fin_cases k <;>
      simp [hopfTurn, ballCircle, ballDisk, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] at h1 h3 h4 ⊢ <;> linarith
  · rintro ⟨θ, rfl⟩
    cases b <;>
      simp [hopfTurn, ballCircle, ballDisk, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] <;> linear_combination -Real.sin_sq_add_cos_sq θ / 16

end FurtherProofs.SingularCube
