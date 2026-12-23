/-
Lemmas of `SummandTriangle`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleShape
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The triangle of the summand

The lemmas of `FloerAnalysis.OneHandle.Proofs.SummandTriangle`
that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.OneHandle.exists_triangleCoord_eq'`
* `FloerAnalysis.OneHandle.handleMeridian'`
* `FloerAnalysis.OneHandle.mdifferentiableAt_proj'`
* `FloerAnalysis.OneHandle.proj_eq_circle'`
-/

open Set Metric Complex Filter Topology HeegaardFloer HeegaardFloer.ModelDisk

open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

/-- Every point of the standard triangle is the image of a point of the closed disc. -/
theorem exists_triangleCoord_eq' {p q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ p) (h2 : p ≤ 1) :
    ∃ z ∈ closedBall (0 : ℂ) 1, HS.triangleCoord z = (p, q) := by
  set v : ℝ := 2 * q - p with hv
  have hvp : |v| ≤ p := abs_le.2 ⟨by linarith, by linarith⟩
  set k := √((1 - |v|) / (1 + |v|)) with hk
  have hpos : 0 < 1 + |v| := by linarith [abs_nonneg v]
  rcases eq_or_lt_of_le (hvp.trans h2) with h | h
  · refine ⟨(v : ℂ) * I, by simp [h], ?_⟩
    simp only [HS.triangleCoord, HS.discDepth, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    refine Prod.ext ?_ ?_ <;> simp [h] <;> linarith [hvp]
  · have hk0 : 0 < k := Real.sqrt_pos.2 (div_pos (by linarith) hpos)
    have hk2 : k ^ 2 * (1 + |v|) = 1 - |v| := by
      rw [hk, Real.sq_sqrt (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
    set r : ℝ := (2 * p - 1 - |v|) / k with hr
    have hrk : r * k = 2 * p - 1 - |v| := div_mul_cancel₀ _ hk0.ne'
    have habs : |r * k| ≤ 1 - |v| := by
      rw [hrk, abs_le]
      constructor <;> linarith
    have hn : r ^ 2 + v ^ 2 ≤ 1 := by
      have h3 : (r * k) ^ 2 ≤ (1 - |v|) ^ 2 := sq_le_sq.2 (habs.trans (le_abs_self _))
      have h4 : r ^ 2 * (1 - |v|) ≤ (1 + |v|) * (1 - |v|) * (1 - |v|) := by
        nlinarith
      have h5 := le_of_mul_le_mul_right h4 (by linarith)
      nlinarith [sq_abs v]
    refine ⟨(r : ℂ) + (v : ℂ) * I, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simpa [sq] using hn
    · simp only [HS.triangleCoord, HS.discDepth, add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
      rw [← hk, hrk]
      exact Prod.ext (by ring) (by rw [hv]; ring)

/-- The meridian over the angle `π / 2`. -/
def handleMeridian' (t : Circle) : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) t

open AngleTorus

/-- A point of the plane over one of the three circles, with the parameter of that circle. -/
theorem proj_eq_circle' (w : ℂ) :
    (w.im = 0 → torusLower (Circle.exp w.re) = proj w) ∧
      (w.im = lensHeight w.re → handleUpper (Circle.exp w.re) = proj w) ∧
      (w.re = π / 2 → handleMeridian' (Circle.exp w.im) = proj w) := by
  refine ⟨fun h => Prod.ext rfl ?_, fun h => by rw [handleUpper_exp, ← h, Complex.re_add_im],
    fun h => Prod.ext ?_ rfl⟩
  · show (1 : Circle) = Circle.exp w.im
    rw [h, Circle.exp_zero]
  · show Circle.exp (π / 2) = Circle.exp w.re
    rw [h]

/-- The projection of the plane is holomorphic. -/
theorem mdifferentiableAt_proj' (w : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) proj w := by
  obtain ⟨k, hk⟩ := eventually_chartAt_proj (proj w) w (mem_chart_source ℂ _)
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_proj.continuousAt, DifferentiableAt.differentiableWithinAt ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  exact (differentiableAt_id.add_const k).congr_of_eventuallyEq hk

end FloerAnalysis.OneHandle
