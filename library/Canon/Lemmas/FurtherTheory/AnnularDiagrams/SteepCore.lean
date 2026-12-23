/-
A core circle of the thickened annulus with a vertical tangent.
-/
import Canon.Diagram.Projection
import Canon.Knot.AnnularLink
import Canon.Lemmas.Knot.StandardCurves

/-!
# A core circle with a vertical tangent

The knots `FurtherTheory.AnnularDiagrams.steepLink s` run once around the axis of the thickened
annulus, on the cylinder of radius `3/2`.  The first one, `s = 0`, is the horizontal core circle.
The last one, `s = 1`, has a vertical tangent, so that its shadow in the plane has a vanishing
velocity and is no plane diagram; but it is annularly isotopic to the core circle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.AnnularDiagrams

open Diagram

/-- On the cylinder of radius `3/2` the point at the angle `t + s sin t` and the height
`1/2 + s sin t / 4`. -/
def steepCurve (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 * Real.cos (t + s * Real.sin t), 3 / 2 * Real.sin (t + s * Real.sin t),
    1 / 2 + s * Real.sin t / 4]

theorem contDiff_steepCurve (s : ℝ) : ContDiff ℝ ∞ (steepCurve s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [steepCurve] <;> fun_prop

/-- The velocity of the curves. -/
theorem hasDerivAt_steepCurve (s t : ℝ) : HasDerivAt (steepCurve s)
    !₂[-(3 / 2 * Real.sin (t + s * Real.sin t) * (1 + s * Real.cos t)),
      3 / 2 * Real.cos (t + s * Real.sin t) * (1 + s * Real.cos t), s * Real.cos t / 4] t := by
  have h : HasDerivAt (fun u : ℝ => u + s * Real.sin u) (1 + s * Real.cos t) t :=
    (hasDerivAt_id t).add ((Real.hasDerivAt_sin t).const_mul s)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (h.cos.const_mul (3 / 2 : ℝ)).congr_deriv (by simp; ring)
  · exact (h.sin.const_mul (3 / 2 : ℝ)).congr_deriv (by simp; ring)
  · exact ((((Real.hasDerivAt_sin t).const_mul s).div_const 4).const_add (1 / 2 : ℝ)).congr_deriv
      (by simp)

/-- The velocity vanishes nowhere: where the curve does not turn about the axis, it moves along
it. -/
theorem deriv_steepCurve_ne_zero (s t : ℝ) : deriv (steepCurve s) t ≠ 0 := by
  rw [(hasDerivAt_steepCurve s t).deriv]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : s * Real.cos t / 4 = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have h3 : s * Real.cos t = 0 := by linarith
  simp [h3] at h0 h1
  have := Real.sin_sq_add_cos_sq (t + s * Real.sin t)
  rw [h0, h1] at this
  norm_num at this

/-- The knot that runs once around the axis along `steepCurve s`. -/
def steepLink (s : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => steepCurve s)
    (fun _ => contDiff_steepCurve s)
    (fun _ t => by
      have h : t + 2 * Real.pi + s * Real.sin t = t + s * Real.sin t + 2 * Real.pi := by ring
      simp [steepCurve, Real.sin_add_two_pi, h, Real.cos_add_two_pi])
    (fun _ => deriv_steepCurve_ne_zero s)
    (fun i j t u h => by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      have h2 := congrFun (congrArg WithLp.ofLp h) 2
      simp [steepCurve] at h0 h1 h2
      obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1
      refine ⟨Subsingleton.elim i j, k, ?_⟩
      have h3 : s * Real.sin t = s * Real.sin u := by
        rcases h2 with h2 | h2
        · rw [h2]
        · rw [h2, zero_mul, zero_mul]
      linarith)

theorem steepLink_apply (s : ℝ) (i : Fin 1) (t : ℝ) : steepLink s i t = steepCurve s t := rfl

/-- The knots lie in the thickened annulus as long as they do not climb too far. -/
theorem isAnnular_steepLink {s : ℝ} (hs : |s| ≤ 1) : (steepLink s).IsAnnular := by
  intro i t
  have h1 : |s * Real.sin t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hs (abs_nonneg _) (Real.abs_sin_le_one t)
  have h2 := abs_le.1 h1
  have h3 := Real.sin_sq_add_cos_sq (t + s * Real.sin t)
  have h4 : (3 / 2 * Real.cos (t + s * Real.sin t)) ^ 2 +
      (3 / 2 * Real.sin (t + s * Real.sin t)) ^ 2 = 9 / 4 := by
    linear_combination (9 / 4 : ℝ) * h3
  refine ⟨?_, ?_⟩
  · show 1 < (3 / 2 * Real.cos (t + s * Real.sin t)) ^ 2 +
        (3 / 2 * Real.sin (t + s * Real.sin t)) ^ 2 ∧
      (3 / 2 * Real.cos (t + s * Real.sin t)) ^ 2 +
        (3 / 2 * Real.sin (t + s * Real.sin t)) ^ 2 < 4
    rw [h4]
    norm_num
  · show 0 < 1 / 2 + s * Real.sin t / 4 ∧ 1 / 2 + s * Real.sin t / 4 < 1
    constructor <;> linarith [h2.1, h2.2]

/-- The horizontal core circle is annularly isotopic to the one with a vertical tangent. -/
theorem annularIsotopic_steepLink : (steepLink 0).AnnularIsotopic (steepLink 1) := by
  refine ⟨1, fun u => steepLink (Real.sin (Real.pi / 2 * u)), fun i => ?_,
    Knot.Link.ext fun i t => ?_, Knot.Link.ext fun i t => ?_,
    fun u => isAnnular_steepLink (Real.abs_sin_le_one _)⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [steepLink_apply, steepCurve] <;> fun_prop
  · simp [steepLink_apply, Knot.Link.reindex, Knot.Link.sublink]
  · simp [steepLink_apply]

/-- The shadow of the core with a vertical tangent stops for a moment, so it is no plane
diagram. -/
theorem not_isProjectionOf_steepLink (P : PlaneDiagram 1) : ¬ P.IsProjectionOf (steepLink 1) := by
  rintro ⟨h, -⟩
  refine P.deriv_ne_zero' 0 Real.pi ?_
  have h1 : P.toFun 0 = fun t => vertProj (steepCurve 1 t) := funext fun t => h 0 t
  rw [h1]
  have h2 : HasDerivAt (fun t => vertProj (steepCurve 1 t)) 0 Real.pi := by
    have h3 := Knot.hasDerivAt_euclidean_iff.1 (hasDerivAt_steepCurve 1 Real.pi)
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa [vertProj] using h3 0
    · simpa [vertProj] using h3 1
  exact h2.deriv

end FurtherTheory.AnnularDiagrams

end
