/-
The Gauss linking integral of two curves of Euclidean 3-space, written out as a double integral.
-/
import Canon.Lemmas.Analysis.GaussLinking.Covering
import Canon.Lemmas.Knot.GaussLinking

/-!
# The formula of Gauss written out

For two maps `A B : ℝ → EuclideanSpace ℝ (Fin 3)`, with no hypothesis of differentiability, the
Gauss linking integral `Knot.linkingIntegral A B` is the integral over `[0, 2π]²` of
`det (A(s) - B(t), A'(s), B'(t)) / |A(s) - B(t)|³` (`Knot.integral_det_eq_linkingIntegral`).
The file also gives this double integral for the two circles of the Hopf link
(`Knot.integral_det_hopfCurve`, `Knot.integral_det_eq_of_eq_hopfCurve`), and the Gauss linking
integral when the second curve is run through `k` times
(`Knot.linkingIntegral_comp_int_mul_right`).
-/

noncomputable section

namespace Knot

/-- The coordinates of the velocity of a curve are the velocity of its coordinates, also where the
curve is not differentiable: both are then zero. -/
theorem deriv_coords3_comp_eq (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s => coords3 (c s)) t = coords3 (deriv c t) := by
  by_cases h : DifferentiableAt ℝ c t
  · exact (coords3.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
  · have h' : ¬ DifferentiableAt ℝ (fun s => coords3 (c s)) t := by
      intro hc
      refine h (differentiableAt_euclidean.2 fun i => ?_)
      fin_cases i
      · exact hc.fst
      · exact hc.snd.fst
      · exact hc.snd.snd
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', map_zero]

/-- The Euclidean length of a vector of `ℝ³` in the coordinates `Knot.coords3`. -/
theorem sqrt_dot3_coords3_eq_norm (d : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (GaussLinking.dot3 (coords3 d) (coords3 d)) = ‖d‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp only [GaussLinking.dot3, coords3_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- **The formula of Gauss written out.**  The Gauss linking integral of two maps `A`, `B` from
`ℝ` to `ℝ³` is the integral over `[0, 2π]²` of the determinant of the vector `A(s) - B(t)` and the
two velocities `A'(s)`, `B'(t)`, divided by the cube of the length of that vector. -/
theorem integral_det_eq_linkingIntegral (A B : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
      Matrix.det (Matrix.of ![⇑(A s - B t), ⇑(deriv A s), ⇑(deriv B t)]) / ‖A s - B t‖ ^ 3) =
      linkingIntegral A B := by
  unfold linkingIntegral GaussLinking.gaussLinking
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  simp only [deriv_coords3_comp_eq, ← map_sub, GaussLinking.gaussIntegrand,
    sqrt_dot3_coords3_eq_norm]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [GaussLinking.det3, coords3_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The double integral of Gauss for the circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)` of the Hopf link is `-4π`. -/
theorem integral_det_hopfCurve :
    (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
      Matrix.det (Matrix.of ![⇑(hopfCurve 0 s - hopfCurve 1 t), ⇑(deriv (hopfCurve 0) s),
        ⇑(deriv (hopfCurve 1) t)]) / ‖hopfCurve 0 s - hopfCurve 1 t‖ ^ 3) = -(4 * Real.pi) := by
  rw [integral_det_eq_linkingIntegral, linkingIntegral_hopfCurve (by decide)]

/-- The double integral of Gauss for two maps that are the circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)` is `-4π`. -/
theorem integral_det_eq_of_eq_hopfCurve {A B : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ t, A t = !₂[Real.cos t, Real.sin t, 0])
    (hB : ∀ t, B t = !₂[1 + Real.cos t, 0, Real.sin t]) :
    (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
      Matrix.det (Matrix.of ![⇑(A s - B t), ⇑(deriv A s), ⇑(deriv B t)]) / ‖A s - B t‖ ^ 3) =
      -(4 * Real.pi) := by
  have hA' : A = hopfCurve 0 := by
    funext t
    simp [hA, hopfCurve]
  have hB' : B = hopfCurve 1 := by
    funext t
    simp [hB, hopfCurve]
  rw [hA', hB']
  exact integral_det_hopfCurve

/-- Running the second of two disjoint continuously differentiable curves `k` times, the second
being closed of period `2π`, multiplies the Gauss linking integral by `k`. -/
theorem linkingIntegral_comp_int_mul_right {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (hp : Function.Periodic c₂ (2 * Real.pi))
    (hne : ∀ s t, c₁ s ≠ c₂ t) (k : ℤ) :
    linkingIntegral c₁ (fun t => c₂ (k * t)) = k * linkingIntegral c₁ c₂ :=
  GaussLinking.gaussLinking_comp_int_mul_right (coords3.contDiff.comp h₁)
    (coords3.contDiff.comp h₂) (fun t => congrArg coords3 (hp t))
    (fun s t h => hne s t (coords3_injective h)) k

end Knot
