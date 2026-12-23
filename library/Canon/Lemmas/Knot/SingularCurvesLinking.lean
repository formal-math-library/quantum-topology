/-
Gauss linking integrals of the pairs of circles of `Canon.Lemmas.Knot.SingularCurves`.
-/
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.GaussLinking

/-!
# Linking of a circle pushed through another circle

The pair of circles `Knot.crossingFamily u` is the Hopf link at `u = -1`, with Gauss linking
integral `-4π`, and a pair of unlinked circles at `u = 1`, with Gauss linking integral `0`.
The file also writes the curves of `Canon.Lemmas.Knot.SingularCurves` out in coordinates
(`Knot.kissingCurve_apply`, `Knot.crossingFamily_apply`) and the Gauss linking integral of two
differentiable curves as the double integral of a determinant
(`Knot.linkingIntegral_eq_integral_det`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The plane unit circle and the unit circle of the plane `y = 0` centred at `(3, 0, 0)` have
Gauss linking integral `0`: rotating the second one into the plane `z = 0` keeps the two circles
disjoint, and coplanar circles have integral `0`. -/
theorem linkingIntegral_xyCircle_xzCircle_three :
    linkingIntegral (xyCircle 0) (xzCircle 3) = 0 := by
  have h := linkingIntegral_eq_of_contDiff_family (g₁ := fun a => splitFamily a 0)
    (g₂ := fun a => splitFamily a 1)
    ((contDiff_splitFamily_uncurry 0).of_le ENat.LEInfty.out)
    ((contDiff_splitFamily_uncurry 1).of_le ENat.LEInfty.out)
    (fun a => periodic_splitFamily a 0) (fun a => periodic_splitFamily a 1)
    (fun a s t h => by simpa using (splitFamily_injective h).1) 0 (Real.pi / 2)
  have e0 : splitFamily 0 1 = xzCircle 3 := funext splitFamily_zero_right
  have e1 : splitFamily (Real.pi / 2) 1 = xyCircle 3 := by
    funext t
    rw [splitFamily_pi_div_two]
    simp [unlinkCurve, xyCircle]
  have e2 : ∀ a, splitFamily a 0 = xyCircle 0 := fun a => rfl
  simp only [e0, e1, e2] at h
  rw [h]
  exact linkingIntegral_xyCircle 0 3

/-- The pair of circles at `u = 1` has Gauss linking integral `0`. -/
theorem linkingIntegral_crossingFamily_one :
    linkingIntegral (crossingFamily 1 0) (crossingFamily 1 1) = 0 := by
  rw [crossingFamily_zero_apply, crossingFamily_one_apply, crossingCentre_one]
  exact linkingIntegral_xyCircle_xzCircle_three

/-- The pair of circles at `u = -1`, the Hopf link, has negative Gauss linking integral. -/
theorem linkingIntegral_crossingFamily_neg_one :
    linkingIntegral (crossingFamily (-1) 0) (crossingFamily (-1) 1) < 0 := by
  rw [crossingFamily_neg_one]
  exact linkingIntegral_hopfCurve_zero_one

/-! ### The curves and the integral in coordinates -/

/-- The two touching circles in coordinates. -/
theorem kissingCurve_apply (i : Fin 2) (t : ℝ) :
    kissingCurve i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + Real.cos t, Real.sin t, 0] := by
  simp [kissingCurve, xyCircle]

/-- The pair of circles with parameter `u` in coordinates. -/
theorem crossingFamily_apply (u : ℝ) (i : Fin 2) (t : ℝ) :
    crossingFamily u i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + 2 * u / (1 + u ^ 2) + Real.cos t, 0, Real.sin t] := by
  simp [crossingFamily, xyCircle, xzCircle, crossingCentre]

/-- At `u = 0` the second circle is centred at `(2, 0, 0)`. -/
theorem crossingFamily_at_zero (i : Fin 2) (t : ℝ) :
    crossingFamily 0 i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[2 + Real.cos t, 0, Real.sin t] := by
  simp [crossingFamily, xyCircle, xzCircle, crossingCentre]

/-- At `u = 1` the second circle is centred at `(3, 0, 0)`. -/
theorem crossingFamily_at_one (i : Fin 2) (t : ℝ) :
    crossingFamily 1 i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[3 + Real.cos t, 0, Real.sin t] := by
  simp [crossingFamily, xyCircle, xzCircle, crossingCentre]
  norm_num

/-- At the corners `u = ± 1` the second circle is centred at `(3, 0, 0)` and at `(1, 0, 0)`. -/
theorem crossingFamily_at_corner (b : Bool) (i : Fin 2) (t : ℝ) :
    crossingFamily (if b then 1 else -1) i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
      else !₂[(if b then 3 else 1) + Real.cos t, 0, Real.sin t] := by
  cases b <;> simp [crossingFamily, xyCircle, xzCircle, crossingCentre] <;> norm_num

/-- The pair of circles at `u = -1`, the Hopf link, has Gauss linking integral `-4π`. -/
theorem linkingIntegral_crossingFamily_neg_one_eq :
    linkingIntegral (crossingFamily (-1) 0) (crossingFamily (-1) 1) = -(4 * Real.pi) := by
  rw [crossingFamily_neg_one]
  exact linkingIntegral_hopfCurve (by decide)

/-- The Euclidean norm of a vector of `ℝ³` in coordinates. -/
theorem sqrt_dot3_coords3 (d : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (GaussLinking.dot3 (coords3 d) (coords3 d)) = ‖d‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp only [GaussLinking.dot3, coords3_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- The Gauss linking integral of two differentiable curves, written out: the integral over
`[0, 2π]²` of `det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³`. -/
theorem linkingIntegral_eq_integral_det {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : Differentiable ℝ c₁) (h₂ : Differentiable ℝ c₂) :
    linkingIntegral c₁ c₂ = ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
      Matrix.det !![deriv c₁ s 0, deriv c₁ s 1, deriv c₁ s 2;
        deriv c₂ t 0, deriv c₂ t 1, deriv c₂ t 2;
        (c₁ s - c₂ t) 0, (c₁ s - c₂ t) 1, (c₁ s - c₂ t) 2] / ‖c₁ s - c₂ t‖ ^ 3 := by
  unfold linkingIntegral GaussLinking.gaussLinking
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  have e1 : deriv (fun s => coords3 (c₁ s)) s = coords3 (deriv c₁ s) :=
    (coords3.hasFDerivAt.comp_hasDerivAt s (h₁ s).hasDerivAt).deriv
  have e2 : deriv (fun t => coords3 (c₂ t)) t = coords3 (deriv c₂ t) :=
    (coords3.hasFDerivAt.comp_hasDerivAt t (h₂ t).hasDerivAt).deriv
  simp only [e1, e2, ← map_sub, GaussLinking.gaussIntegrand, sqrt_dot3_coords3]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [GaussLinking.det3, coords3_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Knot
