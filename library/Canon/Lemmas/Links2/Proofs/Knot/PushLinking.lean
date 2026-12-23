import Canon.Lemmas.Topology.FramedKnotLinking
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The linking of a knot with its push-off

The proofs about framed knots integrate the integrand of Gauss for curves in `ℝ × ℝ × ℝ`, without
the factor `1 / 4π`. `ParametrizedKnot.pushLinking` is this integral for a knot and the curve that
a field along the knot pushes off it. Up to the factor it is the Gauss linking integral
`Published3.gaussLinkingIntegral`.

## Main results

* `Published2.Links.GaussIntegral.gaussLinking_eq`: the two integrals, for all pairs of curves.
* `Published2.Links.GaussIntegral.pushLinking_eq`: the same for a knot and its push-off.
-/

open Real
open Published3 (gaussLinkingDensity gaussLinkingIntegral)

namespace Published2.Links.GaussIntegral

/-- The velocity of a curve in coordinates consists of the coordinates of its velocity. This holds
for every curve, differentiable or not. -/
theorem deriv_coords (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (fun t => ParametrizedKnot.coords (γ t)) s = ParametrizedKnot.coords (deriv γ s) := by
  let e := ContinuousLinearEquiv.ofBijective ParametrizedKnot.coords
    (LinearMap.ker_eq_bot.2 ParametrizedKnot.coords_injective)
    (LinearMap.range_eq_top.2 fun p => ⟨!₂[p.1, p.2.1, p.2.2], rfl⟩)
  have := e.comp_fderiv (f := γ) (x := s)
  exact congrArg (fun L => L 1) this

/-- For all pairs of curves in Euclidean 3-space the integral of the proofs over the unit square,
taken for the curves in coordinates, is `4π` times the Gauss linking integral. -/
theorem gaussLinking_eq (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    GaussLinking.gaussLinking 1 (fun t => ParametrizedKnot.coords (γ t))
      (fun t => ParametrizedKnot.coords (δ t)) = 4 * π * gaussLinkingIntegral γ δ := by
  have key (a b d : EuclideanSpace ℝ (Fin 3)) :
      GaussLinking.gaussIntegrand (ParametrizedKnot.coords a) (ParametrizedKnot.coords b)
        (ParametrizedKnot.coords d) = (Matrix.of ![d.ofLp, a.ofLp, b.ofLp]).det / ‖d‖ ^ 3 := by
    rw [GaussLinking.gaussIntegrand, EuclideanSpace.norm_eq, Matrix.det_fin_three]
    congr 1
    · simp only [GaussLinking.det3, ParametrizedKnot.coords_apply, Matrix.of_apply,
        Matrix.cons_val]
      ring
    · simp only [GaussLinking.dot3, ParametrizedKnot.coords_apply, Fin.sum_univ_three,
        Real.norm_eq_abs, pow_two, abs_mul_abs_self]
  rw [gaussLinkingIntegral, mul_div_cancel₀ _ (by positivity)]
  simp only [GaussLinking.gaussLinking, deriv_coords, gaussLinkingDensity, ← map_sub, key]

/-- For every knot, every field along the circle and every distance `ε`, the integral
`ParametrizedKnot.pushLinking` is `4π` times the Gauss linking integral of the knot and the curve
that `ε` times the field pushes off it. Both are run once over the unit interval. -/
theorem pushLinking_eq (K : ParametrizedKnot) (f : Circle → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    K.pushLinking f ε = 4 * π * gaussLinkingIntegral (fun t => K.toFun (Circle.exp (2 * π * t)))
      fun t => K.toFun (Circle.exp (2 * π * t)) + ε • f (Circle.exp (2 * π * t)) := by
  rw [← gaussLinking_eq]
  simp only [map_add, map_smul]
  rfl

end Published2.Links.GaussIntegral
