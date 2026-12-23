/-
Model curves and small facts for testing isotopies between knots given as subsets.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Translate

/-!
# Model curves for isotopies between knots

Facts on parametrized knots that are used to test notions of isotopy between knots: a knot is
not constant, the round circles about the origin are knots, and the heights of the lifted plane
circles.

## Main results

* `Knot.Link.apply_zero_ne_apply_one`: a knot is not a constant curve.
* `Knot.exists_link_smul_unknotCurve`: the circle of radius `|r|` about the origin, `r ≠ 0`, is a
  knot.
* `Knot.unknotCurve_add_smul_apply_two`: the plane circle lifted by `c` lies at the height `c`.
* `Knot.contMDiffOn_prod_of_contDiff`: a smooth map of the plane to a normed space is smooth on
  every subset of the plane, for the product structure of the plane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The curve of a knot is not constant: the parameters `0` and `1` have different images. -/
theorem apply_zero_ne_apply_one (L : Link I M 1) : L 0 0 ≠ L 0 1 := by
  intro h
  obtain ⟨-, k, hk⟩ := L.injective h
  have hpi := Real.two_le_pi
  rcases le_or_gt 0 k with h0 | h0
  · have h1 : (0 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith

end Link

/-- A map of the plane of two real parameters to a normed space that is smooth in the usual sense
is smooth on every subset of the plane, the plane carrying its product structure. -/
theorem contMDiffOn_prod_of_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) (s : Set (ℝ × ℝ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ f s :=
  (Link.contMDiff_prod_iff_contDiff.2 hf).contMDiffOn

/-- The circle of radius `|r|` about the origin in the plane `z = 0`, with `r ≠ 0`, is a knot:
the curve `x ↦ r • (cos x, sin x, 0)` is the component of a parametrized knot. -/
theorem exists_link_smul_unknotCurve {r : ℝ} (hr : r ≠ 0) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L 0 = fun x => r • unknotCurve x := by
  have hinj : Function.Injective
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
    intro v w hvw
    have h : r • v = r • w := hvw
    exact smul_right_injective _ hr h
  refine ⟨unknot.mapAffine (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) hinj 0,
    funext fun x => ?_⟩
  show r • unknotCurve x + 0 = r • unknotCurve x
  rw [add_zero]

/-- The third coordinate of a point of the plane circle lifted by `c` along the third axis is
`c`. -/
theorem unknotCurve_add_smul_apply_two (x c : ℝ) :
    (unknotCurve x + c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) 2 = c := by
  simp [unknotCurve]

/-- The first coordinate of the point of the plane circle with parameter `0` is `1`. -/
theorem unknotCurve_zero_apply_zero : unknotCurve 0 0 = 1 := by
  simp [unknotCurve]

end Knot
