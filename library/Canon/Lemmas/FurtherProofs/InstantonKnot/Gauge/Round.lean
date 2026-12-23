/-
Round spheres, and manifolds with positive curvature on self-dual two-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm

/-!
# Round and positively curved manifolds

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsRound`: the curvature of a round sphere.
* `FurtherProofs.InstantonKnot.MetricFrame.IsPositivelyCurved`: manifolds of dimension four whose
  curvature is not negative on self-dual two-forms.
-/

open scoped Quaternion RealInnerProductSpace Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The curvature is that of the round sphere of radius one. -/
def IsRound {n : ℕ} (T : MetricFrame I M n) : Prop :=
  ∀ (i j : Fin n) (x : M) (a : PiLp 2 fun _ : Fin n => ℝ) (m : Fin n),
    (MetricBundle.trivial T ℝ).forms.curvatureMap i j x a m =
      (if m = i then a j else 0) - if m = j then a i else 0

/-- The curvature of the manifold is not negative on self-dual two-forms: this is its term in the
formula of Weitzenböck for the adjoint of the operator `(d*, d⁺)`. -/
def IsPositivelyCurved [BoundarylessManifold I M] (T : MetricFrame I M 4) : Prop :=
  ∀ (x : M) (w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]),
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        ((MetricBundle.trivial T ℍ[ℝ]).values.curvatureMap j i x w)⟫ ≤ 0

end FurtherProofs.InstantonKnot.MetricFrame
