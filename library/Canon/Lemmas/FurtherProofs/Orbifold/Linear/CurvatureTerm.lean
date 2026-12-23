/-
The curvature terms in the formula of Weitzenböck over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Kato

/-!
# The curvature term in the formula of Weitzenböck over orbifolds

A bound of the curvature term bounds the derivatives of the sections with compact support by their
images under an operator of Dirac type.  For the adjoint of the operator `(d*, d⁺)` with values in a
bundle the curvature term is bounded by the self-dual part of the curvature of the bundle and by the
curvature of the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.sum_inner_values_le`: a bound of the curvature term on the
  values of the deformation operator.
* `FurtherProofs.Orbifold.IsParallelSymbol.integral_norm_gradient_sq_le`: the inequality of
  Weitzenböck.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (valueSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]

/-- **The curvature term on the values of the deformation operator** is bounded by the self-dual
part of the curvature of the bundle and by the curvature of the orbifold. -/
theorem MetricBundle.sum_inner_values_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T : MetricFrame I M 4} (F : MetricBundle T V) {x : M} {R : ℝ}
    (hR : ∀ i j, ‖(trivial T V).values.curvatureMap i j x‖ ≤ R) (w : PiLp 2 fun _ : Fin 4 => V) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (F.values.curvatureMap j i x w)⟫ ≤
    (2 * ∑ m : Fin 3, ‖PropertyP.selfDual (F.curvatureMap · · x) m‖ + 16 * R) * ‖w‖ ^ 2 :=
  F.cover.sum_inner_values_le hR w

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The inequality of Weitzenböck** for sections with compact support, with a bound of the
curvature term by a function. -/
theorem IsParallelSymbol.integral_norm_gradient_sq_le {n : ℕ} {T : MetricFrame I M n}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
    (h : IsParallelSymbol F F' γ) (hγ : PropertyP.IsDiracSymbol γ) {u : M → V} (hu : F.IsSmooth u)
    (hK : HasCompactSupport u) {c : M → ℝ} (hc : Continuous c)
    (hcu : ∀ x, ∑ j, ∑ i, ⟪γ j (u x), γ i (F.curvatureMap j i x (u x))⟫ ≤ 2 * c x * ‖u x‖ ^ 2) :
    ∫ x, ‖F.gradient u x‖ ^ 2 ∂T.volume ≤
      ∫ x, ‖∑ i, γ i (F.deriv i u x)‖ ^ 2 ∂T.volume + ∫ x, c x * ‖u x‖ ^ 2 ∂T.volume := by
  have hi {f : M → ℝ} (hf : Continuous f) (h0 : ∀ x, u x = 0 → f x = 0) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (hK.mono fun x hx h => hx (h0 x h))
  have h1 := h.integral_norm_sq hγ hu hK
  have h2 := MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_gradient hu)
  have h3 := (((isParallelSymbol_iff.1 h.adjoint).comp (isParallelSymbol_iff.1 h).forms).isSmooth
    (h2.sub (F.isParallel_swapForm.isSmooth h2))).neg
  have h4 : F.IsSmooth fun x => ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x)) := by
    refine (congrArg F.IsSmooth (funext fun x => ?_)).mp h3
    simp [MetricBundle.extDeriv]
  have h5 := integral_mono (hi (hu.contMDiff_inner h4).continuous fun x h => by simp [h])
    ((hi (hc.mul hu.contMDiff_norm_sq.continuous) fun x h => by simp [h]).const_mul 2)
    fun x => by
    simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right,
      F.extDeriv_gradient (hu.isSmoothAt x)]
    exact (hcu x).trans_eq (mul_assoc _ _ _)
  simp only [integral_const_mul, Pi.mul_apply] at h5
  linarith

end FurtherProofs.Orbifold
