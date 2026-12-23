/-
A non-degenerate critical connection has no parallel sections.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Non-degenerate connections have no parallel sections

A pair with vanishing form part has the image `(0, -d_B γ)` under the extended Hessian, so the
parallel sections of a non-degenerate connection vanish; this is what the splitting of one-forms
into exact and coclosed ones needs.

## Main results

* `GaugeAnalysis.eq_zero_of_covDeriv_eq_zero`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- **The parallel sections of a non-degenerate connection vanish.** -/
theorem eq_zero_of_covDeriv_eq_zero {g : BifoldMetric A} {π : Perturbation A U w}
    {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A}
    (h : IsNondegenerate g π L B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hpar : ∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) : γ = 0 := by
  have hz : P.IsOneForm (0 : FrameOneForm A) := by
    refine ⟨fun i μ => contDiffOn_const, fun i x _ => rfl, fun i x μ => by simp, ?_⟩
    intro i j V ψ hψ x hx hf μ
    simp
  refine congrArg Prod.fst (h (γ, 0) hγ hz fun i x hx => ⟨?_, ?_⟩)
  · have hr : ∀ μ, raised g (0 : FrameOneForm A) i μ = fun _ => 0 := fun μ => by
      funext y; simp [raised]
    simp [extendedHessian, covAdjoint, hr, pderiv]
  · funext μ
    have h1 : π.gradientDeriv g L B 0 i x μ = 0 := by simp [Perturbation.gradientDeriv]
    simp [extendedHessian, starTwo, covCurl, pderiv, h1, hpar i x hx]

end GaugeAnalysis
