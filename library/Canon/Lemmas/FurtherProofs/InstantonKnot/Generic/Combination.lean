/-
Finite sums of cylinder functions with variable coefficients.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Tame

/-!
# Combinations of cylinder functions

The gradient of a finite sum of cylinder functions and its derivative are linear in the
coefficients.

## Main definition

* `FurtherProofs.InstantonKnot.combination D c`: the sum of the cylinder functions `D j` with the
  coefficients `c j`.

## Main results

* `FurtherProofs.InstantonKnot.gradient_combination`,
  `FurtherProofs.InstantonKnot.gradientDeriv_combination`: the gradient and its derivative.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M} {N : ℕ}

/-- The sum of the cylinder functions `D j` with the coefficients `c j`. -/
def combination (D : Fin N → CylinderDatum A U w) (c : Fin N → ℝ) : Perturbation A U w :=
  List.ofFn fun j => (c j, D j)

/-- The function of a single cylinder function. -/
theorem eval_singleton {P : BifoldBundle A} (L : SpinLift P (U \ (∅ ∪ w))) (B : FrameOneForm A)
    (D : CylinderDatum A U w) : Perturbation.eval [(1, D)] L B = D.eval L B := by
  simp [Perturbation.eval]

variable [IsManifold I ∞ M] [T2Space M] (g : BifoldMetric A) {P : BifoldBundle A}
  (L : SpinLift P (U \ (∅ ∪ w))) {B b : FrameOneForm A} (D : Fin N → CylinderDatum A U w)
  (c : Fin N → ℝ)

/-- **The gradient of a combination.** -/
theorem gradient_combination (hB : P.IsConnection B) :
    (combination D c).gradient g L B = ∑ j, c j • Perturbation.gradient [(1, D j)] g L B := by
  rw [gradient_eq_sum_push g hB (combination D c) (fun D => Perturbation.gradient [(1, D)] g L B)
    fun e _ => ?_, combination, List.map_ofFn, List.sum_ofFn]
  · rfl
  · have h := isGradient_gradient [(1, e.2)] g L hB
    refine ⟨h.1, fun i K hK hreg hinj b hb hb0 => ?_⟩
    simpa [Perturbation.eval] using h.2 i K hK hreg hinj b hb hb0

/-- **The derivative of the gradient of a combination.** -/
theorem gradientDeriv_combination (hB : P.IsConnection B) (hb : P.IsOneForm b) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    (combination D c).gradientDeriv g L B b i x μ =
      ∑ j, c j • Perturbation.gradientDeriv [(1, D j)] g L B b i x μ := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((differentiableAt_gradient_line g [(1, D j)] P L B b hB hb i x hx μ).hasDerivAt.const_smul
      (c j))
  refine Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) h.deriv
  rw [gradient_combination g L D c (isConnection_add hB (isOneForm_smul s hb))]
  simp [Finset.sum_apply]

end FurtherProofs.InstantonKnot

end
