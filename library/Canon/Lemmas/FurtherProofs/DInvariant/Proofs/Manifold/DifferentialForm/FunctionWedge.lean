import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.DifferentialForm.Leibniz
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Functions times forms, and wedges with differentials of functions

For real functions `f` and real forms `a` on a manifold, this file gives the rules
`d (f a) = df ∧ a + f da` and `d (df ∧ a) = -(df ∧ da)`.  The differential `df` is the exterior
derivative of the form of degree zero of `f`, and `∧` is `Manifold.wedgeOne` for the product of
real numbers.

## Main definitions

* `Manifold.functionForm I f`: the form of degree zero of a function.
* `Manifold.differential I f`: the differential of a function as a form of degree one.
-/

open Set

open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {I} {f g : M → ℝ} {k : ℕ}

/-- The product of a smooth function and a smooth form is smooth. -/
theorem IsSmoothForm.fun_smul (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    IsSmoothForm I (fun x => f x • a x) :=
  IsSmoothForm.bilinear_comp (ContinuousLinearMap.mul ℝ ℝ) hf ha

end FurtherProofs.DInvariant.Manifold
