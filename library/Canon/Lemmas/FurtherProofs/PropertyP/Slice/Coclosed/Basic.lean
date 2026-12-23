/-
Definitions and first lemmas: coclosed forms.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Manifold.FrameCalculus
import Canon.Manifold.FrameVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Coclosed forms: definitions and first lemmas

## Main definitions

* `FurtherProofs.PropertyP.IsSlowCutoff e G χ`: invariant cut-offs with small derivatives.
-/

open scoped Manifold ContDiff  Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [IsManifold I ∞ M]

/-- Invariant cut-offs with compact support which tend to one, and whose derivatives tend to zero
in `L²`. -/
structure IsSlowCutoff (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G]
    [MulAction G M] (χ : ℕ → M → ℝ) : Prop where
  contMDiff (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (χ n)
  hasCompactSupport (n : ℕ) : HasCompactSupport (χ n)
  smul (n : ℕ) (g : G) (x : M) : χ n (g • x) = χ n x
  abs_le_one (n : ℕ) (x : M) : |χ n x| ≤ 1
  tendsto (x : M) : Tendsto (fun n => χ n x) atTop (𝓝 1)
  tendsto_deriv (i : Fin 4) :
    Tendsto (fun n => eLpNorm (frameDeriv e i (χ n)) 2 (frameVolume e)) atTop (𝓝 0)

end FurtherProofs.PropertyP
