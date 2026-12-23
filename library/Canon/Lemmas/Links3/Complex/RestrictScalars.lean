/-
Holomorphic maps between complex manifolds are smooth maps between real manifolds.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Holomorphic maps are smooth

Complex manifolds modelled on complex normed spaces are real manifolds with the same charts, and a
holomorphic map between them is smooth.

* `Published3.contMDiffWithinAt_real`, `Published3.contMDiff_real`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*}
  [TopologicalSpace N] [ChartedSpace F N]

/-- A map that is holomorphic at a point within a set is smooth there. -/
theorem contMDiffWithinAt_real {f : M → N} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s x) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s x :=
  ⟨hf.1, (hf.2.restrict_scalars ℝ).of_le le_top⟩

/-- A holomorphic map is smooth. -/
theorem contMDiff_real {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := fun x => contMDiffWithinAt_real (hf x)

end Published3
