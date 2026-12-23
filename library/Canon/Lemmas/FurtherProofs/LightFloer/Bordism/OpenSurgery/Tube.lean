/-
Lemmas of `Tube`, with lighter imports.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Surgery on a tube

The lemmas of `Bordism.OpenSurgery.Tube` that the proofs of the Floer groups use.

## Main results

* `BordismB.surjective_mfderiv_of_hasDerivAt_comp'`
-/

open scoped Manifold ContDiff Topology

open Set Function Module

noncomputable section

namespace BordismB

/-- A real function whose derivative along some curve is not zero has a surjective
differential. -/
theorem surjective_mfderiv_of_hasDerivAt_comp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {h : M → ℝ} {c : ℝ → M} {l₀ d : ℝ}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h (c l₀)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c l₀)
    (hd : HasDerivAt (h ∘ c) d l₀) (hd0 : d ≠ 0) {x : M} (hx : c l₀ = x) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) h x) := fun u => by
  subst hx
  have h1 := (hh.hasMFDerivAt.comp l₀ hc.hasMFDerivAt).mfderiv
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  let t : ℝ := HDiv.hDiv (show ℝ from u) d
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I c l₀ t, ?_⟩
  refine (congrArg (fun L => L t) h1).symm.trans ?_
  exact div_mul_cancel₀ (show ℝ from u) hd0

end BordismB
