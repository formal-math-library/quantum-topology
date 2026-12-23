/-
Derivatives of functions along a family of curves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge

/-!
# Derivatives along curves

## Main result

* `FurtherProofs.InstantonKnot.Official.hasDerivAt_comp_velocity`: the derivative of a function
  along the curves of a family is its differential at their velocity.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Y : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M} {p : ℝ × Y}

/-- The derivative of a function along the curves. -/
theorem hasDerivAt_comp_velocity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (q p)) :
    HasDerivAt (fun t => f (q (t, p.2))) (mfderiv I 𝓘(ℝ, V) f (q p) (velocity I q p)) p.1 := by
  have h1 := (hf.hasMFDerivAt.comp p ((hq p).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  exact h1.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

end FurtherProofs.InstantonKnot.Official
