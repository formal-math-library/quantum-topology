/-
Functions of pairs that are integrals of cosines of phase functions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFunction

/-!
# Integrals of cosines

The functions whose gradients perturb the Chern-Simons-Dirac functional are integrals of cosines of
phase functions over compact sets of parameters.

## Main definitions

* `FurtherProofs.MonopoleKnot.cosineGradient m K c G`: the gradient of such a function.
* `FurtherProofs.MonopoleKnot.IsCosineFamily e f`: such functions with a parameter.
-/

open scoped Manifold ContDiff
open MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The gradient of the integral of `cos (c s)` over the set `K`, for functions `c s` with
gradients `G s`. -/
def cosineGradient [MeasurableSpace L] (m : Measure L) (K : Set L)
    (c : L → MonopoleFloer.Field Y → ℝ) (G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (fun y => ∫ s in K, -Real.sin (c s x) • (G s x).1 y ∂m,
    fun y => ∫ s in K, -Real.sin (c s x) • (G s x).2 y ∂m)

/-- Functions of pairs with a parameter that are integrals of cosines of phase functions over a
compact set. -/
def IsCosineFamily (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (f : L → MonopoleFloer.Field Y → ℝ) : Prop :=
  ∃ (n : ℕ) (m : Measure (Fin n → ℝ)) (K : Set (Fin n → ℝ))
    (c : L × (Fin n → ℝ) → MonopoleFloer.Field Y → ℝ)
    (G : L × (Fin n → ℝ) → MonopoleFloer.Field Y → MonopoleFloer.Field Y),
    IsFiniteMeasureOnCompacts m ∧ IsCompact K ∧ IsPhaseFunction e c G ∧
      ∀ p x, IsSmoothField x → f p x = ∫ s in K, Real.cos (c (p, s) x) ∂m

end FurtherProofs.MonopoleKnot
