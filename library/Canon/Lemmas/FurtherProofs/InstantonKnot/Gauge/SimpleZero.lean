/-
Sections of complex lines with one simple zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Sections with one simple zero

A field of complex lines over a surface has the degree one if it has a section with one simple zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsSimpleZero I Q s x₀`: the section `s` of the lines `Q` has the
  only zero `x₀`.
-/

open scoped Manifold ContDiff Matrix
open Manifold Function

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {B : Type*} [TopologicalSpace B] [ChartedSpace H B] {m : ℕ}

/-- The section `s` of the lines `Q` has the only zero `x₀`, and it is simple. -/
structure IsSimpleZero (Q : B → Matrix (Fin m) (Fin m) ℂ) (s : B → Fin m → ℂ) (x₀ : B) :
    Prop where
  contMDiff (a : Fin m) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => s x a
  mulVec_eq (x : B) : Q x *ᵥ s x = s x
  eq_zero_iff (x : B) : s x = 0 ↔ x = x₀
  exists_surjective : ∃ a, Q x₀ a a ≠ 0 ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun x => s x a) x₀)

/-- The projections onto lines are idempotent. -/
theorem ProjectsOnto.mul_self {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto P s) : P * P = P := by
  ext a b
  rw [Matrix.mul_apply, ← one_mul (P a b), ← h.sum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.apply_eq, h.apply_eq, h.apply_eq]
  ring

end FurtherProofs.InstantonKnot
