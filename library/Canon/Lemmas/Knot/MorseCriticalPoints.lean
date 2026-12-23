/-
Morse links and Morse tangles through the critical points of functions on manifolds.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Manifold.Morse.Basic
import Canon.Lemmas.Tangle.Morse

/-!
# Morse links and non-degenerate critical points

A link or a tangle is in Morse position exactly when the height along each component has only
non-degenerate critical points, as a function on a manifold.

## Main results

* `Manifold.isNondegenerateCriticalPointB_iff_deriv`: the case of one real variable.
* `Knot.Link.isMorse_iff_isNondegenerateCriticalPointB`: links.
* `TangleB.isMorse_iff_isNondegenerateCriticalPointB`: tangles.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold

variable {f : ℝ → ℝ} {x : ℝ}

/-- The critical points of a differentiable function of one real variable are the zeros of its
derivative. -/
theorem isCriticalPoint_iff_deriv (hf : DifferentiableAt ℝ f x) :
    IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ deriv f x = 0 := by
  rw [isCriticalPoint_iff_fderiv, and_iff_right hf, ← toSpanSingleton_deriv,
    ContinuousLinearMap.ext_ring_iff]
  simp

/-- The non-degenerate critical points of a differentiable function of one real variable are the
zeros of its derivative at which the second derivative does not vanish. -/
theorem isNondegenerateCriticalPointB_iff_deriv (hf : DifferentiableAt ℝ f x) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) f x ↔ deriv f x = 0 ∧ deriv (deriv f) x ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv, ← isCriticalPoint_iff_fderiv,
    isCriticalPoint_iff_deriv hf]
  simp only [SecondDerivative.fderiv_fderiv_real, mul_ne_zero_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => (h 1 one_ne_zero).choose_spec.2, fun h u hu => ⟨1, ⟨hu, one_ne_zero⟩, h⟩⟩

end Manifold

namespace Knot.Link

variable {n : ℕ}

/-- **Morse links.**  A link is a Morse link if and only if the height along every component has
only non-degenerate critical points. -/
theorem isMorse_iff_isNondegenerateCriticalPointB
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsMorse ↔ ∀ i t, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (L.height i) t →
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (L.height i) t := by
  refine forall₂_congr fun i t => ?_
  have h := (L.contDiff_height i).differentiable (by simp) t
  rw [Manifold.isCriticalPoint_iff_deriv h, Manifold.isNondegenerateCriticalPointB_iff_deriv h]
  exact forall_congr' fun h0 => (and_iff_right h0).symm

end Knot.Link

namespace TangleB

variable {a c : ℕ}

/-- **Morse tangles.**  A tangle is a Morse tangle if and only if the height along every arc and
every circle has only non-degenerate critical points. -/
theorem isMorse_iff_isNondegenerateCriticalPointB (T : TangleB a c) :
    T.IsMorse ↔
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (T.arcHeight i) s →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (T.arcHeight i) s) ∧
      ∀ j s, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (T.circleHeight j) s →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (T.circleHeight j) s := by
  have key : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ s : ℝ, (deriv φ s = 0 → deriv (deriv φ) s ≠ 0) ↔
      (Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) φ s →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) φ s) := fun hφ s => by
    have h := hφ.differentiable (by simp) s
    rw [Manifold.isCriticalPoint_iff_deriv h, Manifold.isNondegenerateCriticalPointB_iff_deriv h]
    exact forall_congr' fun h0 => (and_iff_right h0).symm
  exact and_congr (forall₃_congr fun i s _ => key (T.contDiff_arcHeight i) s)
    (forall₂_congr fun j s => key (T.contDiff_circleHeight j) s)

end TangleB
