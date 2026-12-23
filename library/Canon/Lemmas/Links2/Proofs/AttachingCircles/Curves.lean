import Canon.Lemmas.FloerAnalysis.ISO.GraphSystems
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Published2.AttachingCircles.Basic

/-!
# Circle systems as periodic curves

The proofs on the isotopy invariance of Floer homology describe disjoint circles off a set `K` by
curves of period `2π`, `FloerAnalysis.Isotopy.IsCircleSystem`.  These are the curves
`θ ↦ c (exp (i θ))` for the official systems of circles `c` off `K`,
`Published2.AttachingCircles.IsCircleSystem`.

## Main results

* `Published2.Links.AttachingCircles.isCircleSystem_comp_exp_iff`: the curves of a family of circles
  form a circle system exactly when the circles do.
* `Published2.Links.AttachingCircles.isCircleSystem_curves_iff`: every circle system of curves is of
  this kind.
-/

open Set Function
open scoped Manifold ContDiff Real

namespace Published2.Links.AttachingCircles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {K : Set S}

/-- Curves form a circle system exactly when they have period `2π` and the circles which they
describe are a system of circles. -/
theorem isCircleSystem_curves_iff {γ : Fin n → ℝ → S} :
    FloerAnalysis.Isotopy.IsCircleSystem K γ ↔ (∀ i, Periodic (γ i) (2 * π)) ∧
      Published2.AttachingCircles.IsCircleSystem K fun i => Manifold.circleDescent (γ i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  constructor
  · intro h
    refine ⟨h.periodic, h.isSmoothEmbedding_circleDescent, fun i j hij => ?_, fun i => ?_⟩
    · change Disjoint (range (Manifold.circleDescent (γ i))) (range (Manifold.circleDescent (γ j)))
      rw [Manifold.range_circleDescent (h.periodic i), Manifold.range_circleDescent (h.periodic j)]
      exact h.disjoint hij
    · rw [Manifold.range_circleDescent (h.periodic i), disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact h.notMem i θ
  · rintro ⟨hper, he, hd, hK⟩
    have hc : ∀ i, Manifold.circleDescent (γ i) ∘ Circle.exp = γ i := fun i =>
      funext (Manifold.circleDescent_exp (hper i))
    have h : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i) ∧ Periodic (γ i) (2 * π) ∧
        (∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ i) t ≠ 0) ∧
          ∀ s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * π) := fun i => by
      rw [← hc i]
      exact (he i).comp_circleExp (by simp)
    refine ⟨fun i => (h i).1, hper, fun i θ h0 => (h i).2.2.1 θ ?_, fun i => (h i).2.2.2,
      fun i j hij => ?_, fun i θ hθ => ?_⟩
    · exact ContinuousLinearMap.ext_ring h0
    · change Disjoint (range (γ i)) (range (γ j))
      rw [← Manifold.range_circleDescent (hper i), ← Manifold.range_circleDescent (hper j)]
      exact hd hij
    · exact disjoint_left.1 (hK i) (Manifold.range_circleDescent (hper i) ▸ mem_range_self θ) hθ

/-- The curves of a family of circles form a circle system exactly when the circles are a system of
circles. -/
theorem isCircleSystem_comp_exp_iff {c : Fin n → Circle → S} :
    FloerAnalysis.Isotopy.IsCircleSystem K (fun i => c i ∘ Circle.exp) ↔
      Published2.AttachingCircles.IsCircleSystem K c := by
  rw [isCircleSystem_curves_iff]
  simp only [Manifold.circleDescent_comp_exp, and_iff_right_iff_imp]
  exact fun _ i θ => congrArg (c i) (Circle.exp_add_two_pi θ)

end Published2.Links.AttachingCircles
