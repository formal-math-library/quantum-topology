/-
Boxes in which a flow is linear: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Published2.Morse.HyperbolicBox

/-!
# Boxes of a flow around a saddle

Around a saddle of a four-manifold the proofs use coordinates `(x, y)` with `‖x‖ < 2` and `‖y‖ < 2`
in which the flow is `(e⁻ᵗ x, eᵗ y)`.  These are the official hyperbolic boxes of rate one and
radius two, for all maps and flows.

## Main results

* `Published2.Links.Morse.isFlowBox_iff`: the two notions agree.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The flow boxes of the proofs are the official hyperbolic boxes of rate one and radius two. -/
theorem isFlowBox_iff {φ : ℝ → M → M} {c : E × F → M} :
    Canon.FlowHandle.IsFlowBox φ c ↔ Published2.Morse.IsHyperbolicBox (𝓡 4) φ 1 2 c := by
  have h : (Canon.FlowHandle.boxDomain : Set (E × F)) = ball 0 2 := by
    ext p
    simp [Canon.FlowHandle.boxDomain, Prod.norm_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h] at h1 h2 h3
    refine ⟨h2, h1, fun x y t hp hq => ?_⟩
    simpa using h3 (x, y) hp t (by simpa using hq)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rwa [h], by rwa [h], fun p hp t hq => ?_⟩
    rw [h] at hp hq
    simpa using h3 p.1 p.2 t hp (by simpa using hq)

end Published2.Links.Morse
