/-
A nice bordered diagram of a parametrised manifold together with its code.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation

/-!
# Represented diagrams with their codes

The gluing of two parametrised manifolds and the exchange of the roles of the curves both start
from a diagram that represents the manifold, so that the punctured surface runs out to a circle
of the boundary, and from a code read off its surface with the arcs closed up to loops.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsNiceRepresentation`: such a diagram with a nice code.
-/

open scoped Manifold ContDiff
open Set Topology BorderedFloer BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The diagram `H` represents `(M, φ)`, the loops `γ` are its arcs with the starts of `-γ 0` and
`γ 1` at the first two points of the circle, and `(p₀, edge, low, up, P)` is a nice code read off
its surface, whose chart at the puncture is, turned by an eighth of a turn and shrunk, that of the
diagram. -/
structure IsNiceRepresentation {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (φ : ℝ × ℝ → M) (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
    (γ : Fin 2 → Circle → H.Surface) {m : ℕ} (p₀ : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
    (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4)) : Prop where
  /-- The diagram represents the manifold. -/
  represents : ∃ o, H.Represents o (torusParametrisation φ)
  /-- The loops are the closed arcs, leaving the puncture at the given points. -/
  loop : ∀ s, IsEmbedding (γ s) ∧ range (γ s) = range (H.arc s) ∧ γ s 1 = H.puncture ∧
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      γ s (Circle.exp (2 * Real.pi * -t)) =
        H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle (![0, 3] s) : ℂ) * Complex.I))
  /-- The four ends leave in the diagonal directions. -/
  angle_eq : H.angle = AnalyticDiagramTest.directions
  /-- The code is read off the surface, with the chart of the puncture at the extra point. -/
  code : ∃ (pt : Fin m → H.Surface) (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ)
      (w : H.Surface) (ρ : ℝ),
    IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge low up P
      pt c w ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, H.endChart.symm z =
      ((c p₀).symm ((ρ : ℂ) * AnalyticDiagramTest.rotation.symm z) : (univ : Set H.Surface))
  /-- The diagram on the closed surface is nice. -/
  nice : IsNiceBorderedDiagram univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ
  /-- The faces of the code are small. -/
  smallFaces : HasSmallFaces p₀ edge P
  /-- The code is one of loops. -/
  loopCode : IsLoopCode p₀ edge low P
  /-- The β-arcs stay on their circles. -/
  up_edge : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1

end FloerTheory.BorderedUniqueness
