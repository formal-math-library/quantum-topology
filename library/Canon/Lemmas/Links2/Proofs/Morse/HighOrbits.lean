/-
The orbits from the zeros of index at least three: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Wedge
import Canon.Published2.Morse.Graph

/-!
# The high orbits of a field on a four-manifold

On a four-manifold the proofs collect the points whose orbits come from linear zeros of index at
least three.  For a gradient-like field they form the official upper graph of index three of its
function.

## Main results

* `Published2.Links.Morse.highOrbits_eq_upperGraph`
-/

open Published2.Morse
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- The points whose orbits come from the zeros of index at least three form the official upper
graph, for every gradient-like field with a flow. -/
theorem highOrbits_eq_upperGraph (h : IsGradientLike (𝓡 4) f X) (hφ : Canon.IsFlowOf φ X) :
    Canon.highOrbits X φ = upperGraph (I := 𝓡 4) f X 3 := by
  ext x
  have hlim {q} := mem_unstableManifold_iff_tendsto (I := 𝓡 4) (h.contMDiff_field.of_le (by simp))
    hφ.map_zero hφ.isIntegralCurve (p := q) (x := x)
  constructor
  · rintro ⟨q, i, hi, hq, hx⟩
    obtain ⟨hc, rfl⟩ := (isLinearZero_iff_isCriticalPoint h).1 hq
    exact ⟨q, hc, hi, hlim.2 hx⟩
  · rintro ⟨q, hc, hi, hx⟩
    exact ⟨q, _, hi, (isLinearZero_iff_isCriticalPoint h).2 ⟨hc, rfl⟩, hlim.1 hx⟩

end Published2.Links.Morse
