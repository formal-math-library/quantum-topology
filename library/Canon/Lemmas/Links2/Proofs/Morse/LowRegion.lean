import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSurface
import Canon.Published2.Morse.LowerHandlebody

/-!
# The lower region of a Heegaard flow

The proofs split a three-manifold along a flow with one source and one sink, and call the complement
of the upper graph the lower region. It is the open lower handlebody of every function for which the
field is gradient-like.

## Main results

* `Published2.Links.Morse.highGraph_eq_upperGraph`
* `Published2.Links.Morse.lowRegion_eq_lowerHandlebody`
-/

open Published2.Morse
open scoped Manifold

namespace Published2.Links.Morse

variable {M : Canon.ClosedOrientedManifold 3} {f : M.carrier → ℝ}

/-- The sinks, the saddles of index two and the branches out of these form the official upper graph
of index two, for every flow with linear zeros whose field is gradient-like for `f`. -/
theorem highGraph_eq_upperGraph (H : Canon.LinearZeroFlow M) (h : IsGradientLike (𝓡 3) f H.field) :
    H.highGraph = upperGraph (I := 𝓡 3) f H.field 2 := by
  ext x
  have hlim {q} := mem_unstableManifold_iff_tendsto (I := 𝓡 3) (H.contMDiff_field.of_le (by simp))
    H.isFlow.map_zero H.isFlow.isIntegralCurve (p := q) (x := x)
  have hz {q i} : q ∈ H.zeros i ↔ _ :=
    ((mem_zeros_iff H).trans isLinearZero_iff.symm).trans (isLinearZero_iff_isCriticalPoint h)
  constructor
  · rintro (hx | ⟨q, hq, hx⟩)
    · have := hz.1 hx
      exact ⟨x, this.1, this.2.symm ▸ by norm_num,
        hlim.2 (tendsto_const_nhds.congr fun t => (H.flow_zero_eq hx t).symm)⟩
    · have := hz.1 hq
      exact ⟨q, this.1, this.2.ge, hlim.2 hx⟩
  · rintro ⟨q, hq, hi, hx⟩
    have hq' := hz.2 ⟨hq, rfl⟩
    rcases hi.eq_or_lt with h2 | h3
    · exact .inr ⟨q, h2 ▸ hq', hlim.1 hx⟩
    · rw [le_antisymm (H.isLinearZero _ q hq').1 h3] at hq'
      exact .inl (Canon.LinearZeroFlow.eq_of_tendsto_atBot_of_mem_zeros_three hq' (hlim.1 hx) ▸ hq')

/-- The lower region of a Heegaard flow is the open lower handlebody, for every function `f` for
which the field of the flow is gradient-like. -/
theorem lowRegion_eq_lowerHandlebody (H : Canon.HeegaardFlow M)
    (h : IsGradientLike (𝓡 3) f H.field) : H.lowRegion = lowerHandlebody f H.field :=
  congrArg compl (highGraph_eq_upperGraph H.toLinearZeroFlow h)

end Published2.Links.Morse
