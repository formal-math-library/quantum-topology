/-
The Gauss linking integral of the ported proofs and the official one.
-/
import Canon.Lemmas.Links3.Proofs.Knot.GaussLinkingIntegral
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber

/-!
# The Gauss linking integral

The integral `Port.gaussLinkingIntegral` is a copy of `Canon.gaussLinkingIntegral`, so it is the
official integral `Published3.gaussLinkingIntegral` with the two integrations in the other order.
For disjoint loops the order does not matter.

## Main statements

* `Published2.Links.GaussIntegral.portGaussLinkingIntegral_swap`: for all curves.
* `Published2.Links.GaussIntegral.portGaussLinkingIntegral_eq`: for disjoint loops.
-/

namespace Published2.Links.GaussIntegral

/-- The official linking integral of two curves is the linking integral of the exchanged curves in
the sense of the proofs. Nothing is assumed of the curves. -/
theorem portGaussLinkingIntegral_swap (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Port.gaussLinkingIntegral δ γ = Published3.gaussLinkingIntegral γ δ :=
  Published3.Links.gaussLinkingIntegral_swap γ δ

/-- For two disjoint loops the Gauss integral of the proofs is the official one. -/
theorem portGaussLinkingIntegral_eq {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Port.AreDisjointLoops γ δ) :
    Port.gaussLinkingIntegral γ δ = Published3.gaussLinkingIntegral γ δ :=
  Published3.Links.gaussLinkingIntegral_eq ⟨h.1, h.2, h.3, h.4, h.5⟩

end Published2.Links.GaussIntegral
