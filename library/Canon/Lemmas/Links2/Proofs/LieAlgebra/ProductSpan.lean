/-
Spans of products in an enveloping algebra and the official filtration.
-/
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Canon.Published2.PBWFiltration

/-!
# Spans of products in an enveloping algebra

The span of the products of at most `d` elements of a Lie algebra in its enveloping algebra is the
term of degree `d` of the official filtration.

## Main results

* `Published2.Links.ProductSpan.productSpan_eq_filtration`.
-/

namespace Published2.Links.ProductSpan

/-- For every Lie algebra over a field the span of the products of at most `d` elements is the term
of degree `d` of the official filtration of the enveloping algebra. -/
theorem productSpan_eq_filtration (k g : Type*) [Field k] [LieRing g] [LieAlgebra k g] (d : ℕ) :
    UniversalEnvelopingAlgebra.productSpan k g d = Published2.PBWFiltration.filtration k g d := by
  refine congrArg (Submodule.span k) (Set.ext fun u => exists_congr fun l => ?_)
  exact and_congr_left fun _ => Int.ofNat_le.symm

end Published2.Links.ProductSpan
