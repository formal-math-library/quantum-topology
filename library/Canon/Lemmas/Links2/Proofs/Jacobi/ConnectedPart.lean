/-
The span of the connected Jacobi diagrams, in the proofs and officially.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive
import Canon.Published2.JacobiDiagram.ConnectedPart

/-!
# The span of the connected Jacobi diagrams

The submodule `SkeinStructure.LoopExpansion.ColouredPrimitive.connectedSpan` is defined for Jacobi
diagrams on intervals and with free colours. It is the official
`Published2.JacobiDiagram.connectedPart` in every degree.
-/

open SkeinStructure.LoopExpansion

namespace Published2.Links.Jacobi

/-- **The spans of the connected diagrams agree** in every degree, for diagrams on intervals and
with free colours. -/
theorem connectedSpan_eq_connectedPart (k : Type*) [CommRing k] {S : Type}
    (κ : S → Jacobi.SiteKind)
    [Fact (∀ s, κ s = Jacobi.SiteKind.interval ∨ κ s = Jacobi.SiteKind.asterisk)] (d : ℕ) :
    ColouredPrimitive.connectedSpan k κ d = JacobiDiagram.connectedPart k κ d :=
  rfl

end Published2.Links.Jacobi
