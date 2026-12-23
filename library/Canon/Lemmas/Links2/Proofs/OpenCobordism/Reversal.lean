/-
Open cobordisms with the opposite orientation are official bordisms with the opposite orientation.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionReverse
import Canon.Lemmas.Links2.Proofs.OpenCobordism.Part
import Canon.Published2.Bordism.OrientationReversal

/-!
# Orientation reversal of open cobordisms

The open cobordisms of the proofs about closed 4-manifolds and the official bordisms can both be
given the opposite orientation, their ends staying incoming and outgoing.  Cutting an open cobordism
off at two heights turns one operation into the other.

## Main results

* `Published2.Links.OpenCobordism.isPart_reverse_iff`: an official bordism is the part of an open
  cobordism between two heights exactly when this is true with the opposite orientations.
-/

open BordismB BordismPresentation.Signature Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.OpenCobordism

variable {Y Y' : ClosedOrientedManifold 3} {H : EndCobordism Y Y'} {a b : ℝ} {W : BordismB Y Y'}
  {j : W.carrier → H.carrier}

/-- **Orientation reversal.**  The official bordism with the opposite orientation is the part of the
open cobordism with the opposite orientation, between the same heights. -/
theorem isPart_reverse_iff :
    IsPart H.reverse a b (Published2.Bordism.orientationReversal W) j ↔ IsPart H a b W j :=
  ⟨fun h => ⟨h.disjoint, h.injective, h.range_eq, h.isLocalDiffeomorphAt,
    fun w hw => Orientation.preservesAt_neg_neg_iff.1 (h.preservesAt w hw), h.exists_inCollar,
    h.exists_outCollar⟩,
   fun h => ⟨h.disjoint, h.injective, h.range_eq, h.isLocalDiffeomorphAt,
    fun w hw => (h.preservesAt w hw).neg, h.exists_inCollar, h.exists_outCollar⟩⟩

end Published2.Links.OpenCobordism
