import Canon.Lemmas.BordismPresentation.Signature.FourBound.Reverse
import Canon.Lemmas.Links2.Proofs.OpenCobordism.Filling
import Canon.Published2.Bordism.Bent

/-!
# Fillings with the opposite orientation

A filling of a closed 3-manifold `Y` in the proofs about closed 4-manifolds, cut off at a height of
its end, is an official bordism from the empty manifold to `Y`.  With the opposite orientation it
is a filling of `Y` with the opposite orientation, and cutting it off gives the official bordism
with the opposite orientation.

## Main results

* `Published2.Links.OpenCobordism.isPart_ofFilling_reverse_iff`
-/

open BordismB BordismPresentation.Signature Manifold

namespace Published2.Links.OpenCobordism

/-- **Fillings with the opposite orientation**: the official bordism `V` is the filling `A` up to
the height `b` exactly when `V` with the opposite orientation is the filling `A` with the opposite
orientation up to the same height. -/
theorem isPart_ofFilling_reverse_iff {Y : ClosedOrientedManifold 3} {A : Filling Y} {a b : ℝ}
    {V : BordismB (ClosedOrientedManifold.empty 3) Y} {j : V.carrier → (ofFilling A).carrier} :
    IsPart (ofFilling A.reverse) a b (Published2.Bordism.oppositeFilling V) j ↔
      IsPart (ofFilling A) a b V j :=
  ⟨fun h => ⟨h.disjoint, h.injective, h.range_eq, h.isLocalDiffeomorphAt,
    fun w hw => Orientation.preservesAt_neg_neg_iff.1 (h.preservesAt w hw), h.exists_inCollar,
    h.exists_outCollar⟩,
   fun h => ⟨h.disjoint, h.injective, h.range_eq, h.isLocalDiffeomorphAt,
    fun w hw => (h.preservesAt w hw).neg, h.exists_inCollar, h.exists_outCollar⟩⟩

end Published2.Links.OpenCobordism
