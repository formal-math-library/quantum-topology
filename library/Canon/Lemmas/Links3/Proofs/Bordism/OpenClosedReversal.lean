/-
The reversal of bordisms and of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Lemmas.SharedLemmasB.ClosedPart.Functor
import Canon.Lemmas.Links3.Proofs.Bordism.OrientedBordism

/-!
# Reversal of bordisms and of open-closed cobordisms

The proofs reverse a bordism between closed oriented manifolds of any dimension by
`Canon.Bordism.reverse`.  In all dimensions this is the published `BordismB.reverse`
(`Published3.Links.OrientedBordism.official_reverse`).  A bordism between closed curves is an
open-closed cobordism without free boundary, and there it is also the published
`OpenClosedBordism.reverse`.

## Main definitions

* `Published3.Links.openClosed V`: a bordism of the proofs between closed curves as an open-closed
  cobordism, on the same surface and with the same ends.

## Main results

* `Published3.Links.equiv_openClosed_iff`: equivalence is the same relation.
* `Published3.Links.openClosed_reverse`: reversal is the same operation.
* `Published3.Links.isEquivalent_reverse_iff`: so reversal of the one kind determines that of the
  other.
-/

open SharedLemmasB.ClosedPart (cobordism curve quarterOrientation)
open BordismB (ClosedOrientedManifold)
open Published3.Links.OrientedBordism (isEquivalent_iff_equiv official official_reverse)

noncomputable section

namespace Published3.Links

variable {M N : ClosedOrientedManifold 1}

/-- Reading a bordism between closed curves as an open-closed cobordism commutes with reversal. -/
theorem cobordism_reverse (W : BordismB M N) : cobordism W.reverse = (cobordism W).reverse := by
  have h : quarterOrientation (-W.orientation) = -quarterOrientation W.orientation :=
    Manifold.ModelChange.orientation_neg _ _ _
  unfold cobordism OpenClosedBordism.reverse
  congr 1

/-- A bordism of the proofs between closed curves as an open-closed cobordism: the same surface
with the same two ends. -/
def openClosed (V : Canon.Bordism M.toOther N.toOther) : OpenClosedBordism (curve M) (curve N) :=
  cobordism (official V)

/-- Two bordisms between closed curves are equivalent exactly when they are equivalent as
open-closed cobordisms. -/
theorem equiv_openClosed_iff {V V' : Canon.Bordism M.toOther N.toOther} :
    (openClosed V).Equiv (openClosed V') ↔ V.IsEquivalent V' :=
  SharedLemmasB.ClosedPart.equiv_cobordism_iff.trans (isEquivalent_iff_equiv V V').symm

/-- **The two reversals agree** on bordisms between closed curves. -/
theorem openClosed_reverse (V : Canon.Bordism M.toOther N.toOther) :
    openClosed (M := N) (N := M) V.reverse = (openClosed V).reverse :=
  (congrArg cobordism (official_reverse V)).trans (cobordism_reverse (official V))

/-- A bordism between closed curves is a reversed one exactly when this holds for the open-closed
cobordisms. -/
theorem isEquivalent_reverse_iff {V : Canon.Bordism M.toOther N.toOther}
    {V' : Canon.Bordism N.toOther M.toOther} :
    V'.IsEquivalent V.reverse ↔ (openClosed V').Equiv (openClosed V).reverse := by
  rw [← openClosed_reverse, equiv_openClosed_iff]

end Published3.Links
