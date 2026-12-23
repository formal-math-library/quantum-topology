import Canon.CobordismProgram.Descent.Proofs.BaseChange
import Canon.Lemmas.Links2.SharpMap
import Canon.Published2.SharpMap

/-!
# Universal weak equivalences

A map over a base is universal if all its base changes are weak homotopy equivalences.  The proofs
write the base change as a subcomplex of a product, and officially it is a fibre product.  Both
notions say the same.

## Main results

* `Published2.Links.SharpMap.isUniversal_iff`: the two notions agree.
-/

universe u

namespace Published2.Links.SharpMap

open CategoryTheory CobordismProgram.Descent

/-- **Universal weak equivalences agree**, for all maps of simplicial sets over a base. -/
theorem isUniversal_iff {X Y B : SSet.{u}} (f : X ⟶ Y) (π : Y ⟶ B) :
    IsUniversal f π ↔
      Published2.SharpMap.IsUniversalWeakEquivalence (Over.homMk f : Over.mk (f ≫ π) ⟶ Over.mk π) :=
  forall₂_congr fun _ a => (SharpMap.isWeakEquivalence_baseChange_iff
    (Over.homMk f : Over.mk (f ≫ π) ⟶ Over.mk π) (isPullback a π).flip
    (IsPullback.of_right (isPullback a (f ≫ π)).flip rfl (isPullback a π).flip)).symm

end Published2.Links.SharpMap
