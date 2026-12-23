/-
Completeness of the category underlying a complete ribbon category.
-/
import Canon.HigherFusion.Ribbon.FixedPoint

/-!
# The underlying category of a complete ribbon category

A complete ribbon category has an underlying triple Segal space that is complete in the direction
of composition: sending an object to its identity is a weak equivalence onto the space of
invertible morphisms, at every level of the two delooping directions.

## Main results

* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_toInvSpace`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- In a complete ribbon category the map from objects to invertible morphisms is a weak
equivalence. -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_toInvSpace {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) (k : Fin 3 → SimplexCategory) :
    IsWeakEquivalence
      (toInvSpace (C.Y.slice (Fin.last 2) (zeroAfter (Fin.last 2) k))) :=
  (hC.isKMonoidal.1.2.2.1 (Fin.last 2) le_rfl k).2

end HigherFusion
