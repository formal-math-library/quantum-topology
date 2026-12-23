import Canon.Lemmas.SharedLemmasB.Proofs.NondegenerateSpherical
import Canon.Lemmas.Links3.Proofs.Category.CentreTwist
import Canon.Published3.Category.CentreRibbon

/-!
# The ribbon structure on the Drinfeld centre of a spherical category

Let `C` be a spherical category with non-degenerate trace pairing. Some proofs use the ribbon
structure `Canon.DrinfeldCenter.ribbonCategory` on the Drinfeld centre of `C`. It is the official
ribbon structure `Published3.DrinfeldCenter.ribbonStructure`.

## Main results

* `Published3.Links.CentreRibbon.isNondegenerateSpherical_iff`: the hypotheses are equivalent.
* `Published3.Links.CentreRibbon.twist_ribbonCategory`: the twists are equal.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.CentreRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [MonoidalPreadditive C] [IsSpherical C]

/-- The trace pairing of a spherical category is non-degenerate in the sense of the proofs exactly
when it is non-degenerate in the official sense. -/
theorem isNondegenerateSpherical_iff :
    letI := PivotalCategoryB.toOther C
    Canon.IsNondegenerateSpherical C ↔ IsNonDegenerate C := by
  let _ := PivotalCategoryB.toOther C
  exact SharedLemmasB.NondegenerateSpherical.iff_isNonDegenerate fun _ => rfl

/-- **The ribbon structures agree**: on the Drinfeld centre of a spherical category with
non-degenerate trace pairing, the ribbon structure of the proofs has the same twist as the official
one. -/
theorem twist_ribbonCategory (h : IsNonDegenerate C) (X : TensorCat.DrinfeldCenter C) :
    letI := PivotalCategoryB.toOther C
    haveI : Canon.IsSpherical C := IsSpherical.toOther
    ((Canon.DrinfeldCenter.ribbonCategory (C := C) (isNondegenerateSpherical_iff.2 h)).twist X).hom =
      ((Published3.DrinfeldCenter.ribbonStructure C h).twistAut X).hom :=
  balancing_eq_pivotalTwist X

end Published3.Links.CentreRibbon
