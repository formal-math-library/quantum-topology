import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Lemmas.TensorCat.OrthogonalLevel.ThreeLabels

/-!
# The fusion rule of the vector object of `SO(3)` at level three

The objects `0, 1, 2, 3` of `SO(3)` at level three are the objects of even highest weight
`0, 2, 4, 6` of affine `sl₂` at level six.  The rule `TensorCat.OrthogonalLevel.vectorRule` for the
tensor product with the three-dimensional object is the fusion rule `AffineSl2.fusionCoeff` there.

## Main results

* `Published3.Links.fusionCoeff_six_eq_vectorRule`: the multiplicities.
-/

namespace Published3.Links

open TensorCat.OrthogonalLevel

/-- **The vector rule is a fusion rule of affine `sl₂`.**  For the highest weights `2 a` and `2 c`
at level six, the object `2 c` occurs in the tensor product of the objects `2 a` and `2` once if `c`
occurs in `a ⊗ 1` by the vector rule, and not at all otherwise. -/
theorem fusionCoeff_six_eq_vectorRule (a c : Fin 4) :
    AffineSl2.fusionCoeff 6 (2 * a) 2 (2 * c) = if vectorRule a c then 1 else 0 := by
  revert a c
  decide

end Published3.Links
