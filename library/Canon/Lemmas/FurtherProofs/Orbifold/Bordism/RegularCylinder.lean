/-
The solutions over the cylinder of a slice over an orbifold are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily

/-!
# Regular cylinders over orbifolds

The solutions over the cylinder of a slice with data of instanton homology are regular up to the
dimension two.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.isMorse`: the slice of an end is regular.
* `FurtherProofs.Orbifold.FloerSlice.isRegularUpTo`: so is the cylinder over it.
-/

noncomputable section

namespace FurtherProofs.Orbifold.FloerSlice

variable (N : FloerSlice)

/-- **The slice of an end** is regular. -/
theorem isMorse : N.datum.IsMorse where
  connectedSpace := inferInstance
  finite := inferInstance
  isRegular := N.isRegular
  isRegularTo s t z hz L hL hF hk := N.isRegularTo _ z hz L hL hF (hk.trans (by norm_num))

/-- **The cylinder over the slice of an end** is regular up to the dimension two. -/
theorem isRegularUpTo : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 2 where
  isMorse k := by rcases k with k | k <;> exact N.isMorse
  isCylindrical := N.datum.isCylindrical_family Unit
  isRegularTo := N.isRegularTo
  isRegularTo_perturbation k s t := by rcases k with k | k <;> exact N.isRegularTo _

end FurtherProofs.Orbifold.FloerSlice
