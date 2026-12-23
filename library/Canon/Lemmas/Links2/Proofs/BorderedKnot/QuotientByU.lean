import Canon.BorderedKnot.VHomology
import Canon.Lemmas.BorderedKnot.OneVariable
import Canon.Published2.BorderedKnot.QuotientByU

/-!
# The differential of the one-variable quotient of a knot complex

The proofs about complexes over `F[U, V] / (U V)` use their differential in the one variable `V`,
with `U` set to zero. It is the differential of the official quotient of the complex by `U`.

## Main result

* `Published2.Links.BorderedKnot.differential_quotientByU`: the two are equal.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot Published2.BorderedKnot

/-- For every bigraded complex over `F[U, V] / (U V)` the differential in one variable is that of
the official quotient by `U`. -/
theorem differential_quotientByU (C : BigradedUVComplex) :
    (quotientByU C).differential = C.onVDifferential := by
  have hcoef : ∀ g h, (quotientByU C).coefficient g h =
      UVRing.onV (C.differential (Finsupp.single g 1) h) := fun g h => by
    rfl
  refine congrArg (Finsupp.linearCombination _) (funext fun g => Finsupp.ext fun k => ?_)
  simp only [hcoef, Finsupp.coe_finsetSum, Finset.sum_apply]
  classical
  rw [Finset.sum_eq_single k (fun h _ hk => Finsupp.single_eq_of_ne hk.symm) (by simp)]
  exact Finsupp.single_eq_same

end Published2.Links.BorderedKnot
