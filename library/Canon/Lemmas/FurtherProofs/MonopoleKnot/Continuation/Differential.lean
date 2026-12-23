/-
The differential of a regular datum of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Square

/-!
# The complex of a regular datum

The signs over the cylinder count the trajectories with clocks as the differential does, and so the
square of the differential is zero.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.isCount_normalSigns`
* `FurtherProofs.MonopoleKnot.CountedDatum.differential_comp_self`
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

variable (N : CountedDatum)

/-- Trajectories change the degree. -/
theorem parity_of_integralRigid_ne_zero {a b : N.CriticalClass}
    (h : integralRigid N.orientation a b ≠ 0) : N.parity a = N.parity b + 1 :=
  SliceDatum.natCast_framing N.orientation h

/-- No trajectory leads back to its critical class. -/
theorem integralRigid_self (a : N.CriticalClass) : integralRigid N.orientation a a = 0 := by
  by_contra h
  simpa using N.parity_of_integralRigid_ne_zero h

/-- The signs over the cylinder count the trajectories with clocks. -/
theorem isCount_normalSigns :
    N.toSliceDatum.IsCount N.normalSigns.signs fun a b => integralRigid N.orientation a b :=
  N.isRegular.isCount N.hasOfficialSigns_normalSigns N.isCoherent_normalSigns.isInvariant

/-- **The square of the differential** is zero. -/
theorem differential_comp_self : N.differential ∘ₗ N.differential = 0 :=
  N.isRegular.mapOfMatrix_comp_self N.hasOfficialSigns_normalSigns (fun _ _ => rfl)
    N.isCount_normalSigns N.integralRigid_self N.isCoherent_normalSigns

end FurtherProofs.MonopoleKnot.CountedDatum
