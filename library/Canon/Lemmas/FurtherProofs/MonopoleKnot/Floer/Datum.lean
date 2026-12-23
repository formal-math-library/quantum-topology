/-
The chain complexes of monopole Floer theory of the slices of four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits
import Canon.MonopoleFloer.SuturedHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.MonopoleFloer.IntegralHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Classes

/-!
# The homology of a slice

If the data on a slice are regular, the free group on the classes of allowed monopoles has the
differential of the signed numbers of trajectories.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.differential d`: the differential.
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- Representatives and orientations of the critical classes. -/
abbrev OrientationData : Type :=
  MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation

/-- Trajectories between monopoles are counted with their own signs. -/
theorem integralRigid_eq_signedCount {D : SliceDatum} (d : D.OrientationData)
    (a b : D.CriticalClass) : integralRigid d a b =
      signedCount (rigidTrajectories D.isLocalFrameOn D.field D.perturbation a b)
        (d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
          β.m = 0) a b) :=
  if_neg fun h => a.notMem_stableClasses h.1

/-- The differential of the free group on the critical classes. -/
def differential (d : D.OrientationData) : Module.End ℤ (D.CriticalClass →₀ ℤ) :=
  matrixEndomorphism fun a b => integralRigid d a b

end SliceDatum

end FurtherProofs.MonopoleKnot
