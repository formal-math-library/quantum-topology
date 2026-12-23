/-
Trajectories of regular data: the dimensions of their moduli spaces.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Dimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Unobstructed

/-!
# Trajectories of regular data

For regular data on a slice the trajectories between monopoles have no obstructions.  So the
dimension of a moduli space of trajectories is the spectral flow between the ends, and it is
positive for trajectories that move.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.eq_zero_of_isObstruction`: no obstructions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.hasDimension_iff`: the dimension.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.flow_pos`: trajectories that move.
-/

open scoped Manifold ContDiff
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsRegular

variable {D : SliceDatum} (hD : D.IsRegular) {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
include hD hx hy hz

/-- **Trajectories of regular data** have no obstructions. -/
theorem eq_zero_of_isObstruction {k : ℝ → MonopoleFloer.Field D.Slice}
    (hk : IsObstruction D.isLocalFrameOn D.field D.perturbation z k) : k = 0 := by
  obtain ⟨a, ha⟩ := hx.exists_isRepresentedBy
  obtain ⟨b, hb⟩ := hy.exists_isRepresentedBy
  have h1 := (hD.isRegular a b _ (SliceDatum.isTrajectory_iff.2 ⟨x, y, z, ha, hb, hz, rfl⟩)).2
    fun h => a.notMem_stableClasses h.1
  exact IsRegularLine.eq_zero_of_isObstruction D.contMDiff_field D.field_ne_zero D.isTame
    ((isRegularWithin_univ_iff D.contMDiff_field D.field_ne_zero D.isTame hz hx.toIsMonopole
      hy.toIsMonopole).1 h1) hx.smooth hy.smooth (isSmoothField_slice hz.smooth) hk

/-- **The dimension of the moduli space** is the flow. -/
theorem hasDimension_iff {n : ℕ} : HasDimension D.isLocalFrameOn D.field D.perturbation
    (fun t => blowUp D.frame (z t)) n ↔ n = D.flow x y :=
  hz.hasDimension_iff D.contMDiff_field D.field_ne_zero D.isTame
    (hD.isNondegenerate hx.toIsMonopole) (hD.isNondegenerate hy.toIsMonopole)
    (fun _ => hD.eq_zero_of_isObstruction hx hy hz) (isZeroPart_zeroPart hx.smooth)
    (isZeroPart_zeroPart hy.smooth)

/-- **Trajectories that move have a positive dimension.** -/
theorem flow_pos (h : ∃ t, z t ≠ z 0) : 0 < D.flow x y :=
  hz.boundedFlow_pos D.contMDiff_field D.field_ne_zero D.isTame
    (hD.isNondegenerate hx.toIsMonopole) (hD.isNondegenerate hy.toIsMonopole)
    (fun _ => hD.eq_zero_of_isObstruction hx hy hz) h (isZeroPart_zeroPart hx.smooth)
    (isZeroPart_zeroPart hy.smooth)

end FurtherProofs.MonopoleKnot.SliceDatum.IsRegular
