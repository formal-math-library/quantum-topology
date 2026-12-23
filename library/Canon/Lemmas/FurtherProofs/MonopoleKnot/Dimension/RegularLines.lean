/-
Data whose trajectories between the allowed monopoles are regular.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular

/-!
# Regular trajectories between monopoles

For torsion classes there are reducible zeros, and trajectories from monopoles may end there, so the
data are not regular.  The trajectories between the monopoles can be regular, and this is all one
needs to orient them.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasRegularLines D`: the trajectories between the allowed
  monopoles are regular.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasRegularLines`: small generic perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasRegularLines.eq_zero_of_isObstruction`: trajectories
  have no obstructions.
-/

open MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The functional is Morse, and the trajectories between the allowed monopoles are regular. -/
structure HasRegularLines (D : SliceDatum) : Prop where
  isMorse : IsMorse D.isLocalFrameOn D.field D.perturbation univ
  isRegular (a b : D.CriticalClass) :
    MonopoleFloer.IsRegular D.isLocalFrameOn D.field D.perturbation a b

variable {D : SliceDatum}

theorem IsRegular.hasRegularLines (hD : D.IsRegular) : D.HasRegularLines :=
  ⟨hD.isMorse, hD.isRegular⟩

/-- **Admissible perturbations** have regular trajectories between monopoles. -/
theorem hasRegularLines
    (h : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) : D.HasRegularLines :=
  ⟨isMorse_of_isNondegenerate D.contMDiff_field D.field_ne_zero D.isTame h.1, fun a b => h.2.1 a b⟩

namespace HasRegularLines

variable (hD : D.HasRegularLines) {x y : MonopoleFloer.Field D.Slice}

include hD

theorem isNondegenerate (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x) :
    D.IsNondegenerate x :=
  ⟨hx, hx.isNondegenerate_of_isMorseAt D.contMDiff_field D.field_ne_zero D.isTame
    (hD.isMorse.isMorseAt x (mem_univ x) hx.toIsStationary)⟩

/-- **Trajectories between monopoles** have no obstructions. -/
theorem eq_zero_of_isObstruction (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {k : ℝ → MonopoleFloer.Field D.Slice}
    (hk : IsObstruction D.isLocalFrameOn D.field D.perturbation z k) : k = 0 := by
  obtain ⟨a, ha⟩ := hx.exists_isRepresentedBy
  obtain ⟨b, hb⟩ := hy.exists_isRepresentedBy
  have h1 := (hD.isRegular a b _ (SliceDatum.isTrajectory_iff.2 ⟨x, y, z, ha, hb, hz, rfl⟩)).2
    fun h => a.notMem_stableClasses h.1
  exact IsRegularLine.eq_zero_of_isObstruction D.contMDiff_field D.field_ne_zero D.isTame
    ((isRegularWithin_univ_iff D.contMDiff_field D.field_ne_zero D.isTame hz hx.toIsMonopole
      hy.toIsMonopole).1 h1) hx.smooth hy.smooth (isSmoothField_slice hz.smooth) hk

end HasRegularLines

end FurtherProofs.MonopoleKnot.SliceDatum
