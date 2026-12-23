/-
The spectral flow between the extended Hessians at two pairs on a slice.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Density
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# The flow between two pairs

The extended Hessians at the pairs on a slice are operators of Dirac type which differ by bounded
terms.  The spectral flow between two of them is the number by which the dimension of a space of
monopoles changes with the limit at an end.  Between gauge transforms it is the change of the
functional.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.flow x y`: the flow.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.flow_add`: the flows form a cocycle.
* `FurtherProofs.MonopoleKnot.SliceDatum.flow_gaugeField`: gauge transforms.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer Module
open FarTopology.InstantonClosed
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

open Classical in
/-- The part of order zero of the extended Hessian at the pair `x`. -/
def zeroPart (x : MonopoleFloer.Field D.Slice) :
    Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame) :=
  if hx : IsSmoothField x then
    (exists_isZeroPart_sliceOperator D.contMDiff_field D.field_ne_zero D.isTame
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
      D.isTame.smooth hx).choose
  else 0

/-- The spectral flow from the extended Hessian at `x` to that at `y`. -/
def flow (x y : MonopoleFloer.Field D.Slice) : ℤ :=
  boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
    (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart x) (D.zeroPart y)

variable {D} {x y z : MonopoleFloer.Field D.Slice}

theorem isZeroPart_zeroPart (hx : IsSmoothField x) :
    IsZeroPart sliceSymbol (D.zeroPart x) (sliceOperator (he := D.isLocalFrameOn)
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
      D.isTame.smooth hx) := by
  rw [zeroPart, dif_pos hx]
  exact (exists_isZeroPart_sliceOperator D.contMDiff_field D.field_ne_zero D.isTame _ _
    hx).choose_spec

theorem zeroPart_mem_symmOps (hx : IsSmoothField x) : D.zeroPart x ∈ symmOps _ := by
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero D.isTame
  exact (isZeroPart_zeroPart hx).mem_symmOps isCliffordSystem_sliceSymbol
    (isSymmetric_sliceOperator _ _ hx hL)

/-- **The flows form a cocycle.** -/
theorem flow_add (hx : IsSmoothField x) (hy : IsSmoothField y) (hz : IsSmoothField z) :
    D.flow x y + D.flow y z = D.flow x z := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  exact boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
    (zeroPart_mem_symmOps hx) (zeroPart_mem_symmOps hy) (zeroPart_mem_symmOps hz)

theorem flow_self (hx : IsSmoothField x) : D.flow x x = 0 := by
  have h := flow_add hx hx hx
  omega

/-- **The flow to a gauge transform** is the change of the functional, up to a factor. -/
theorem flow_gaugeField {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (hx : IsSmoothField x) :
    2 * Real.pi ^ 2 * D.flow x (gaugeField D.isLocalFrameOn D.field g x) =
      D.functional (gaugeField D.isLocalFrameOn D.field g x) - D.functional x := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hx' := isSmoothField_gaugeField hn hg hx
  let o : Manifold.Orientation (𝓡 3) D.Slice :=
    { toFun := fun y => ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun y => D.isLocalFrameOn.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (D.isLocalFrameOn.contMDiffOn i)).continuous }
  have h := boundedFlow_gaugeField (o := o) ⟨D.frame, D.isLocalFrameOn, fun _ => rfl⟩
    D.contMDiff_field D.field_ne_zero D.isTame hg hx hn D.isTame.smooth hx'
    (isZeroPart_zeroPart hx) (isZeroPart_zeroPart hx')
  refine h.trans ?_
  rw [functional, functional, D.isTame.exists_gradient.choose_spec.1 g hg x hx]
  ring

end FurtherProofs.MonopoleKnot.SliceDatum
