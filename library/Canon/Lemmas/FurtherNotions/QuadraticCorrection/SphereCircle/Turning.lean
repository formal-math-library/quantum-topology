/-
The almost complex structure of the product of the 2-sphere and the disc.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pullback
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Filling

/-!
# An almost complex structure on `S² × D²`

At the point `(y, d)` of `S² × D²`, a domain of the quaternions, the left multiplication by the unit
imaginary quaternion `y` is a complex structure of the tangent space.

## Main definitions

* `FurtherNotions.SphereDisc.IsTurning`: the almost complex structure is this one.

## Main results

* `FurtherNotions.SphereDisc.exists_isTurning`: it exists.
-/

open Set Function
open FloerAnalysis FloerAnalysis.FlatHalfSpace FloerAnalysis.QuaternionModel
open Kirby.UnknotZeroTrace (coords)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The almost complex structure `J` of `S² × D²` is at every point `(y, d)` the left multiplication
by the quaternion `y`, read in `ℝ⁴`. -/
def IsTurning (S : AlmostComplexPair orientation) : Prop :=
  S.punctures = ∅ ∧ ∀ (x : Filling) (v : TangentSpace (𝓡∂ 4) x),
    mfderiv (𝓡∂ 4) (𝓡 4) place x (S.J x v) =
      mulUnit (fun i => (toFilling.symm x).1.1 i) (mfderiv (𝓡∂ 4) (𝓡 4) place x v)

/-- The place of `S² × D²` in the half-space without its axis. -/
def halfPlace (x : Filling) : punctured :=
  ⟨⟨place x, by
    have h := (abs_le.1 (abs_coord_le (toFilling.symm x).2 0)).1
    show 0 ≤ 2 + (toFilling.symm x).2.val 0
    linarith⟩, by
    obtain ⟨h, h0⟩ := norm_imagPart_place (toFilling.symm x)
    exact norm_ne_zero_iff.1 (h.trans_ne h0.ne')⟩

/-- The place in the half-space without its axis is smooth. -/
theorem contMDiff_halfPlace : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ halfPlace := fun x => by
  have hc : Continuous fun x => (halfPlace x).1 := contMDiff_place.continuous.subtype_mk _
  refine (Manifold.contMDiffAt_iff_comp_of_atlas_eq (atlas_eq punctured)
    (hc.subtype_mk _).continuousAt).2 ?_
  refine contMDiffAt_iff_target.2 ⟨hc.continuousAt, ?_⟩
  exact contMDiff_place x

/-- The differential of the place in the half-space is that of the place in `ℝ⁴`. -/
theorem mfderiv_halfPlace (x : Filling) (v : TangentSpace (𝓡∂ 4) x) :
    mfderiv (𝓡∂ 4) (𝓡∂ 4) halfPlace x v = mfderiv (𝓡∂ 4) (𝓡 4) place x v := by
  have h : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) halfPlace x (mfderiv (𝓡∂ 4) (𝓡 4) place x) := by
    refine ⟨contMDiff_halfPlace.continuous.continuousAt, ?_⟩
    have h := (contMDiff_place.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.2
    have e : writtenInExtChartAt (𝓡∂ 4) (𝓡∂ 4) x halfPlace =
        writtenInExtChartAt (𝓡∂ 4) (𝓡 4) x place := by
      funext z
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        Function.comp_apply, atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) (halfPlace x))]
      rfl
    rwa [e]
  exact congrArg (fun D => D v) h.mfderiv

/-- The place in the half-space without its axis preserves orientation. -/
theorem preserves_halfPlace :
    orientation.Preserves (FlatHalfSpace.orientation punctured) halfPlace := fun x => by
  obtain ⟨A, hA, h⟩ := preserves_place x
  exact ⟨A, fun v => (hA v).trans (mfderiv_halfPlace x v).symm, h⟩

/-- The direction of a point of `S² × D²` is its point of the sphere. -/
theorem direction_halfPlace (x : Filling) :
    direction (halfPlace x) = fun i => (toFilling.symm x).1.1 i := by
  obtain ⟨h, h0⟩ := norm_imagPart_place (toFilling.symm x)
  funext i
  show imagPart (placeVec (coords (toFilling.symm x))) i /
    ‖imagPart (placeVec (coords (toFilling.symm x)))‖ = _
  rw [h, imagPart_placeVec]
  exact mul_div_cancel_left₀ _ h0.ne'

/-- **The left multiplication by the point of the sphere is an almost complex structure** of
`S² × D²` that induces the orientation of `ℝ⁴`. -/
theorem exists_isTurning : ∃ S, IsTurning S := by
  let S₀ : AlmostComplexPair (FlatHalfSpace.orientation punctured) :=
    { punctures := ∅
      isInterior := by simp
      J := field direction
      eq_zero := by simp
      isAlmostComplex := ⟨(continuous_field continuous_direction).continuousOn, fun _ _ x _ =>
        ⟨mulUnit_sq (direction_norm x), orientation_field direction x⟩⟩ }
  have hi : Injective halfPlace := fun x y h =>
    place_injective (congrArg (fun p : punctured => p.1.1) h)
  refine ⟨S₀.pullback preserves_halfPlace hi contMDiff_halfPlace fun y hy => ?_, ?_, fun x v => ?_⟩
  · exact absurd hy (Finset.notMem_empty _)
  · exact Finset.preimage_empty
  · have h := mfderiv_pullbackJ preserves_halfPlace S₀.J x v
    rw [mfderiv_halfPlace, mfderiv_halfPlace] at h
    refine h.trans ?_
    show mulUnit (direction (halfPlace x)) _ = _
    rw [direction_halfPlace]

end FurtherNotions.SphereDisc

end
