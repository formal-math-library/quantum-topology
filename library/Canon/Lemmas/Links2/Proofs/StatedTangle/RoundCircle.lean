/-
The round circle over the half-plane is a trivial loop.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Published2.StatedSkein.Pictures

/-!
# The round circle over the half-plane

The proofs on stated skein algebras use the round circle `Canon.Skein.smallCircleStated` in the
thickened half-plane as their trivial loop.  The flat band along it is a trivial loop of the
official kind, for both orientations of the half-plane.

## Main results

* `Published2.Links.StatedTangle.isBandsOf_smallCircleStated`: the flat band runs along the circle.
* `Published2.Links.StatedTangle.isTrivialLoop_roundLoop`: the flat band is a trivial loop.
* `Published2.Links.StatedTangle.exists_isTrivialLoop_smallCircleStated`: both together.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge Skein.HalfPlaneBand
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- A small ball in space about the point at height `1 / 2`. -/
def smallBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • p + (1 / 2 : ℝ) • EuclideanSpace.single 2 1

theorem isOrientedBall_smallBall :
    IsOrientedBall (Manifold.Orientation.euclidean 3) smallBall := by
  have hc : ContDiff ℝ ∞ smallBall := (contDiff_id.const_smul _).add contDiff_const
  refine ⟨hc.contMDiff, fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun p _ q _ h => smul_right_injective _ (by norm_num : (1 / 3 : ℝ) ≠ 0) (add_right_cancel h)⟩
  have hf : fderiv ℝ smallBall z =
      (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (((hasFDerivAt_id z).const_smul (1 / 3 : ℝ)).add_const _).fderiv
  rw [hf, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- A coordinate ball of the thickened half-plane about the round circle. -/
def roundBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  halfPlaneBall (smallBall p)

theorem isOrientedBall_roundBall : IsOrientedBall
    (thickenedOrientation HalfPlaneBand.halfPlaneOrientation) roundBall :=
  isOrientedBall_smallBall.comp isOrientedBall_halfPlaneBall.1 injective_halfPlaneBall
    isOrientedBall_halfPlaneBall.2.1

theorem injective_roundBall : Function.Injective roundBall := fun _ _ h =>
  smul_right_injective _ (by norm_num : (1 / 3 : ℝ) ≠ 0)
    (add_right_cancel (injective_halfPlaneBall h))

/-- The flat band along the round circle. -/
theorem isBandFamily_roundBall :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) p => roundBall (tiltedBand 0 p) :=
  (isBandFamily_tiltedBand 0).comp_of_preserves isOrientedBall_roundBall.1 injective_roundBall
    isOrientedBall_roundBall.2.1

/-- The flat band along the round circle as a stated tangle. -/
def roundLoop : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  linkTangle _ _ isBandFamily_roundBall

/-- The flat band along the round circle is a trivial loop. -/
theorem isTrivialLoop_roundLoop (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    StatedSkein.IsTrivialLoop o roundLoop := by
  have h : roundLoop.1.1 = roundBall '' standardAnnulus :=
    (bandSet_comp roundBall fun _ : Fin 1 => tiltedBand 0).trans
      (congrArg _ bandSet_tiltedBand_zero)
  rcases Manifold.Orientation.eq_or_eq_neg o HalfPlaneBand.halfPlaneOrientation with rfl | rfl
  · exact ⟨roundBall, isOrientedBall_roundBall, disjoint_empty _, h.trans (empty_union _).symm, rfl⟩
  · refine ⟨roundBall ∘ crossingMirror, IsOrientedBall.comp_crossingMirror ?_, disjoint_empty _,
      h.trans ?_, rfl⟩
    · rw [thickenedOrientation, Manifold.Orientation.neg_prod, Manifold.Orientation.neg_neg]
      exact isOrientedBall_roundBall
    · rw [image_comp, image_crossingMirror_standardAnnulus]
      exact (empty_union _).symm

/-- Space is carried into the thickened half-plane in the same way, up to a change of heights. -/
theorem spaceToThickening_eq (p : EuclideanSpace ℝ (Fin 3)) :
    spaceToThickening p = halfPlaneBall ((1 / 2 : ℝ) • EuclideanSpace.single 2 1 +
      !₂[p 0, p 1, 1 / 2 * p 2]) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (expChart (Canon.Skein.planePoint p)).1 = (HalfPlaneBand.pt _ _).val
    rw [val_expChart, HalfPlaneBand.pt_val, max_eq_left (Real.exp_pos _).le]
    simp [Canon.Skein.planePoint]
  · simp [spaceToThickening, halfPlaneBall]

/-- The flat band stays at the height `1 / 2`. -/
theorem mfderiv_roundBall_snd (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun p => roundBall (tiltedBand 0 p)) p v : Vec3).2 =
      0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel
      (fun p => roundBall (tiltedBand 0 p)) p :=
    (isBandFamily_roundBall.1 0).mdifferentiable (by simp) p
  have h := mfderiv_comp p (mdifferentiableAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))) hd
  have hc : Prod.snd ∘ (fun p => roundBall (tiltedBand 0 p)) = fun _ => (1 / 2 : ℝ) := by
    funext p
    simp [roundBall, smallBall, halfPlaneBall, tiltedBand]
  rw [hc, mfderiv_const, mfderiv_snd] at h
  exact congr($h v).symm

/-- The flat band runs along the round circle of the proofs, whose vertical framing is transversal
to it. -/
theorem isBandsOf_smallCircleStated : IsBandsOf smallCircleStated roundLoop := by
  refine ⟨fun _ p => roundBall (tiltedBand 0 p), fun j => j.elim0,
    isTangleParam_of_isBandFamily isBandFamily_roundBall _, Prod.ext ?_ (funext fun l => ?_),
    fun i t => ⟨?_, fun x y h => ?_⟩, fun j => j.elim0⟩
  · exact (bandSystemSet_fin_zero_right (fun (_ : Fin 1) p => roundBall (tiltedBand 0 p)) _).symm
  · symm
    change _ = (∅ : Set _)
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨j, -⟩
    exact j.elim0
  · change spaceToThickening (Closure.smallCircle.band i t).proj = roundBall (tiltedBand 0 (t, 0))
    rw [spaceToThickening_eq, roundBall, smallBall]
    congr 1
    ext k
    fin_cases k <;> simp [tiltedBand, Closure.smallCircle, Closure.vband, Closure.lift,
      Closure.cn, Closure.sn] <;> ring
  · have h' := congrArg Prod.snd h
    change (1 / 2 : ℝ) = x * (loopVel _ _).2 + y * (loopAcross _ _).2 at h'
    rw [loopVel, loopAcross, mfderiv_roundBall_snd, mfderiv_roundBall_snd] at h'
    norm_num at h'

/-- **The round circle is a trivial loop**: bands which run along the round circle of the proofs are
a trivial loop of the thickened half-plane. -/
theorem exists_isTrivialLoop_smallCircleStated
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      IsBandsOf smallCircleStated T ∧ StatedSkein.IsTrivialLoop o T :=
  ⟨roundLoop, isBandsOf_smallCircleStated, isTrivialLoop_roundLoop o⟩

end Published2.Links.StatedTangle
