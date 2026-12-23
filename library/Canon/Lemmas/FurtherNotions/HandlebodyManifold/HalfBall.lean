/-
The half-space of dimension four as the closed ball without a point of its boundary.
-/
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherNotions.CompressionBody.Polar
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace

/-!
# The half-space and the ball

An inversion with centre on the unit sphere of `ℝ⁴` carries a half-space onto the closed unit ball
without the centre.  On the boundary of the half-space, which is space, it is the inverse of the
stereographic projection.

## Main definitions

* `FurtherNotions.RelativeHandlebody.toBall`: the map of the half-space into the ball, and
  `FurtherNotions.RelativeHandlebody.ofBall`: its inverse.

## Main results

* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorph_toBall`,
  `FurtherNotions.RelativeHandlebody.preservesAt_toBall`: it is a local diffeomorphism, which reverses
  the orientation of `ℝ⁴`.
* `FurtherNotions.RelativeHandlebody.toBall_behind_zero`: it is the inverse of the stereographic
  projection on the boundary.
-/

open Set Function Metric Module FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The pole of the unit sphere. -/
def pole : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 3 1

/-- The inversion with the centre `pole` that carries the unit sphere to a hyperplane. -/
def poleInvert (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanGeometry.inversion pole √2 y

/-- The pole lies on the unit sphere. -/
theorem norm_pole : ‖pole‖ = 1 := by
  simp [pole]

/-- The inversion by a formula. -/
theorem poleInvert_eq (y : EuclideanSpace ℝ (Fin 4)) :
    poleInvert y = (2 / ‖y - pole‖ ^ 2) • (y - pole) + pole := by
  rw [poleInvert, EuclideanGeometry.inversion, dist_eq_norm, div_pow, Real.sq_sqrt zero_le_two]
  rfl

/-- The inversion is an involution. -/
theorem poleInvert_poleInvert (y : EuclideanSpace ℝ (Fin 4)) : poleInvert (poleInvert y) = y :=
  EuclideanGeometry.inversion_inversion _ (by simp) _

/-- Only the pole goes to the pole. -/
theorem poleInvert_eq_pole_iff {y : EuclideanSpace ℝ (Fin 4)} : poleInvert y = pole ↔ y = pole :=
  EuclideanGeometry.inversion_eq_center (by simp)

/-- The inversion carries the half-space `y₃ ≤ 0` to the ball. -/
theorem norm_sq_poleInvert {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ pole) :
    ‖poleInvert y‖ ^ 2 = 1 + 4 * y 3 / ‖y - pole‖ ^ 2 := by
  have h : ‖y - pole‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have h1 : inner ℝ (y - pole) pole = y 3 - 1 := by
    simp [pole, EuclideanSpace.inner_single_right]
  rw [poleInvert_eq, norm_add_sq_real, norm_smul, real_inner_smul_left, h1, norm_pole,
    Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- The inversion is smooth off the pole. -/
theorem contDiffAt_poleInvert {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ pole) :
    ContDiffAt ℝ ∞ poleInvert y :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy

/-- The inversion reverses the orientation. -/
theorem det_fderiv_poleInvert_neg {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ pole) :
    (fderiv ℝ poleInvert y).det < 0 := by
  have hc : (0 : ℝ) < (√2 / dist y pole) ^ 2 := by
    have := dist_pos.2 hy
    positivity
  have h : fderiv ℝ poleInvert y = _ := (EuclideanGeometry.hasFDerivAt_inversion hy).fderiv
  rw [h]
  change LinearMap.det ((√2 / dist y pole) ^ 2 • ((ℝ ∙ (y - pole))ᗮ.reflection).toLinearMap) < 0
  rw [LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (sub_ne_zero.2 hy)]
  have := pow_pos hc (finrank ℝ (EuclideanSpace ℝ (Fin 4)))
  linarith

/-- The rotation `(w, p) ↦ (p, -w)` of `ℝ⁴`. -/
def roll : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 1, y 2, y 3, -y 0]
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c y => by
        ext i
        fin_cases i <;> simp
      invFun := fun y => !₂[-y 3, y 0, y 1, y 2]
      left_inv := fun y => by
        ext i
        fin_cases i <;> simp
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp }

/-- The rotation preserves the orientation. -/
theorem det_roll : (roll : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).det = 1 := by
  have h := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (roll : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap
  refine h.symm.trans ?_
  have h1 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (roll : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap =
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [roll]
  rw [h1]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The half-space is carried off the pole. -/
theorem roll_ne_pole (x : EuclideanHalfSpace 4) : roll x.1 ≠ pole := fun h => by
  have h1 : -x.1 0 = 1 := by simpa [roll, pole] using congrArg (fun y => y 3) h
  have h2 : 0 ≤ x.1 0 := x.2
  linarith

/-- The half-space, turned and inverted, lies in the ball. -/
theorem norm_poleInvert_roll_le (x : EuclideanHalfSpace 4) : ‖poleInvert (roll x.1)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_poleInvert (roll_ne_pole x)]
  have h1 : roll x.1 3 = -x.1 0 := rfl
  have h2 : 0 ≤ x.1 0 := x.2
  rw [h1]
  have h3 : 4 * -x.1 0 / ‖roll x.1 - pole‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- The half-space as the ball without the pole. -/
def toBall (x : EuclideanHalfSpace 4) : UnitBall.Pt :=
  UnitBall.retract (poleInvert (roll x.1))

/-- The place of the point in the ball. -/
theorem val_toBall (x : EuclideanHalfSpace 4) : UnitBall.val (toBall x) = poleInvert (roll x.1) :=
  UnitBall.coe_retract (norm_poleInvert_roll_le x)

/-- The point of the half-space that goes to a given point of the ball off the pole. -/
def ofBall (p : UnitBall.Pt) : EuclideanHalfSpace 4 :=
  behind (split (roll.symm (poleInvert (UnitBall.val p)))).2
    (roll.symm (poleInvert (UnitBall.val p)) 0)

/-- The place of the point in the half-space. -/
theorem val_ofBall {p : UnitBall.Pt} (hp : UnitBall.val p ≠ pole) :
    (ofBall p).1 = roll.symm (poleInvert (UnitBall.val p)) := by
  have h1 : poleInvert (UnitBall.val p) ≠ pole := poleInvert_eq_pole_iff.not.2 hp
  have h2 := norm_sq_poleInvert h1
  rw [poleInvert_poleInvert] at h2
  have h3 : ‖UnitBall.val p‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 (UnitBall.norm_val_le p)
  have h4 : 0 < ‖poleInvert (UnitBall.val p) - pole‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h1))
  have h5 : poleInvert (UnitBall.val p) 3 ≤ 0 := by
    have h6 : 4 * poleInvert (UnitBall.val p) 3 / ‖poleInvert (UnitBall.val p) - pole‖ ^ 2 ≤ 0 := by
      linarith
    rw [div_nonpos_iff] at h6
    rcases h6 with h6 | h6
    · linarith
    · linarith
  have h7 : 0 ≤ roll.symm (poleInvert (UnitBall.val p)) 0 := neg_nonneg.2 h5
  refine split.injective ?_
  rw [ofBall, behind, split.apply_symm_apply, abs_of_nonneg h7]
  rfl

/-- No point of the half-space goes to the pole. -/
theorem toBall_ne_pole (x : EuclideanHalfSpace 4) : UnitBall.val (toBall x) ≠ pole := by
  rw [val_toBall]
  exact poleInvert_eq_pole_iff.not.2 (roll_ne_pole x)

/-- The two maps are inverse to each other on the half-space. -/
theorem ofBall_toBall (x : EuclideanHalfSpace 4) : ofBall (toBall x) = x :=
  Subtype.ext (by
    rw [val_ofBall (toBall_ne_pole x), val_toBall, poleInvert_poleInvert, roll.symm_apply_apply])

/-- The two maps are inverse to each other on the ball without the pole. -/
theorem toBall_ofBall {p : UnitBall.Pt} (hp : UnitBall.val p ≠ pole) : toBall (ofBall p) = p :=
  UnitBall.val_injective (by
    rw [val_toBall, val_ofBall hp, roll.apply_symm_apply, poleInvert_poleInvert])

/-- The half-space is carried into the ball smoothly. -/
theorem contMDiff_toBall : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ toBall := by
  have h : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun x : EuclideanHalfSpace 4 => poleInvert (roll x.1) :=
    fun x => (contDiffAt_poleInvert (roll_ne_pole x)).contMDiffAt.comp x
      ((roll.contDiff.contMDiff.comp contMDiff_val_halfSpace) x)
  exact UnitBall.contMDiffOn_retract.comp_contMDiff h fun x =>
    mem_closedBall_zero_iff.2 (norm_poleInvert_roll_le x)

/-- The ball off the pole is carried into the half-space smoothly. -/
theorem contMDiffAt_ofBall {p : UnitBall.Pt} (hp : UnitBall.val p ≠ pole) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ ofBall p := by
  refine isSmoothDomain_halfSpace.lift _ ofBall p ?_
  have h : ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞
      (fun p => roll.symm (poleInvert (UnitBall.val p))) p :=
    roll.symm.contDiff.contMDiff.contMDiffAt.comp p
      ((contDiffAt_poleInvert hp).contMDiffAt.comp p (UnitBall.contMDiff_val p))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun UnitBall.contMDiff_val.continuous continuous_const).mem_nhds hp]
    with q hq using val_ofBall hq

/-- The half-space is carried into the ball by a local diffeomorphism. -/
theorem isLocalDiffeomorph_toBall : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ toBall := fun x =>
  isLocalDiffeomorphAt_of_invOn (g := ofBall) (V := {p | UnitBall.val p ≠ pole}) isOpen_univ
    (isOpen_ne_fun UnitBall.contMDiff_val.continuous continuous_const) contMDiff_toBall.contMDiffOn
    (fun _ hp => (contMDiffAt_ofBall hp).contMDiffWithinAt) (fun x _ => toBall_ne_pole x)
    (fun _ _ => mem_univ _) ⟨fun x _ => ofBall_toBall x, fun _ hp => toBall_ofBall hp⟩ (mem_univ x)

/-- It reverses the orientation of `ℝ⁴`. -/
theorem preservesAt_toBall (x : EuclideanHalfSpace 4) :
    (Manifold.Orientation.ofModel (𝓡∂ 4) (-(Manifold.Orientation.euclidean 4).toFun 0)).PreservesAt
      UnitBall.orientation toBall x := by
  have hF : HasFDerivAt (poleInvert ∘ roll) ((fderiv ℝ poleInvert (roll x.1)).comp
      (roll : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) x.1 :=
    ((contDiffAt_poleInvert (roll_ne_pole x)).differentiableAt (by simp)).hasFDerivAt.comp x.1
      roll.hasFDerivAt
  have h1 : (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      (poleInvert ∘ roll) x.1 := by
    refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
    rw [hF.fderiv]
    refine (Manifold.Orientation.basisFun_det_apply_single
      ((fderiv ℝ poleInvert (roll x.1)).comp (roll : EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 4))).toLinearMap).trans_lt ?_
    refine (LinearMap.det_comp _ _).trans_lt ?_
    have h2 := det_fderiv_poleInvert_neg (roll_ne_pole x)
    have h3 := det_roll
    exact (congrArg _ h3).trans_lt (by rwa [mul_one])
  have h4 : (Manifold.Orientation.ofModel (𝓡∂ 4)
      (-(Manifold.Orientation.euclidean 4).toFun 0)).PreservesAt (-Manifold.Orientation.euclidean 4)
        (fun x : EuclideanHalfSpace 4 => x.1) x := by
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · rw [mfderiv_val_halfSpace]
      rfl
    · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
        (Manifold.Orientation.map_refl_apply _)
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ _) ?_
    ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_toBall x).mdifferentiableAt (by simp))
  have h5 := (Manifold.Orientation.preservesAt_neg_left_iff.2 h1).comp h4
    hF.differentiableAt.mdifferentiableAt
    ((contMDiff_val_halfSpace (k := 1) x).mdifferentiableAt one_ne_zero)
  exact h5.congr_of_eventuallyEq (.of_forall fun x => (val_toBall x).symm)

/-- On the boundary it is the inverse of the stereographic projection. -/
theorem toBall_behind_zero (p : Space) :
    toBall (behind p 0) = UnitBall.retract (Knot.stereoInv p) := by
  refine congrArg UnitBall.retract ?_
  have h1 : roll (behind p 0).1 = !₂[p 0, p 1, p 2, 0] := by
    ext i
    fin_cases i <;> simp [roll, behind, split]
  have h2 : ‖(!₂[p 0, p 1, p 2, 0] : EuclideanSpace ℝ (Fin 4)) - pole‖ ^ 2 = ‖p‖ ^ 2 + 1 := by
    simp [pole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [h1, poleInvert_eq, h2, Knot.stereoInv_coe]
  have h3 : ‖p‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [pole, Knot.stereoVec] <;> field_simp
  ring

end FurtherNotions.RelativeHandlebody

end
