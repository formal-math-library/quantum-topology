/-
The two twists and the morphism of an S-move on the torus with one hole.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The morphism of an S-move

On the torus with one round hole the band shear is a Dehn twist about the line `y = 1/2`, and its
conjugate by the quarter turn `(x, y) ↦ (-y, x)` one about the line `x = 1/2`.  Both preserve
orientation and fix the hole, so the composite `t_a t_b t_a` is a morphism of the torus.

* `FurtherTheory.SMoveTorus.longitudeTwist`, `seamTwist`: the twists.
* `FurtherTheory.SMoveTorus.isTwistAlong_longitude`, `isTwistAlong_seam`: they are Dehn twists.
* `FurtherTheory.SMoveTorus.sMorphism`, `sMorphism_isRepresentedBy`: the morphism of integer `0`.
-/

open Set Function Metric Topology AlgebraicTopology
open scoped Manifold unitInterval
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-! ### The band shear preserves orientation -/

/-- The translation of the first coordinate by a multiple of the gap of the smoothed step. -/
def gapShift (t : ℝ) : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 where
  toFun q := coordPoint (q 0 + ((t * stepGap (1 / 4) (q 1) : ℝ) : AddCircle (1 : ℝ))) (q 1)
  invFun q := coordPoint (q 0 - ((t * stepGap (1 / 4) (q 1) : ℝ) : AddCircle (1 : ℝ))) (q 1)
  left_inv q := by
    simp only [coordPoint_zero, coordPoint_one, add_sub_cancel_right, coordPoint_eta]
  right_inv q := by
    simp only [coordPoint_zero, coordPoint_one, sub_add_cancel, coordPoint_eta]
  continuous_toFun := continuous_coordPoint ((continuous_apply 0).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul
      ((continuous_stepGap (by norm_num) (by norm_num)).comp (continuous_apply 1)))))
    (continuous_apply 1)
  continuous_invFun := continuous_coordPoint ((continuous_apply 0).sub
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul
      ((continuous_stepGap (by norm_num) (by norm_num)).comp (continuous_apply 1)))))
    (continuous_apply 1)

theorem preserves_gapShift_one :
    (Manifold.FlatTorus.orientation 2).HomeomorphPreserves (Manifold.FlatTorus.orientation 2)
      (gapShift 1) := by
  have hF : Continuous fun p : I × Manifold.FlatTorus 2 => gapShift (p.1 : ℝ) p.2 :=
    continuous_coordPoint (((continuous_apply 0).comp continuous_snd).add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_stepGap (by norm_num) (by norm_num)).comp
          ((continuous_apply 1).comp continuous_snd)))))
      ((continuous_apply 1).comp continuous_snd)
  have h := Surface.homeomorphPreserves_of_isotopy (o := Manifold.FlatTorus.orientation 2)
    (F := fun t : I => gapShift (t : ℝ)) hF
    (Homeomorph.ext fun q => by
      show coordPoint _ _ = q
      simp [coordPoint_eta])
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  simpa using h

/-- An integer matrix of determinant one gives an orientation-preserving homeomorphism. -/
theorem preserves_matrix (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Manifold.FlatTorus.orientation 2).HomeomorphPreserves (Manifold.FlatTorus.orientation 2)
      (matrixDiffeo M).toHomeomorph :=
  Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => (matrixDiffeo M).mdifferentiable (by simp) x)
    fun x _ => preserves_matrixDiffeo M x

/-- The twist about the line `y = 1/2`. -/
def longitudeTwist : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  bandShear (δ := 1 / 4) (by norm_num) (by norm_num)

theorem gapShift_trans_matrix :
    (gapShift 1).trans (matrixDiffeo dehnTwistMatrix).toHomeomorph = longitudeTwist := by
  refine Homeomorph.ext fun q => ?_
  change matrixMap dehnTwistMatrix.1 (coordPoint _ _) = coordPoint _ _
  funext i
  show ∑ j, dehnTwistMatrix.1 i j • coordPoint _ _ j = _
  fin_cases i <;> simp [Fin.sum_univ_two, dehnTwistMatrix, coordPoint, add_comm, add_left_comm]

theorem preserves_longitudeTwist :
    oneHoled.surface.orientation.HomeomorphPreserves oneHoled.surface.orientation longitudeTwist :=
  gapShift_trans_matrix ▸ preserves_gapShift_one.trans_of_isInteriorPoint
    (preserves_matrix dehnTwistMatrix) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The matrix of the quarter turn `(x, y) ↦ (-y, x)`. -/
def turnMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The quarter turn of the torus. -/
def turn : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  (matrixDiffeo turnMatrix).toHomeomorph

theorem turn_apply (q : Manifold.FlatTorus 2) : turn q = coordPoint (-q 1) (q 0) := by
  change matrixMap turnMatrix.1 q = _
  funext i
  show ∑ j, turnMatrix.1 i j • q j = _
  fin_cases i <;> simp [Fin.sum_univ_two, turnMatrix, coordPoint]

/-- The twist about the line `x = 1/2`. -/
def seamTwist : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  turn.symm.trans (longitudeTwist.trans turn)

theorem preserves_seamTwist :
    oneHoled.surface.orientation.HomeomorphPreserves oneHoled.surface.orientation seamTwist := by
  have h := preserves_matrix turnMatrix
  exact (h.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint (preserves_longitudeTwist.trans_of_isInteriorPoint h
      fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint

/-! ### The bands avoid the hole -/

/-- A coordinate of a point of the closed hole is near `0`. -/
theorem exists_holeDisc_coord {w : ℂ} (hw : ‖w‖ ≤ 1) (i : Fin 2) :
    ∃ t : ℝ, |t| ≤ 1 / 10 ∧ holeDisc w i = (t : AddCircle (1 : ℝ)) := by
  have := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  fin_cases i
  · exact ⟨(-(1 / 10 : ℝ) • w).re, by rw [abs_le]; simp; constructor <;> linarith, rfl⟩
  · exact ⟨(-(1 / 10 : ℝ) • w).im, by rw [abs_le]; simp; constructor <;> linarith, rfl⟩

/-- A number of the band is not congruent to one near `0`. -/
theorem band_ne_near_zero {s t : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) (ht : |t| ≤ 1 / 10) :
    (s : AddCircle (1 : ℝ)) ≠ (t : AddCircle (1 : ℝ)) := by
  intro h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  obtain ⟨h1, h2⟩ := hs
  have ht' := abs_le.1 ht
  have : (0 : ℤ) < k ∧ k < 1 :=
    ⟨by exact_mod_cast (show (0 : ℝ) < k by linarith),
      by exact_mod_cast (show (k : ℝ) < 1 by linarith)⟩
  omega

theorem bandAnnulus_ne_holeDisc {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1)
    (hw : ‖w‖ ≤ 1) : bandAnnulus (1 / 4) z ≠ holeDisc w := fun h => by
  obtain ⟨t, ht, e⟩ := exists_holeDisc_coord hw 1
  have hh := height_mem_of_mem_annulus (δ := 1 / 4) (by norm_num) hz
  norm_num at hh
  refine band_ne_near_zero ⟨?_, ?_⟩ ht ((congrFun h 1).trans e) <;> linarith [hh.1, hh.2]

theorem turn_bandAnnulus_ne_holeDisc {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1)
    (hw : ‖w‖ ≤ 1) : turn (bandAnnulus (1 / 4) z) ≠ holeDisc w := fun h => by
  rw [turn_apply] at h
  obtain ⟨t, ht, e⟩ := exists_holeDisc_coord hw 0
  have hh := height_mem_of_mem_annulus (δ := 1 / 4) (by norm_num) hz
  norm_num at hh
  have h0 : -(bandAnnulus (1 / 4) z 1) = (t : AddCircle (1 : ℝ)) := (congrFun h 0).trans e
  rw [neg_eq_iff_eq_neg, ← AddCircle.coe_neg] at h0
  refine band_ne_near_zero ⟨?_, ?_⟩ (by rwa [abs_neg]) h0 <;> linarith [hh.1, hh.2]

/-! ### The twists -/

theorem longitudeTwist_of_notMem {q : Manifold.FlatTorus 2}
    (hq : q ∉ bandAnnulus (1 / 4) '' (closedBall (0 : ℂ) 2 \ ball 0 1)) : longitudeTwist q = q :=
  bandShear_of_notMem (by norm_num) (by norm_num) hq

theorem seamTwist_of_notMem {q : Manifold.FlatTorus 2}
    (hq : q ∉ (fun z => turn (bandAnnulus (1 / 4) z)) '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :
    seamTwist q = q := by
  obtain ⟨p, rfl⟩ := turn.surjective q
  show turn (longitudeTwist (turn.symm (turn p))) = turn p
  rw [turn.symm_apply_apply]
  exact congrArg turn (longitudeTwist_of_notMem fun ⟨z, hz, e⟩ => hq ⟨z, hz, congrArg turn e⟩)

/-- The band shear is a Dehn twist about the longitude. -/
theorem isTwistAlong_longitude :
    oneHoled.IsTwistAlong (gluing.toFun '' (threeHoledStandard.model ''
      ((fun z : ℂ => (z : OnePoint ℂ)) '' segment ℝ (5 / 2) (7 / 2)))) longitudeTwist := by
  refine ⟨bandAnnulus (1 / 4), continuousOn_bandAnnulus,
    injOn_bandAnnulus (by norm_num) (by norm_num), fun z hz => ?_, fun z hz hmem => ?_, ?_,
    fun z hz => bandShear_bandAnnulus (by norm_num) (by norm_num) hz,
    fun q hq => longitudeTwist_of_notMem hq⟩
  · exact preservesOrientationAt_bandAnnulus (by norm_num)
      fun h => hz.2 (by simp [h])
  · obtain ⟨_, w, hw, e⟩ := mem_iUnion.1 hmem
    exact bandAnnulus_ne_holeDisc hz (mem_closedBall_zero_iff.1 hw) e.symm
  · rw [segment_image]
    exact image_sphere_bandAnnulus

/-- Its conjugate is a Dehn twist about the seam. -/
theorem isTwistAlong_seam :
    oneHoled.IsTwistAlong (gluing.toFun ''
      (threeHoled.disc (threeHoledStandard.order 1) '' sphere 0 1)) seamTwist := by
  refine ⟨fun z => turn (bandAnnulus (1 / 4) z),
    turn.continuous.comp_continuousOn continuousOn_bandAnnulus,
    turn.injective.comp_injOn (injOn_bandAnnulus (by norm_num) (by norm_num)),
    fun z hz => ?_, fun z hz hmem => ?_, ?_, fun z hz => ?_, fun q hq => seamTwist_of_notMem hq⟩
  · have hz0 : z ≠ 0 := fun h => hz.2 (by simp [h])
    exact (preservesOrientationAt_bandAnnulus (by norm_num) hz0).comp_homeomorph
      (continuousAt_bandAnnulus hz0) (preserves_matrix turnMatrix)
  · obtain ⟨_, w, hw, e⟩ := mem_iUnion.1 hmem
    exact turn_bandAnnulus_ne_holeDisc hz (mem_closedBall_zero_iff.1 hw) e.symm
  · refine Eq.trans ?_ seam_image.symm
    show (fun z => turn (bandAnnulus (1 / 4) z)) '' sphere 0 (3 / 2) =
      (coordinateLine 0 : Set (Manifold.FlatTorus 2))
    rw [← image_image (g := turn), image_sphere_bandAnnulus]
    have half : -(((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by norm_num⟩
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      show turn p 0 = _
      rw [turn_apply, coordPoint_zero, show p 1 = _ from hp, half]
    · intro hq
      refine ⟨coordPoint (q 1) (-q 0), ?_, ?_⟩
      · show -q 0 = _
        rw [show q 0 = _ from hq, half]
      · rw [turn_apply, coordPoint_zero, coordPoint_one, neg_neg]
        exact coordPoint_eta q
  · show turn (longitudeTwist (turn.symm (turn _))) = _
    rw [turn.symm_apply_apply]
    exact congrArg turn (bandShear_bandAnnulus (by norm_num) (by norm_num) hz)

theorem longitudeTwist_holeDisc {w : ℂ} (hw : ‖w‖ ≤ 1) :
    longitudeTwist (holeDisc w) = holeDisc w :=
  longitudeTwist_of_notMem fun ⟨_, hz, e⟩ => bandAnnulus_ne_holeDisc hz hw e

theorem seamTwist_holeDisc {w : ℂ} (hw : ‖w‖ ≤ 1) : seamTwist (holeDisc w) = holeDisc w :=
  seamTwist_of_notMem fun ⟨_, hz, e⟩ => turn_bandAnnulus_ne_holeDisc hz hw e

/-- The composite `t_a t_b t_a` respects the hole. -/
theorem isDiscHomeo_twists :
    IsDiscHomeo (_root_.Equiv.refl oneHoled.index)
      ((seamTwist.trans longitudeTwist).trans seamTwist) := by
  refine ⟨(preserves_seamTwist.trans_of_isInteriorPoint preserves_longitudeTwist
    fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint preserves_seamTwist
      fun _ _ => BoundarylessManifold.isInteriorPoint, fun _ w hw => ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  show seamTwist (longitudeTwist (seamTwist (holeDisc w))) = holeDisc w
  rw [seamTwist_holeDisc hw, longitudeTwist_holeDisc hw, seamTwist_holeDisc hw]

/-- **The morphism of the S-move**, of integer `0`. -/
def sMorphism : Morphism oneHoled oneHoled where
  perm := _root_.Equiv.refl _
  isotopyClass := Quot.mk _ ⟨(seamTwist.trans longitudeTwist).trans seamTwist, isDiscHomeo_twists⟩
  weight := 0

theorem sMorphism_isRepresentedBy :
    sMorphism.IsRepresentedBy ((seamTwist.trans longitudeTwist).trans seamTwist) :=
  ⟨isDiscHomeo_twists, rfl⟩

end FurtherTheory.SMoveTorus

end
