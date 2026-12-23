/-
The pair of framings of the 3-sphere which consists of the left-invariant and the right-invariant
frame.
-/
import Canon.Lemmas.Kuperberg.RightFrame
import Canon.Lemmas.Kuperberg.RightPartner
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# The partner of the left-invariant frame of the 3-sphere

The partner of the left-invariant frame `(p i, p j, p k)` of the 3-sphere of unit quaternions is
homotopic to the right-invariant frame `(i p, j p, k p)`.

## Main results

* `Kuperberg.exists_rightPartner_quatFrame`: the partner and its homotopy class.
-/

open Set Metric Module Manifold FurtherProofs.KuperbergFramed Manifold3.KKT
open scoped ContDiff Topology Quaternion

noncomputable section

namespace Kuperberg

/-- The conjugate of the quaternion `x`. -/
def conjQuaternion (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] := ⟨x 0, -x 1, -x 2, -x 3⟩

/-- The quaternion which turns the frame at the point `x` of the sphere. -/
def sphereQuaternion (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] :=
  ⟨1 + x 3 - s ^ 2 * (1 - x 3), -(2 * s * x 2), 2 * s * x 1, 2 * s * x 0⟩

/-- In the chart it is a multiple of the quaternion there. -/
theorem sphereQuaternion_equatorChartMap (s : ℝ) (v : VecThree) :
    sphereQuaternion s (equatorChartMap v) =
      (8 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)) • partnerQuaternion s v := by
  have hD := (equatorChartDen_pos v).ne'
  ext
  · change 1 + equatorChartMap v 3 - s ^ 2 * (1 - equatorChartMap v 3) =
      _ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - s ^ 2 / 4)
    rw [equatorChartMap_apply_three]
    field_simp
    ring
  · change -(2 * s * equatorChartMap v 2) = _ * -(s * v 0)
    rw [equatorChartMap_apply_two]
    field_simp
    ring
  · change 2 * s * equatorChartMap v 1 = _ * (s * v 1)
    rw [equatorChartMap_apply_one]
    field_simp
    ring
  · change 2 * s * equatorChartMap v 0 = _ * -(s * v 2)
    rw [equatorChartMap_apply_zero]
    field_simp
    ring

/-- The right-invariant frame is the left-invariant one, turned. -/
theorem rightQuatFrame_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (w : VecThree) :
    rightQuatFrame p w = quatFrame p (quaternionTurn (conjQuaternion p) w) := by
  refine congrArg (quatFrame p) ?_
  have e0 : (conjQuaternion p).re = (p : EuclideanSpace ℝ (Fin 4)) 0 := rfl
  have e1 : (conjQuaternion p).imI = -(p : EuclideanSpace ℝ (Fin 4)) 1 := rfl
  have e2 : (conjQuaternion p).imJ = -(p : EuclideanSpace ℝ (Fin 4)) 2 := rfl
  have e3 : (conjQuaternion p).imK = -(p : EuclideanSpace ℝ (Fin 4)) 3 := rfl
  have h1 : Quaternion.normSq (conjQuaternion p) = 1 := by
    rw [Quaternion.normSq_def', e0, e1, e2, e3]
    linear_combination sum_sq_of_mem_sphere_fin_four p
  rw [quaternionTurn, h1, inv_one, one_smul]
  ext i
  refine (rightTurn_apply p w i).trans ?_
  rw [rotor_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [rightTurnMatrix, e0, e1, e2, e3] <;> ring

/-- The chart covers the sphere without a point. -/
theorem exists_equatorChart_eq_of_lt (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : (p : EuclideanSpace ℝ (Fin 4)) 3 < 1) : ∃ v : VecThree, equatorChart v = p ∧
      4 * (1 - (p : EuclideanSpace ℝ (Fin 4)) 3) * ‖v‖ ^ 2 =
        1 + (p : EuclideanSpace ℝ (Fin 4)) 3 := by
  have hp := sum_sq_of_mem_sphere_fin_four p
  set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4)) with hx
  have h1 : 1 - x 3 ≠ 0 := by linarith
  let v : VecThree := !₂[x 2 / (2 * (1 - x 3)), x 1 / (2 * (1 - x 3)), -x 0 / (2 * (1 - x 3))]
  have hv0 : v 0 = x 2 / (2 * (1 - x 3)) := rfl
  have hv1 : v 1 = x 1 / (2 * (1 - x 3)) := rfl
  have hv2 : v 2 = -x 0 / (2 * (1 - x 3)) := rfl
  have hD : 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1 = 2 / (1 - x 3) := by
    rw [hv0, hv1, hv2]
    field_simp
    linear_combination 4 * hp
  refine ⟨v, Subtype.ext ?_, ?_⟩
  · rw [coe_equatorChart, ← hx]
    ext i
    fin_cases i
    · change equatorChartMap v 0 = x 0
      rw [equatorChartMap_apply_zero, hD, hv2]
      field_simp
      ring
    · change equatorChartMap v 1 = x 1
      rw [equatorChartMap_apply_one, hD, hv1]
      field_simp
      ring
    · change equatorChartMap v 2 = x 2
      rw [equatorChartMap_apply_two, hD, hv0]
      field_simp
      ring
    · change equatorChartMap v 3 = x 3
      have h2 : 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 2 / (1 - x 3) - 1 := by linarith
      rw [equatorChartMap_apply_three, hD, h2]
      field_simp
      ring
  · have h2 : 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 2 / (1 - x 3) - 1 := by linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_right_comm, h2]
    field_simp
    ring

/-- **The partner of the left-invariant frame** of the 3-sphere is homotopic to the right-invariant
frame. -/
theorem exists_rightPartner_quatFrame :
    ∃ G : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      IsFraming (sphereOrientation 3) G ∧
      (∀ p, p ∉ equatorChart '' ball 0 1 → G p = quatFrame p) ∧
      (∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a → G (equatorChart v) (EuclideanSpace.single 0 1) ≠
        -a • mfderiv (𝓡 3) (𝓡 3) equatorChart v !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4,
          v 2 - 2 * v 0 * v 1, -v 1 - 2 * v 0 * v 2]) ∧
      FramingHomotopic (sphereOrientation 3) G rightQuatFrame := by
  let r : ℝ → ℝ := fun y => max 0 (min 1 (1 - 2 * y))
  have hr0 : ∀ y, 0 ≤ r y := fun y => le_max_left _ _
  have hr1 : ∀ y, r y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hr : ∀ y, y ≤ 0 → r y = 1 := fun y hy => by
    simp only [r]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let f : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] := fun q =>
    (1 - (q.1 : ℝ)) • sphereQuaternion (r ((q.2 : EuclideanSpace ℝ (Fin 4)) 3)) q.2 +
      (q.1 : ℝ) • conjQuaternion q.2
  have hf : Continuous f := by
    have hx (i : Fin 4) : Continuous fun q : unitInterval ×
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.2 : EuclideanSpace ℝ (Fin 4)) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have ht : Continuous fun q : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    refine ((continuous_const.sub ht).smul (continuous_quaternion ?_ ?_ ?_ ?_)).add
      (ht.smul (continuous_quaternion ?_ ?_ ?_ ?_)) <;>
      simp only [sphereQuaternion, conjQuaternion, r] <;> fun_prop
  have hf0 : ∀ q, f q ≠ 0 := by
    rintro ⟨t, p⟩ h
    have hp := sum_sq_of_mem_sphere_fin_four p
    set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4))
    have e0 : (1 - (t : ℝ)) * (1 + x 3 - r (x 3) ^ 2 * (1 - x 3)) + t * x 0 = 0 :=
      congrArg (fun q : ℍ[ℝ] => q.re) h
    have e1 : (1 - (t : ℝ)) * -(2 * r (x 3) * x 2) + t * -x 1 = 0 :=
      congrArg (fun q : ℍ[ℝ] => q.imI) h
    have e2 : (1 - (t : ℝ)) * (2 * r (x 3) * x 1) + t * -x 2 = 0 :=
      congrArg (fun q : ℍ[ℝ] => q.imJ) h
    have e3 : (1 - (t : ℝ)) * (2 * r (x 3) * x 0) + t * -x 3 = 0 :=
      congrArg (fun q : ℍ[ℝ] => q.imK) h
    have hpos : 0 < 2 * r (x 3) * (1 - x 3 ^ 2) + x 3 * (1 + x 3 - r (x 3) ^ 2 * (1 - x 3)) := by
      have hx3 : x 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      rcases le_or_gt (x 3) 0 with h3 | h3
      · rw [hr _ h3]
        nlinarith
      · have h4 : r (x 3) ^ 2 ≤ 1 := pow_le_one₀ (hr0 _) (hr1 _)
        have h5 : x 3 ≤ 1 := by nlinarith
        have h6 : 0 < 1 + x 3 - r (x 3) ^ 2 * (1 - x 3) := by nlinarith
        have h7 := hr0 (x 3)
        have h8 : 0 ≤ 1 - x 3 ^ 2 := by linarith
        positivity
    have ht : (1 - (t : ℝ)) * (2 * r (x 3) * (1 - x 3 ^ 2) +
        x 3 * (1 + x 3 - r (x 3) ^ 2 * (1 - x 3))) = 0 := by
      linear_combination x 0 * e3 + x 1 * e2 - x 2 * e1 + x 3 * e0 -
        2 * (1 - (t : ℝ)) * r (x 3) * hp
    have ht1 : (t : ℝ) = 1 := by
      rcases mul_eq_zero.1 ht with h1 | h1
      · linarith
      · exact absurd h1 hpos.ne'
    rw [ht1] at e0 e1 e2 e3
    have : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2] at hp
    norm_num at hp
  have hh := framingHomotopic_frameMul isFraming_quatFrame (continuous_quaternionTurn hf hf0)
    fun q => one_pos.trans_eq (det_quaternionTurn (hf0 q)).symm
  have h0 (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      f (0, p) = sphereQuaternion (r ((p : EuclideanSpace ℝ (Fin 4)) 3)) p := by
    simp [f]
  have h1 (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      f (1, p) = conjQuaternion p := by
    simp [f]
  simp only [h0, h1] at hh
  have h2 : frameMul quatFrame (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      quaternionTurn (conjQuaternion p)) = rightQuatFrame := by
    funext p
    refine LinearEquiv.ext fun w => ?_
    rw [rightQuatFrame_apply]
    exact frameMul_apply quatFrame _ (bijective_of_det_pos
      (one_pos.trans_eq (det_quaternionTurn (h1 p ▸ hf0 (1, p))).symm)) w
  rw [h2] at hh
  refine ⟨_, hh.isFraming_left, fun p hp => frameMul_eq_self ?_, fun v hv a ha h => ?_, hh⟩
  · -- off the ball the quaternion is a real number
    set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4)) with hx
    have h3 : 1 / 2 ≤ x 3 := by
      by_contra! h3
      obtain ⟨v, hv, hv'⟩ := exists_equatorChart_eq_of_lt p (by linarith)
      refine hp ⟨v, mem_ball_zero_iff.2 ?_, hv⟩
      rw [← hx] at hv'
      by_contra! h4
      nlinarith
    have h4 : r (x 3) = 0 := max_eq_left (min_le_of_right_le (by linarith))
    have h5 : sphereQuaternion 0 x = ((1 + x 3 : ℝ) : ℍ[ℝ]) := by
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [sphereQuaternion]
    rw [h4, h5]
    exact quaternionTurn_coe (by linarith)
  · have h3 := frameMul_apply quatFrame (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      quaternionTurn (sphereQuaternion (r ((p : EuclideanSpace ℝ (Fin 4)) 3)) p))
      (x := equatorChart v) (bijective_of_det_pos
        (one_pos.trans_eq (det_quaternionTurn (h0 (equatorChart v) ▸ hf0 (0, _))).symm))
      (EuclideanSpace.single 0 1)
    have hD := equatorChartDen_pos v
    rw [h3, coe_equatorChart, sphereQuaternion_equatorChartMap, quaternionTurn_smul (by positivity)]
      at h
    have h4 := (LinearEquiv.eq_symm_apply _).2 h
    refine smul_quaternionTurn_ne (hr0 _) (hr1 _) ?_ one_pos ha
      ((one_smul _ _).trans (h4.trans ((map_smul _ _ _).trans
        (congrArg _ (quatFrame_symm_rightCombing v)))))
    refine (le_or_gt ‖v‖ (1 / 2)).imp_left fun h5 => hr _ ?_
    rw [equatorChartMap_apply_three]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
    have h6 := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at h6
    nlinarith [norm_nonneg v]

end Kuperberg
