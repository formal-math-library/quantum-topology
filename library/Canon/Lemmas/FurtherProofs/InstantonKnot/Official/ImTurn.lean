/-
Automorphisms of the quaternions as rotations of the imaginary ones.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Stabiliser
import Canon.Lemmas.GaugeAnalysis.Marking.Rotations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Automorphisms of the quaternions are rotations

Each automorphism of the algebra of quaternions which is an isometry belongs to a rotation of the
imaginary quaternions.

## Main definition

* `FurtherProofs.InstantonKnot.Official.imTurn`: the rotation.

## Main results

* `FurtherProofs.InstantonKnot.Official.isRotation_imTurn`
* `FurtherProofs.InstantonKnot.Official.quaternionTurn_imTurn`: it gives back the automorphism.
* `FurtherProofs.InstantonKnot.Official.imTurn_quaternionTurn`: each rotation is one of these.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame
open Gauge.CylinderDecay (br br_apply_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A linear map of the quaternions on the imaginary ones. -/
def imTurn (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : End3 := vecPartCLM ∘L L ∘L imQuaternionCLM

theorem contDiff_imTurn : ContDiff ℝ ∞ imTurn :=
  contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

theorem imTurn_quaternionTurn {h : End3} (hh : IsRotation h) : imTurn (quaternionTurn h) = h := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  have h1 : quaternionTurn h (imQuaternion v) = imQuaternion (h v) := by
    rw [quaternionTurn_eq hh, imAction_apply, im_re, Quaternion.coe_zero, zero_add]
    exact congrArg (fun w => imQuaternion (h w)) (imQuaternion_injective (imQuaternion_vecPart rfl))
  refine (congrArg (fun q => imQuaternion (vecPart q)) h1).trans (imQuaternion_vecPart rfl)

theorem quaternionTurn_star {h : End3} (hh : IsRotation h) :
    quaternionTurn (star h) = (quaternionTurn h).symm := by
  have h1 := isRotation_iff_isRot.1 hh
  refine LinearIsometryEquiv.ext fun p => (quaternionTurn h).injective ?_
  rw [← quaternionTurn_mul_apply hh (isRotation_iff_isRot.2 h1.star_isRot), h1.self_mul_star,
    LinearIsometryEquiv.apply_symm_apply, quaternionTurn_eq FlatModel.isRotation_one,
    imAction_apply]
  exact re_add_imQuaternion_vecPart p

private theorem commutator_imQuaternion (v w : EuclideanSpace ℝ (Fin 3)) :
    imQuaternion v * imQuaternion w - imQuaternion w * imQuaternion v =
      (2 : ℝ) • imQuaternion (br v w) := by
  ext <;> simp [im_re, im_imI, im_imJ, im_imK, br_apply_apply] <;> ring

private theorem inner_imQuaternion (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪imQuaternion v, imQuaternion w⟫ = ⟪v, w⟫ := by
  simp [Quaternion.inner_def, PiLp.inner_apply, Fin.sum_univ_three, im_re, im_imI, im_imJ, im_imK,
    mul_comm]

variable {U U' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q)
include hU

private theorem imQuaternion_imTurn (v : EuclideanSpace ℝ (Fin 3)) :
    imQuaternion (imTurn U v) = U (imQuaternion v) :=
  imQuaternion_vecPart ((re_apply_of_map_mul hU _).trans (im_re v))

/-- **An automorphism of the quaternions is a rotation** of the imaginary ones. -/
theorem isRotation_imTurn : IsRotation (imTurn U) := by
  refine isRotation_iff_isRot.2 ⟨fun v w => ?_, fun v w => imQuaternion_injective ?_⟩
  · rw [← inner_imQuaternion, imQuaternion_imTurn hU, imQuaternion_imTurn hU, U.inner_map_map,
      inner_imQuaternion]
  · refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    dsimp only
    rw [← commutator_imQuaternion, imQuaternion_imTurn hU, imQuaternion_imTurn hU,
      imQuaternion_imTurn hU, ← hU, ← hU, ← map_sub, commutator_imQuaternion, map_smul]

/-- The automorphism over this rotation. -/
theorem quaternionTurn_imTurn (p : ℍ[ℝ]) : quaternionTurn (imTurn U) p = U p := by
  have h1 : U 1 = 1 := (mul_eq_left₀ (show U 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])
  have h2 : U (p.re : ℍ[ℝ]) = p.re := by
    rw [← mul_one (p.re : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, h1]
  rw [quaternionTurn_eq (isRotation_imTurn hU), imAction_apply, imQuaternion_imTurn hU]
  conv_lhs => rw [← h2, ← map_add, re_add_imQuaternion_vecPart]

theorem imTurn_trans : imTurn (U.trans U') = imTurn U' * imTurn U :=
  ContinuousLinearMap.ext fun v => (congrArg (fun q => vecPart (U' q))
    (imQuaternion_imTurn hU v)).symm

end FurtherProofs.InstantonKnot.Official
