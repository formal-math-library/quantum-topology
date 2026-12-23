/-
The map of degree one from three-space to the unit quaternions, and maps near it.
-/
import Canon.Lemmas.Manifold.Pontryagin.RotationDegree
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DegreeIntegral
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Rotor

/-!
# Quaternion maps and the map of degree one

The rotation `Manifold.twistRotation` is conjugation by the quaternion `cos θ + sin θ x / |x|`.
A map `q` of three-space to the quaternions without zeros, one off a compact set, is joined
through such maps to the composite of this quaternion with the map `x ↦ -im q / (|q| - re q)`,
whose zeros are the points where `q` is real and negative.

## Main results

* `FurtherProofs.KuperbergFramed.vec`: the imaginary part as a vector.
* `FurtherProofs.KuperbergFramed.twistRotation_eq_rotor`: the rotation of degree one.
* `FurtherProofs.KuperbergFramed.poleMap`: the map `x ↦ -im q / (|q| - re q)`.
* `FurtherProofs.KuperbergFramed.det_fderiv_poleMap`: its derivative at its zeros.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The imaginary part of a quaternion as a vector of three-space. -/
def vec : ℍ[ℝ] →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- The value of the imaginary part. -/
theorem vec_apply (q : ℍ[ℝ]) : vec q = !₂[q.imI, q.imJ, q.imK] := rfl

/-- The imaginary part of an imaginary quaternion. -/
theorem vec_imag (v : VecThree) : vec (imag v) = v := by
  ext i
  fin_cases i <;> simp [vec_apply]

/-- A quaternion is the sum of its real and its imaginary part. -/
theorem coe_re_add_imag_vec (q : ℍ[ℝ]) : (q.re : ℍ[ℝ]) + imag (vec q) = q := by
  ext <;> simp [vec_apply]

/-- Imaginary quaternions depend smoothly on the vector. -/
theorem contDiff_imag : ContDiff ℝ ∞ imag :=
  (LinearMap.toContinuousLinearMap
    { toFun := imag
      map_add' := fun u v => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp } : VecThree →L[ℝ] ℍ[ℝ]).contDiff

/-- Real quaternions depend smoothly on the number. -/
theorem contDiff_coe : ContDiff ℝ ∞ fun c : ℝ => (c : ℍ[ℝ]) :=
  (LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ ℍ[ℝ])).contDiff

/-- The square of the norm of a quaternion. -/
theorem norm_sq_eq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + ‖vec q‖ ^ 2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, norm_sq_three, Quaternion.normSq_def']
  simp [vec_apply]
  ring

/-- Conjugation by a quaternion in terms of its parts. -/
theorem rotor_coe_add_imag (a : ℝ) (u v : VecThree) :
    rotor ((a : ℍ[ℝ]) + imag u) v = -turn a u v := by
  ext i
  fin_cases i <;> simp [rotor_apply, turn_apply, cross, norm_sq_three, inner_three] <;> ring

/-- Opposite quaternions conjugate in the same way. -/
theorem rotor_neg (q : ℍ[ℝ]) : rotor (-q) = rotor q :=
  ContinuousLinearMap.ext fun v => imag_injective <| by simp [imag_rotor]

/-- The quaternion of the rotation of degree one. -/
def twistQuaternion (x : VecThree) : ℍ[ℝ] :=
  (twistScalar x : ℍ[ℝ]) + imag (twistFactor x • x)

/-- **The rotation of degree one is conjugation by the quaternion.** -/
theorem twistRotation_eq_rotor (x : VecThree) : twistRotation x = rotor (twistQuaternion x) :=
  ContinuousLinearMap.ext fun v => by
    rw [twistQuaternion, rotor_coe_add_imag, twistRotation_apply]

/-- Off the unit ball the quaternion is minus one. -/
theorem twistQuaternion_eq_neg_one {x : VecThree} (hx : 1 ≤ ‖x‖) : twistQuaternion x = -1 := by
  have h : twistAngle ‖x‖ = Real.pi := by
    rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  ext <;> simp [twistQuaternion, twistScalar, twistFactor, h]

/-- At zero the quaternion is one. -/
theorem twistQuaternion_zero : twistQuaternion 0 = 1 := by
  ext <;> simp [twistQuaternion, twistScalar, twistFactor, twistAngle,
    Real.smoothTransition.zero_of_nonpos]

/-- The imaginary part of the quaternion is a multiple of the vector with factor at least zero. -/
theorem vec_twistQuaternion (x : VecThree) :
    vec (twistQuaternion x) = twistFactor x • x ∧ 0 ≤ twistFactor x := by
  refine ⟨?_, div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) (norm_nonneg x)⟩
  · ext i
    fin_cases i <;> simp [twistQuaternion, vec_apply]
  · exact mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)

/-- The quaternion is smooth. -/
theorem contDiff_twistQuaternion : ContDiff ℝ ∞ twistQuaternion := by
  obtain ⟨h1, h2⟩ := contDiff_twistScalar_twistFactor
  exact (contDiff_coe.comp h1).add (contDiff_imag.comp (h2.smul contDiff_id))

/-- The points where a quaternion map is not real and positive. -/
def poleSet (q : VecThree → ℍ[ℝ]) : Set VecThree := {x | (q x).re < ‖q x‖}

/-- The map whose zeros are the points where `q` is real and negative. -/
def poleMap (q : VecThree → ℍ[ℝ]) (x : VecThree) : VecThree :=
  -(‖q x‖ - (q x).re)⁻¹ • vec (q x)

/-- The points where the map has norm at most four. -/
def poleCore (q : VecThree → ℍ[ℝ]) : Set VecThree := {x | 17 * (q x).re ≤ 15 * ‖q x‖}

variable {q : VecThree → ℍ[ℝ]} {K : Set VecThree}

/-- The set is open. -/
theorem isOpen_poleSet (hq : Continuous q) : IsOpen (poleSet q) :=
  isOpen_lt (Quaternion.continuous_re.comp hq) hq.norm

/-- The core lies in the set. -/
theorem poleCore_subset (h0 : ∀ x, q x ≠ 0) : poleCore q ⊆ poleSet q := fun x hx => by
  have h1 : 17 * (q x).re ≤ 15 * ‖q x‖ := hx
  have h2 := norm_pos_iff.2 (h0 x)
  show (q x).re < ‖q x‖
  linarith

/-- The core is compact for a map which is one off a compact set. -/
theorem isCompact_poleCore (hq : Continuous q) (hK : IsCompact K) (h1 : ∀ x ∉ K, q x = 1) :
    IsCompact (poleCore q) := by
  refine hK.of_isClosed_subset (isClosed_le (continuous_const.mul
    (Quaternion.continuous_re.comp hq)) (continuous_const.mul hq.norm)) fun x hx => ?_
  by_contra h
  have h2 : 17 * (q x).re ≤ 15 * ‖q x‖ := hx
  rw [h1 x h] at h2
  norm_num at h2

/-- Off the core the map is large. -/
theorem four_le_norm_poleMap {x : VecThree} (hx : x ∈ poleSet q) (hx' : x ∉ poleCore q) :
    4 ≤ ‖poleMap q x‖ := by
  have h1 : 0 < ‖q x‖ - (q x).re := sub_pos.2 hx
  have h2 : 15 * ‖q x‖ < 17 * (q x).re := not_le.1 hx'
  have h3 := norm_sq_eq (q x)
  refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
  rw [poleMap, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos h1, mul_pow, inv_pow,
    inv_mul_eq_div, le_div_iff₀ (pow_pos h1 2)]
  nlinarith

/-- The factor of the map is smooth where it is defined. -/
theorem contDiffOn_poleFactor (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => -(‖q x‖ - (q x).re)⁻¹) (poleSet q) := by
  have hre : ContDiff ℝ ∞ fun x => (q x).re :=
    (LinearMap.toContinuousLinearMap (show ℍ[ℝ] →ₗ[ℝ] ℝ from
      QuaternionAlgebra.reₗ _ _ _)).contDiff.comp hq
  exact (((hq.norm ℝ h0).sub hre).contDiffOn.inv fun x hx => (sub_pos.2 hx).ne').neg

/-- The map is smooth where it is defined. -/
theorem contDiffOn_poleMap (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q x ≠ 0) :
    ContDiffOn ℝ ∞ (poleMap q) (poleSet q) :=
  (contDiffOn_poleFactor hq h0).smul (vec.contDiff.comp hq).contDiffOn

/-- The zeros of the map are the points where the quaternion is real and negative. -/
theorem poleMap_eq_zero_iff {x : VecThree} (hx : x ∈ poleSet q) :
    poleMap q x = 0 ↔ vec (q x) = 0 := by
  rw [poleMap, smul_eq_zero, neg_eq_zero, inv_eq_zero]
  exact or_iff_right (sub_pos.2 hx).ne'

/-- A quaternion with vanishing imaginary part is in the core exactly when it is negative. -/
theorem mem_poleCore_iff (h0 : ∀ x, q x ≠ 0) {x : VecThree} (hx : vec (q x) = 0) :
    x ∈ poleCore q ↔ (q x).re < 0 := by
  have h1 := norm_sq_eq (q x)
  have h2 := norm_pos_iff.2 (h0 x)
  rw [hx, norm_zero, zero_pow two_ne_zero, add_zero] at h1
  show 17 * (q x).re ≤ 15 * ‖q x‖ ↔ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · rw [← h]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h' <;> linarith

/-- The derivative of the map at its zeros. -/
theorem det_fderiv_poleMap (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q x ≠ 0) {x : VecThree}
    (hx : x ∈ poleSet q) (hx0 : vec (q x) = 0) :
    (fderiv ℝ (poleMap q) x).det =
      -((‖q x‖ - (q x).re)⁻¹ ^ 3 * (fderiv ℝ (fun z => vec (q z)) x).det) := by
  have h1 := (((contDiffOn_poleFactor hq h0).contDiffAt
    ((isOpen_poleSet hq.continuous).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (((vec.contDiff.comp hq).contDiffAt (x := x)).differentiableAt
    (n := ∞) (by simp)).hasFDerivAt
  have h3 := (h1.smul h2).fderiv
  have h4 : fderiv ℝ (poleMap q) x =
      (-(‖q x‖ - (q x).re)⁻¹) • fderiv ℝ (fun z => vec (q z)) x := by
    refine h3.trans ?_
    rw [Function.comp_apply, hx0, ContinuousLinearMap.smulRight_zero, add_zero]
    rfl
  rw [h4, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin, ContinuousLinearMap.det]
  ring

end FurtherProofs.KuperbergFramed

end
