/-
Cylindrical structures on the contact planes and on the planes normal to them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The contact part of a vector

A tangent vector is the sum of one in the contact plane and one in the plane of the Reeb direction
and the scalings.  A cylindrical structure keeps both planes, and only the first part has energy and
moves the oriented line through a covector.

## Main definition

* `KnotContact.Compactness.contactPart`: the component in the contact plane.

## Main results

* `KnotContact.Compactness.hasFDerivAt_orientedLine`: the motion of the line.
* `KnotContact.Compactness.Target.area_eq`: the energy of the targets of a cylindrical structure.
* `KnotContact.IsCylindrical.exists_le_liouvillePairing_contactPart`: it bounds the contact part.
-/

open Set Metric Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

namespace Compactness

/-- The component of a tangent vector in the contact plane, in the cylindrical metric. -/
def contactPart (x v : Phase) : Phase :=
  (v.1 - ⟪v.1, ‖x.2‖⁻¹ • x.2⟫ • ‖x.2‖⁻¹ • x.2,
    ‖x.2‖⁻¹ • (v.2 - ⟪v.2, ‖x.2‖⁻¹ • x.2⟫ • ‖x.2‖⁻¹ • x.2))

theorem contactPart_add (x v w : Phase) :
    contactPart x (v + w) = contactPart x v + contactPart x w := by
  refine Prod.ext ?_ ?_ <;> simp only [contactPart, Prod.fst_add, Prod.snd_add, inner_add_left] <;>
    module

theorem contactPart_smul (x : Phase) (a : ℝ) (v : Phase) :
    contactPart x (a • v) = a • contactPart x v := by
  refine Prod.ext ?_ ?_ <;>
    simp only [contactPart, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left] <;> module

variable {J : Phase → Phase →L[ℝ] Phase} {T : Target} {x : Phase}

/-- The derivative of the length of the covector. -/
theorem hasFDerivAt_norm_snd (hx : x.2 ≠ 0) : HasFDerivAt (fun x : Phase => ‖x.2‖)
    (‖x.2‖⁻¹ • (innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ Space Space)) x := by
  have h1 := (HasFDerivAt.norm_sq (hasFDerivAt_snd (p := x) (𝕜 := ℝ))).sqrt (by simpa using hx)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  field_simp

/-- The derivative of the direction of the covector is the contact part of the motion. -/
theorem hasFDerivAt_direction (hx : x.2 ≠ 0) :
    ∃ D : Phase →L[ℝ] Space, HasFDerivAt (fun x : Phase => ‖x.2‖⁻¹ • x.2) D x ∧
      ∀ v, D v = (contactPart x v).2 := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨_, ((hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_norm_snd hx)).smul
    (hasFDerivAt_snd (p := x)), fun v => ?_⟩
  simp [contactPart, real_inner_smul_right, real_inner_comm x.2]
  match_scalars
  · ring
  · field_simp

/-- **The motion of the line** through a covector. -/
theorem hasFDerivAt_orientedLine (hx : x.2 ≠ 0) :
    ∃ D : Phase →L[ℝ] Phase, HasFDerivAt orientedLine D x ∧
      ∀ v, D v = ((contactPart x v).1 - ⟪x.1, (contactPart x v).2⟫ • ‖x.2‖⁻¹ • x.2 -
        ⟪x.1, ‖x.2‖⁻¹ • x.2⟫ • (contactPart x v).2, (contactPart x v).2) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_direction hx
  refine ⟨_, ((hasFDerivAt_fst (p := x)).sub (((hasFDerivAt_fst (p := x)).inner ℝ hD).smul
    hD)).prodMk hD, fun v => ?_⟩
  simp only [← hDv]
  refine Prod.ext ?_ rfl
  simp [contactPart, fderivInnerCLM_apply]
  module

/-- The derivative of the weight of a cylindrical structure. -/
theorem fderiv_weight (hT : T ∈ cylindricalTargets J) (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ T.weight x v = -(‖x.2‖⁻¹ ^ 3 * ⟪x.2, v.2⟫) := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : T.weight =ᶠ[𝓝 x] fun x => ‖x.2‖⁻¹ :=
    hT.2.eventuallyEq_of_mem ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx)
  rw [(((hasDerivAt_inv hr).comp_hasFDerivAt x
    (hasFDerivAt_norm_snd hx)).congr_of_eventuallyEq h1).fderiv]
  simp
  ring

/-- **The energy** of the targets of a cylindrical structure only sees the contact part. -/
theorem Target.area_eq (hT : T ∈ cylindricalTargets J) (hx : x.2 ≠ 0) (v w : Phase) :
    T.area x v w = liouvillePairing (contactPart x v) (contactPart x w) := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hqq : ⟪x.2, x.2⟫ = ‖x.2‖ ^ 2 := real_inner_self_eq_norm_sq x.2
  rw [Target.area, fderiv_weight hT hx, fderiv_weight hT hx, hT.2 hx]
  simp only [liouvillePairing, contactPart, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hqq, real_inner_comm x.2]
  field_simp
  ring

theorem contactPart_mem (hx : x.2 ≠ 0) (v : Phase) :
    contactPart x v ∈ contactSpace (x.1, ‖x.2‖⁻¹ • x.2) := by
  have h1 : ⟪‖x.2‖⁻¹ • x.2, ‖x.2‖⁻¹ • x.2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_pow]
  constructor
  · rw [contactPart, inner_sub_right, real_inner_smul_right _ _ ⟪v.1, _⟫, h1, mul_one,
      real_inner_comm, sub_self]
  · rw [contactPart, real_inner_smul_right _ (v.2 - _), inner_sub_right,
      real_inner_smul_right _ _ ⟪v.2, _⟫, h1, mul_one, real_inner_comm, sub_self, mul_zero]

end Compactness

open Compactness

namespace IsCylindrical

variable {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
include hJ hx

/-- A cylindrical structure on a vector in terms of its parts. -/
private theorem exists_apply_eq (v : Phase) : ∃ w ∈ contactSpace x,
    v = w + (⟪x.2, v.1⟫ / ‖x.2‖ ^ 2) • ((x.2, 0) : Phase) +
      (⟪x.2, v.2⟫ / ‖x.2‖ ^ 2) • ((0, x.2) : Phase) ∧
    J x v = J x w - (⟪x.2, v.1⟫ / ‖x.2‖) • ((0, x.2) : Phase) +
      (⟪x.2, v.2⟫ / ‖x.2‖ ^ 3) • ((x.2, 0) : Phase) := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hJ0 : J x (0, x.2) = (‖x.2‖⁻¹ • x.2, 0) := hJ.apply_radial x hx
  have hJ1 : J x (x.2, 0) = -(‖x.2‖ • ((0, x.2) : Phase)) := by
    have h1 : ((x.2, 0) : Phase) = ‖x.2‖ • J x (0, x.2) := by
      rw [hJ0, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_zero]
    rw [h1, map_smul, hJ.apply_apply x hx, smul_neg]
  refine ⟨v - (⟪x.2, v.1⟫ / ‖x.2‖ ^ 2) • ((x.2, 0) : Phase) -
    (⟪x.2, v.2⟫ / ‖x.2‖ ^ 2) • ((0, x.2) : Phase), ⟨?_, ?_⟩, by abel, ?_⟩
  · simp [inner_sub_right, real_inner_smul_right, hx]
  · simp [inner_sub_right, real_inner_smul_right, hx]
  · rw [map_sub, map_sub, map_smul, map_smul, hJ0, hJ1]
    refine Prod.ext ?_ ?_
    · simp
      match_scalars <;> field_simp
      ring
    · simp
      match_scalars <;> field_simp
      ring

theorem inner_apply_fst (v : Phase) : ⟪x.2, (J x v).1⟫ = ‖x.2‖⁻¹ * ⟪x.2, v.2⟫ := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  obtain ⟨w, hw, -, h⟩ := hJ.exists_apply_eq hx v
  have h1 : ⟪x.2, (J x w).1⟫ = 0 := (hJ.mapsTo_contact x hx w hw).1
  rw [h]
  simp [inner_add_right, real_inner_smul_right, h1]
  field_simp

theorem inner_apply_snd (v : Phase) : ⟪x.2, (J x v).2⟫ = -(‖x.2‖ * ⟪x.2, v.1⟫) := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  obtain ⟨w, hw, -, h⟩ := hJ.exists_apply_eq hx v
  have h1 : ⟪x.2, (J x w).2⟫ = 0 := (hJ.mapsTo_contact x hx w hw).2
  rw [h]
  simp [inner_sub_right, real_inner_smul_right, h1]
  field_simp

/-- A cylindrical structure keeps the contact part. -/
theorem contactPart_map (v : Phase) :
    contactPart x (J x v) = J (x.1, ‖x.2‖⁻¹ • x.2) (contactPart x v) := by
  have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hc {w : Phase} (hw : w ∈ contactSpace x) (a b : ℝ) : contactPart x
      (w + a • ((0, x.2) : Phase) + b • ((x.2, 0) : Phase)) = (w.1, ‖x.2‖⁻¹ • w.2) := by
    have h1 : ⟪w.1, x.2⟫ = 0 := (real_inner_comm _ _).trans hw.1
    have h2 : ⟪w.2, x.2⟫ = 0 := (real_inner_comm _ _).trans hw.2
    refine Prod.ext ?_ ?_ <;>
      simp [contactPart, inner_add_left, real_inner_smul_left, real_inner_smul_right, h1, h2]
    · match_scalars <;> field_simp
      ring
    · match_scalars <;> field_simp
      ring
  obtain ⟨w, hw, h1, h2⟩ := hJ.exists_apply_eq hx v
  rw [h2, sub_eq_add_neg, ← neg_smul, hc (hJ.mapsTo_contact x hx w hw), h1, add_right_comm, hc hw]
  exact (hJ.apply_scale x ‖x.2‖⁻¹ hx (inv_pos.2 hr) w).symm

omit hx in
/-- **The energy bounds the contact part** of the differential, uniformly for bounded points. -/
theorem exists_le_liouvillePairing_contactPart (R : ℝ) : ∃ c > 0, ∀ x : Phase, x.2 ≠ 0 →
    ‖x.1‖ ≤ R → ∀ v, c * ‖contactPart x v‖ ^ 2 ≤
      liouvillePairing (contactPart x v) (contactPart x (J x v)) := by
  let K : Set (Phase × Phase) :=
    {y | ‖y.1.1‖ ≤ R ∧ ‖y.1.2‖ = 1 ∧ y.2 ∈ contactSpace y.1 ∧ ‖y.2‖ = 1}
  have hK : IsCompact K := by
    refine isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : Continuous fun y : Phase × Phase => ⟪y.1.2, y.2.1⟫ := by fun_prop
      have h2 : Continuous fun y : Phase × Phase => ⟪y.1.2, y.2.2⟫ := by fun_prop
      exact (isClosed_le continuous_fst.fst.norm continuous_const).inter
        ((isClosed_eq continuous_fst.snd.norm continuous_const).inter
          (((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)).inter
            (isClosed_eq continuous_snd.norm continuous_const)))
    · refine (isBounded_closedBall (x := (0 : Phase × Phase)) (r := max R 1)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def y.1]
      exact max_le (max_le (le_max_of_le_left hy.1) (le_max_of_le_right hy.2.1.le))
        (le_max_of_le_right hy.2.2.2.le)
  have h0 {y : Phase × Phase} (hy : y ∈ K) : y.1.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hy.2.1])
  have hc : ContinuousOn (fun y : Phase × Phase => liouvillePairing y.2 (J y.1 y.2)) K := by
    have h1 : ContinuousOn (fun y : Phase × Phase => J y.1 y.2) K :=
      (hJ.contDiffOn.continuousOn.comp continuousOn_fst fun y hy => h0 hy).clm_apply
        continuousOn_snd
    exact (continuousOn_snd.snd.inner h1.fst).sub (h1.snd.inner continuousOn_snd.fst)
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' hc (a := 0) fun y hy =>
    hJ.pairing_pos y.1 (h0 hy) y.2 hy.2.2.1 (norm_ne_zero_iff.1 (by simp [hy.2.2.2]))
  refine ⟨c, hc0, fun x hx hxR v => ?_⟩
  rw [hJ.contactPart_map hx]
  set w := contactPart x v with hw
  rcases eq_or_ne w 0 with h | h
  · simp [h, liouvillePairing]
  have hr : 0 < ‖w‖ := norm_pos_iff.2 h
  have h1 := hc ((x.1, ‖x.2‖⁻¹ • x.2), ‖w‖⁻¹ • w) ⟨hxR, by simp [norm_smul, hx],
    ⟨(real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ (contactPart_mem hx v).1),
      (real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ (contactPart_mem hx v).2)⟩,
    by simp [norm_smul, hr.ne']⟩
  have h2 (a : ℝ) (y : Phase) :
      liouvillePairing (a • w) (J y (a • w)) = a ^ 2 * liouvillePairing w (J y w) := by
    simp only [liouvillePairing, map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [h2, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  exact h1

end IsCylindrical

end KnotContact
