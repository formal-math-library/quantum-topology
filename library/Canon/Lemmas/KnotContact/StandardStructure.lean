/-
The standard endomorphism field is a cylindrical almost complex structure.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.KnotContact.StructureModels
import Mathlib.Tactic.Module

/-!
# The standard cylindrical structure

`(v, w) ↦ (w / ‖p‖, -‖p‖ v)` satisfies the axioms of a cylindrical structure.
-/

noncomputable section

namespace KnotContact.StructureModels

open scoped RealInnerProductSpace ContDiff

/-- The standard structure is cylindrical. -/
theorem isCylindrical_standard : IsCylindrical standard where
  contDiffOn x hx := (contDiffAt_standard hx).contDiffWithinAt
  apply_apply x hx v := by
    have h := norm_ne_zero_iff.2 hx
    simp only [standard_apply]
    refine Prod.ext ?_ ?_ <;> simp [smul_smul, h]
  apply_radial x hx := by simp [standard_apply]
  mapsTo_contact x hx v hv := by
    obtain ⟨h1, h2⟩ := hv
    exact ⟨by simp [standard_apply, real_inner_smul_right, h2],
      by simp [standard_apply, inner_neg_right, real_inner_smul_right, h1]⟩
  pairing_pos x hx v _ hv := by
    have h := norm_pos_iff.2 hx
    simp only [liouvillePairing, standard_apply, inner_neg_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases (not_and_or.1 (fun e : v.1 = 0 ∧ v.2 = 0 => hv (Prod.ext e.1 e.2))) with e | e
    · have h1 := norm_pos_iff.2 e
      have h2 : 0 ≤ ‖x.2‖⁻¹ * ‖v.2‖ ^ 2 := by positivity
      nlinarith [mul_pos h (pow_pos h1 2)]
    · have h1 := norm_pos_iff.2 e
      have h2 : 0 ≤ ‖x.2‖ * ‖v.1‖ ^ 2 := by positivity
      nlinarith [mul_pos (inv_pos.2 h) (pow_pos h1 2)]
  pairing_map x hx v _ w _ := by
    have h := norm_ne_zero_iff.2 hx
    simp only [liouvillePairing, standard_apply, inner_neg_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm v.1 w.2, real_inner_comm v.2 w.1]
    field_simp
    ring
  apply_scale x c hx hc v := by
    simp only [standard_apply, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv,
      smul_neg, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    congr 1
    field_simp

end KnotContact.StructureModels

end
