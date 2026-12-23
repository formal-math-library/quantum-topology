/-
The square of the rotation of a root.
-/
import Canon.Lemmas.Lie.CompactStrata.Frame

/-!
# The square of the rotation of a root

The rotation by `π` in the `sl₂` of a root induces the reflection of the root on the torus.  Its
square is the rotation by `2 π`, which is conjugate by a rotation about a third axis to the torus
point of half the coroot; that point commutes with this axis, so the square is that torus point.

## Main results

* `LieStrata.IsCompactFrame.rotation_mul_self`: the square.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

/-- **The square of the rotation of a root is the torus point of half its coroot.** -/
theorem rotation_mul_self (hF : IsCompactFrame G φ b τ) {β : ι → ℤ} {γ : ι → ℝ} {e : L}
    (he : e ∈ b.weightSpace β) (ht : IsSl2Triple (cartanVec b γ) e (-τ e)) :
    exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e))) *
        exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e))) =
      torusPoint b φ ((2 : ℝ)⁻¹ • γ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set f := -τ e with hf
  set W := φ ((Complex.I / 2) • (e + f)) with hW
  set J := φ (Complex.I • cartanVec b γ) with hJ
  set V := φ ((1 / 2 : ℂ) • (e - f)) with hV
  have h₁ : ⁅cartanVec b γ, e⁆ = (2 : ℂ) • e := by
    rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have h₂ : ⁅cartanVec b γ, f⁆ = -((2 : ℂ) • f) := by
    rw [ht.lie_h_f_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  -- `W`, `J` and `V` are the three axes
  have e₁ : V * J - J * V = -((2 : ℝ) • W) := by
    rw [hV, hJ, hW, ← hF.isCompactForm.map_lie, two_smul, ← map_add, ← map_neg]
    congr 1
    rw [smul_lie, lie_smul, sub_lie, ← lie_skew e, ← lie_skew f, h₁, h₂]
    module
  have e₂ : V * -((2 : ℝ) • W) - -((2 : ℝ) • W) * V = -J := by
    rw [hV, hJ, hW, two_smul, ← map_add, ← map_neg, ← map_neg, ← hF.isCompactForm.map_lie]
    congr 1
    rw [← ht.lie_e_f, ← add_smul, ← neg_smul, smul_lie, lie_smul, sub_lie, lie_add, lie_add,
      lie_self, lie_self, ← lie_skew f e]
    module
  have hrot := exp_mul_mul_exp_of_rotation e₁ e₂ (-(Real.pi / 2))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add,
    neg_smul_neg, one_smul] at hrot
  -- the torus point of half the coroot commutes with the third axis
  have hγ2 : rootForm b β γ = 2 := by
    have h := lie_cartanVec b he γ
    rw [h₁] at h
    exact_mod_cast (smul_left_injective ℂ ht.e_ne_zero h).symm
  set x : ι → ℝ := (2 : ℝ)⁻¹ • γ with hx
  have hβx : ∃ k : ℤ, rootForm b β x = k := ⟨1, by rw [hx, map_smul, hγ2]; norm_num⟩
  have hβx' : ∃ k : ℤ, rootForm b (-β) x = k := ⟨-1, by
    rw [show rootForm b (-β) x = -rootForm b β x by simp [rootForm_apply], hx, map_smul, hγ2]
    norm_num⟩
  have hfβ : f ∈ b.weightSpace (-β) :=
    neg_mem (b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he)
  have hVc : Commute (torusPoint b φ x) V := by
    rw [hV, map_smul, map_sub]
    exact ((hF.commute_torusPoint_map he hβx).sub_right
      (hF.commute_torusPoint_map hfβ hβx')).smul_right _
  have hpoint : torusPoint b φ x = exp (Real.pi • J) := by
    rw [torusPoint, torusDir, hJ, hx, map_smul (cartanVec b)]
    congr 1
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← map_smul φ, smul_smul, smul_smul]
    congr 2
    push_cast
    ring
  set Q := exp ((-(Real.pi / 2)) • V)
  have hconj : Q * torusPoint b φ x * exp (-((-(Real.pi / 2)) • V)) =
      exp (Real.pi • ((2 : ℝ) • W)) := by
    rw [hpoint, exp_conj, mul_smul_comm, smul_mul_assoc, ← neg_smul, hrot]
  have hcomm : Commute (torusPoint b φ x) Q := (hVc.smul_right _).exp_right
  rw [← hcomm.eq, mul_assoc, exp_mul_exp_neg, mul_one] at hconj
  rw [hconj, ← exp_add_of_commute (Commute.refl _)]
  congr 1
  module

end IsCompactFrame

end LieStrata
