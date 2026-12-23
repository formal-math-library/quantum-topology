import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Reflections as automorphisms

The reflection in a root of a semisimple Lie algebra is induced by an automorphism that preserves
the Cartan subalgebra: the product `exp (ad e) exp (-ad f) exp (ad e)` for an `sl₂` triple of the
root.

## Main results

* `LieAlgebra.IsKilling.exists_lieEquiv_reflection`: the automorphism of a reflection.
-/

noncomputable section

open Module LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- The exponential of a nilpotent inner derivation, on the vectors killed by its third power. -/
theorem exists_lieEquiv_exp_ad (a : L) (ha : _root_.IsNilpotent (ad K L a)) :
    ∃ φ : L ≃ₗ⁅K⁆ L, ∀ x : L, ⁅a, ⁅a, ⁅a, x⁆⁆⁆ = 0 →
      φ x = x + ⁅a, x⁆ + (2 : K)⁻¹ • ⁅a, ⁅a, x⁆⁆ := by
  let : LieAlgebra ℚ L :=
    { Module.compHom L (algebraMap ℚ K) with
      lie_smul := fun q x z ↦ lie_smul (algebraMap ℚ K q) x z }
  let D : LieDerivation K L L := LieDerivation.ad K L a
  have hD : (D : L →ₗ[K] L) = ad K L a := by
    ext z
    change D z = ⁅a, z⁆
    rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply, ad_apply]
  have hnil : _root_.IsNilpotent D.toLinearMap := by
    rw [hD]
    exact ha
  refine ⟨LieDerivation.exp D hnil, fun x hx ↦ ?_⟩
  have h3 : (D.toLinearMap ^ 3) • x = 0 := by
    change ((D : L →ₗ[K] L) ^ 3) x = 0
    rw [hD]
    exact hx
  rw [LieDerivation.exp_map_apply, ← Module.End.smul_def,
    IsNilpotent.exp_smul_eq_sum h3 hnil]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial, Module.End.smul_def]
  change (algebraMap ℚ K _) • x + (algebraMap ℚ K _) • (D : L →ₗ[K] L) ((1 : Module.End K L) x) +
      (algebraMap ℚ K _) • (D : L →ₗ[K] L) ((D : L →ₗ[K] L) ((1 : Module.End K L) x)) = _
  rw [hD]
  simp [one_add_one_eq_two]

namespace IsKilling

variable [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- The reflection in a root is induced by an automorphism preserving the Cartan subalgebra. -/
theorem exists_lieEquiv_reflection (α : H.root) :
    ∃ φ : L ≃ₗ⁅K⁆ L, (∀ h : H, φ (h : L) = h - α.1 h • (coroot α.1 : L)) ∧
      ∀ (β : H.root), ∀ x ∈ rootSpace H β.1,
        φ x ∈ rootSpace H ((rootSystem H).reflectionPerm α β).1 := by
  have hα : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  obtain ⟨h₀, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := ht.h_eq_coroot hα he hf
  have hef := ht.lie_e_f
  have he' : ∀ h : H, ⁅(h : L), e⁆ = α.1 h • e := lie_eq_smul_of_mem_rootSpace he
  have hf' : ∀ h : H, ⁅(h : L), f⁆ = -α.1 h • f := fun h ↦ by
    simpa using lie_eq_smul_of_mem_rootSpace hf h
  have heh : ∀ h : H, ⁅e, (h : L)⁆ = -α.1 h • e := fun h ↦ by
    rw [← lie_skew, he', neg_smul]
  have hfh : ∀ h : H, ⁅f, (h : L)⁆ = α.1 h • f := fun h ↦ by
    rw [← lie_skew, hf', neg_smul, neg_neg]
  obtain ⟨u, hu⟩ := exists_lieEquiv_exp_ad e (K := K)
    (isNilpotent_ad_of_mem_rootSpace H (fun h ↦ hα h) he)
  obtain ⟨v, hv⟩ := exists_lieEquiv_exp_ad (-f) (K := K) (by
    rw [map_neg]
    exact (isNilpotent_ad_of_mem_rootSpace H
      (fun h ↦ hα (neg_eq_zero.mp h)) hf).neg)
  have ha2 : α.1 (coroot α.1) = 2 := root_apply_coroot hα
  have hu_h : ∀ h : H, u (h : L) = h - α.1 h • e := fun h ↦ by
    rw [hu h (by simp [heh])]
    simp [heh, sub_eq_add_neg]
  have hu_e : u e = e := by rw [hu e (by simp)]; simp
  have hu_f : u f = f + (coroot α.1 : L) - e := by
    rw [hu f (by simp [hef, heh])]
    simp only [hef, heh, ha2]
    module
  have hv_h : ∀ h : H, v (h : L) = h - α.1 h • f := fun h ↦ by
    rw [hv h (by simp [hfh])]
    simp [hfh, sub_eq_add_neg]
  have hv_e : v e = e + (coroot α.1 : L) - f := by
    have hfe : ⁅-f, e⁆ = (coroot α.1 : L) := by rw [neg_lie, lie_skew, hef]
    rw [hv e (by simp [hfe, hfh])]
    simp only [hfe, neg_lie, hfh, ha2]
    module
  set φ := (u.trans v).trans u with hφ
  have key : ∀ h : H, φ (h : L) = h - α.1 h • (coroot α.1 : L) := fun h ↦ by
    simp only [hφ, LieEquiv.trans_apply, hu_h, map_sub, map_smul, hv_h, hv_e, map_add, hu_e, hu_f,
      ha2]
    module
  refine ⟨φ, key, fun β x hx ↦ weightSpace_le_genWeightSpace L _ ?_⟩
  rw [mem_weightSpace]
  intro h
  set γ := (rootSystem H).reflectionPerm α β
  let s : H := h - α.1 h • coroot α.1
  have hs : φ (s : L) = h := by
    rw [key, show α.1 s = -α.1 h by simp [s, ha2]; ring]
    simp [s]
  have hγ : γ.1 h = β.1 s := by
    have h1 := (rootSystem H).root_reflectionPerm α β
    rw [RootPairing.reflection_apply] at h1
    have h2 := LinearMap.congr_fun h1 h
    simp only [rootSystem_root_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Weight.toLinear_apply] at h2
    rw [h2]
    simp only [s, map_sub, map_smul, smul_eq_mul]
    change _ - β.1 (coroot α.1) * α.1 h = _
    ring
  change ⁅(h : L), φ x⁆ = γ.1 h • φ x
  rw [← hs, ← LieEquiv.map_lie, show ⁅(s : L), x⁆ = β.1 s • x from lie_eq_smul_of_mem_rootSpace hx s, map_smul, hγ]

end IsKilling

end LieAlgebra
