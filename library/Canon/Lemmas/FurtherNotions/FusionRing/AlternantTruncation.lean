/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.FusionAlternation
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionConnected

/-!
# Alternants above a level

Let `C` be the Cartan datum of a simple Lie algebra with the highest root `θ`, `k` a level and
`ℓ = k + h^∨`.  The alternant of `z + ρ` at the shifted level `ℓ` is zero for the weights `z` of
level `k + 1`.  For a dominant weight `z` of level `k + 2` it is the opposite of that of
`z - θ + ρ` if `z - θ` is dominant, and zero otherwise.  So for a dominant weight of level at most
`k + 2` it is a combination of the alternants of the weights of level `k`.
-/

open QuantumGroup QuantumGroup.CartanDatum Verlinde Verlinde.AlcoveComplex

namespace FurtherNotions.FusionRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- The value of the affine wall at a weight. -/
theorem wallValue_none_add_rho (z : I → ℤ) :
    wallValue C (k + C.dualCoxeterNumber : ℕ) none (z + C.rho) =
      k + 1 - C.corootPairing C.highestRoot z := by
  rw [wallValue, C.corootPairing_highestRoot_add, ← C.sum_comark, C.dualCoxeterNumber_eq_sum_comark]
  push_cast
  ring

variable (hC : C.IsSimple)

include hC

/-- The alternant of a weight on a wall is zero. -/
theorem alternant_eq_zero_of_wallValue_eq_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) {i : Option I} {μ : I → ℤ}
    (h : wallValue C ℓ i μ = 0) (y : I → ℤ) : alternant C ℓ μ y = 0 := by
  have h1 := alternant_wallMap hC hℓ i μ y
  rw [wallMap, h, zero_smul, sub_zero] at h1
  exact self_eq_neg.1 h1

/-- The values of the highest root at the simple coroots are at most two. -/
theorem toWeight_highestRoot_le_two (i : I) : C.toWeight C.highestRoot i ≤ 2 := by
  have hθ0 := hC.1.toWeight_highestRoot_nonneg C hC.2.1
  have h1 := C.corootPairing_toWeight_self (hC.1.isGreatest_highestRoot hC.2.1).1
  rw [C.corootPairing_highestRoot_eq_sum_comark] at h1
  have h2 : (C.comark i : ℤ) * C.toWeight C.highestRoot i ≤ 2 := h1 ▸ Finset.single_le_sum
    (f := fun l => (C.comark l : ℤ) * C.toWeight C.highestRoot l)
    (fun l _ => mul_nonneg (Int.natCast_nonneg _) (hθ0 l)) (Finset.mem_univ i)
  have h3 := C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i
  nlinarith [hθ0 i]

/-- The pairing of a simple root with the coroot of the highest root, when the highest root has the
value two at the simple coroot. -/
theorem corootPairing_highestRoot_simpleRoot {i j : I} (hij : i ≠ j)
    (h4 : C.toWeight C.highestRoot i = 2) :
    C.corootPairing C.highestRoot (C.toWeight (Pi.single i 1)) = 1 := by
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  have h5 := C.corootPairing_mul_rootNorm hθ.1 (C.toWeight (Pi.single i 1))
  have h6 : C.form C.highestRoot (C.toWeight (Pi.single i 1)) = C.rootNorm (Pi.single i 1) := by
    rw [form_toWeight_comm, C.rootNorm_single]
    simp [form, Pi.single_apply, h4, mul_comm]
  have h7 := hC.1.rootNorm_le_rootNorm_highestRoot C hC.2.1 (C.single_mem_roots i)
  have h8 := C.rootNorm_pos_of_mem_roots (C.single_mem_roots i)
  have h9 := hC.1 (C.highestRoot - Pi.single i 1) fun h => by
    have h10 := hθ.2 (C.single_mem_roots j) j
    rw [sub_eq_zero.1 h, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at h10
    exact not_le.2 (zero_lt_one (α := ℤ)) h10
  rw [rootNorm_sub, h6] at h9
  rw [h6] at h5
  nlinarith

/-- **The alternants of the weights of level `k + 2`.** -/
theorem alternant_add_rho_of_level_eq {z : I → ℤ} (hz : C.IsDominant z)
    (hk : C.corootPairing C.highestRoot z = k + 2) (y : I → ℤ) :
    (C.IsDominant (z - C.toWeight C.highestRoot) ∧
      alternant C (k + C.dualCoxeterNumber) (z + C.rho) y =
        -alternant C (k + C.dualCoxeterNumber) (z - C.toWeight C.highestRoot + C.rho) y) ∨
    ¬ C.IsDominant (z - C.toWeight C.highestRoot) ∧
      alternant C (k + C.dualCoxeterNumber) (z + C.rho) y = 0 := by
  have hℓ : k + C.dualCoxeterNumber ≠ 0 := (Nat.add_pos_right k (Nat.succ_pos _)).ne'
  have h1 := alternant_wallMap hC hℓ none (z + C.rho) y
  rw [wallMap, wallValue_none_add_rho, hk, wallRoot, show (k : ℤ) + 1 - (k + 2) = -1 by ring,
    C.toWeight_neg, neg_smul_neg, one_smul, add_sub_right_comm] at h1
  have h2 : alternant C (k + C.dualCoxeterNumber) (z + C.rho) y =
      -alternant C (k + C.dualCoxeterNumber) (z - C.toWeight C.highestRoot + C.rho) y := by
    rw [h1, neg_neg]
  by_cases hd : C.IsDominant (z - C.toWeight C.highestRoot)
  · exact Or.inl ⟨hd, h2⟩
  refine Or.inr ⟨hd, ?_⟩
  rw [h2, neg_eq_zero]
  obtain ⟨i, hi⟩ : ∃ i, z i < C.toWeight C.highestRoot i := by
    by_contra! h
    exact hd fun i => sub_nonneg.2 (h i)
  have hzi : 0 ≤ z i := hz i
  have hval : wallValue C (k + C.dualCoxeterNumber : ℕ) (some i)
      (z - C.toWeight C.highestRoot + C.rho) = z i - C.toWeight C.highestRoot i + 1 := rfl
  by_cases h3 : z i + 1 = C.toWeight C.highestRoot i
  · exact alternant_eq_zero_of_wallValue_eq_zero hC hℓ (hval.trans (by omega)) y
  have h4 := toWeight_highestRoot_le_two hC i
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    by_contra! h
    rw [C.corootPairing_highestRoot_eq_sum_comark, Fintype.sum_eq_single i
      fun j hj => absurd (h j).symm hj, show z i = 0 by omega] at hk
    omega
  have h5 := corootPairing_highestRoot_simpleRoot hC hij (by omega)
  have h6 := alternant_wallMap hC hℓ (some i) (z - C.toWeight C.highestRoot + C.rho) y
  rw [wallMap, hval, wallRoot, show z i - C.toWeight C.highestRoot i + 1 = -1 by omega, neg_smul,
    one_smul, sub_neg_eq_add, add_right_comm, alternant_eq_zero_of_wallValue_eq_zero hC hℓ
      (i := none) ?_, eq_comm, neg_eq_zero] at h6
  · exact h6
  · have h7 := C.corootPairing_highestRoot_add (z - C.toWeight C.highestRoot)
      (C.toWeight (Pi.single i 1))
    have h8 := C.corootPairing_highestRoot_add (z - C.toWeight C.highestRoot)
      (C.toWeight C.highestRoot)
    rw [sub_add_cancel, C.corootPairing_toWeight_self (hC.1.isGreatest_highestRoot hC.2.1).1] at h8
    rw [wallValue_none_add_rho]
    omega

end FurtherNotions.FusionRing
