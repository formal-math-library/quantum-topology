/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The dimension of a semisimple Lie algebra and the degree of the Pontryagin ring

The dimension of a semisimple Lie algebra is the rank plus the number of roots, which is even, so
the degree of the twisted group of a compact form has the parity of the rank and exceeds it by at
least two unless the group is trivial.

## Main results

* `LieAlgebra.IsKilling.finrank_eq_finrank_add_card_root`: the dimension.
* `LieAlgebra.IsKilling.exists_finrank_eq_card_support_add`: the parity and the bound.
-/

open Module LieModule

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- **The dimension is the rank plus the number of roots.** -/
theorem finrank_eq_finrank_add_card_root : finrank K L = finrank K H + H.root.card := by
  classical
  have hint : DirectSum.IsInternal fun χ : Weight K H L =>
      (genWeightSpace L χ : Submodule K L) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' K H L))
      (by rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' K H L,
        LieSubmodule.top_toSubmodule])
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun χ : Weight K H L =>
    (genWeightSpace L χ : Submodule K L)) hint
  have hH : finrank K H = finrank K (rootSpace H (0 : H → K)) :=
    ((LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule
      (rootSpace_zero_eq K L H))).finrank_eq).symm
  have hzero : ∑ χ ∈ Finset.univ.filter (fun χ : Weight K H L => ¬χ.IsNonZero),
      finrank K (genWeightSpace L χ) = finrank K H := by
    rw [hH]
    by_cases h : ∃ χ : Weight K H L, χ.IsZero
    · obtain ⟨χ₀, h₀⟩ := h
      refine (Finset.sum_eq_single_of_mem χ₀
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.2 h₀⟩) fun χ hχ hne => ?_).trans ?_
      · exact absurd (Weight.ext fun y =>
          (congrFun (not_not.1 (Finset.mem_filter.1 hχ).2) y).trans (congrFun h₀ y).symm) hne
      exact congrArg (fun f : H → K => finrank K (genWeightSpace L f)) h₀
    · rw [Finset.sum_eq_zero fun χ hχ => absurd ⟨χ, not_not.1 (Finset.mem_filter.1 hχ).2⟩ h]
      have hbot : rootSpace H (0 : H → K) = ⊥ := by
        by_contra hne
        exact h ⟨⟨0, hne⟩, rfl⟩
      rw [hbot]
      exact (finrank_bot K L).symm
  rw [← e.finrank_eq, Module.finrank_directSum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : Weight K H L => χ.IsNonZero),
    add_comm]
  refine congrArg₂ (· + ·) hzero ?_
  rw [show (H.root : Finset (Weight K H L)) = Finset.univ.filter (fun χ => χ.IsNonZero) from
    Finset.ext fun χ => by simp]
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun χ hχ =>
    finrank_rootSpace_eq_one χ (Finset.mem_filter.1 hχ).2

/-- **The parity and the bound**: the dimension exceeds the number of simple roots by an even
number, which is positive when there is a simple root. -/
theorem exists_finrank_eq_card_support_add (b : (rootSystem H).Base) :
    ∃ m, finrank K L = b.support.card + 2 * m ∧ (b.support.Nonempty → 0 < m) := by
  classical
  have hrank : finrank K H = b.support.card := by
    have hw := Module.finrank_eq_card_basis b.toWeightBasis
    rw [Subspace.dual_finrank_eq] at hw
    rw [hw, Fintype.card_coe]
  have hneg : ∀ χ ∈ H.root, -χ ∈ H.root ∧ -χ ≠ χ := fun χ hχ => by
    have h0 : χ.IsNonZero := (Finset.mem_filter.1 hχ).2
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hz => h0 ?_⟩, fun he => h0 ?_⟩
    · have hz' : ⇑(-χ) = 0 := hz
      rwa [Weight.coe_neg, neg_eq_zero] at hz'
    · have he' : ⇑(-χ) = ⇑χ := congrArg _ he
      rw [Weight.coe_neg] at he'
      exact funext fun y => CharZero.neg_eq_self_iff.1 (congrFun he' y)
  have heven : Even H.root.card := by
    refine (ZMod.natCast_eq_zero_iff_even).1 ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_involution (fun χ _ => -χ) (fun _ _ => by decide)
      (fun χ hχ _ => (hneg χ hχ).2) (fun χ hχ => (hneg χ hχ).1) fun χ _ => neg_neg χ
  obtain ⟨m, hm⟩ := heven
  refine ⟨m, by rw [finrank_eq_finrank_add_card_root H, hrank, hm, two_mul], fun ⟨α, hα⟩ => ?_⟩
  have : 0 < H.root.card := Finset.card_pos.2 ⟨α, α.2⟩
  omega

end LieAlgebra.IsKilling
