/-
The sum of the positive coroots and dominant integral weights.
-/
import Canon.Lemmas.RootSystem.LongestReflection
import Canon.Lie.FormalCharacter

/-!
# The sum of the positive coroots

The sum of the positive coroots takes at every root twice its height, and a dominant integral
weight takes an integer at every coroot.

## Main statements

* `RootPairing.Base.sum_pairingIn_mem_support_isPos`: the pairings of a simple root with the
  positive coroots add up to `2`.
* `LieAlgebra.IsKilling.root_apply_sum_coroot`: a root takes twice its height at the sum of the
  positive coroots.
* `LieAlgebra.IsKilling.IsDominantWeight.exists_int`, `LieAlgebra.IsKilling.exists_int_root`:
  dominant weights and roots take integers at the coroots.
-/

noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] {b : P.Base}

open scoped Classical in
/-- The pairings of a simple root with the positive coroots add up to `2`: the simple reflection
permutes the other positive roots and changes the signs of these pairings. -/
theorem sum_pairingIn_mem_support_isPos {i : ι} (hi : i ∈ b.support) :
    ∑ j with b.IsPos j, P.pairingIn ℤ i j = 2 := by
  have hipos : b.IsPos i := isPos_of_mem_support hi
  have key : ∀ j, P.pairingIn ℤ i (P.reflectionPerm i j) = -P.pairingIn ℤ i j := fun j =>
    FaithfulSMul.algebraMap_injective ℤ R <| by
      rw [map_neg, algebraMap_pairingIn, algebraMap_pairingIn, pairing_reflectionPerm,
        pairing_reflectionPerm_self_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hipos⟩),
    P.pairingIn_same, add_eq_left]
  refine Finset.sum_involution (fun j _ => P.reflectionPerm i j) (fun j _ => ?_) (fun j _ h => ?_)
    (fun j hj => ?_) fun j _ => P.reflectionPerm_self i j
  · rw [key, add_neg_cancel]
  · intro e
    have := key j
    rw [e] at this
    exact h (by omega)
  · obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    have hjpos : b.IsPos j := (Finset.mem_filter.1 hj).2
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hjpos.reflectionPerm hi hji⟩⟩
    have hj' : j = P.reflectionPerm i i := (P.reflectionPerm_self i j).symm.trans (congrArg _ e)
    have hneg : b.height (P.reflectionPerm i i) = -b.height i := b.height_reflectionPerm_self i
    rw [hj', isPos_iff, hneg, height_one_of_mem_support hi] at hjpos
    omega

end RootPairing.Base

open LieModule Module

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A root takes an integer at every coroot. -/
theorem exists_int_root (α β : H.root) :
    ∃ z : ℤ, (rootSystem H).root β (coroot α.1) = z := by
  refine ⟨(rootSystem H).pairingIn ℤ β α, ?_⟩
  rw [← eq_intCast (algebraMap ℤ K), RootPairing.algebraMap_pairingIn]
  rfl

/-- The reflection of a root negates its coroot. -/
theorem coroot_reflectionPerm_self (α : H.root) :
    coroot ((rootSystem H).reflectionPerm α α).1 = -coroot α.1 := by
  have h := (rootSystem H).coroot_reflectionPerm α α
  rwa [RootPairing.coreflection_apply_self, rootSystem_coroot_apply,
    rootSystem_coroot_apply] at h

variable (b : (rootSystem H).Base)

open scoped Classical in
variable (H) in
/-- The sum of the coroots of the positive roots. -/
abbrev sumPosCoroot : H := ∑ α : H.root with b.IsPos α, coroot α.1

/-- A root takes twice its height at the sum of the positive coroots. -/
theorem root_apply_sum_coroot (α : H.root) :
    (rootSystem H).root α (sumPosCoroot H b) = 2 * (b.height α : K) := by
  classical
  have hsimple : ∀ j ∈ b.support, (rootSystem H).root j (sumPosCoroot H b) = 2 := fun j hj => by
    rw [sumPosCoroot, map_sum]
    have h := congrArg (algebraMap ℤ K) (RootPairing.Base.sum_pairingIn_mem_support_isPos hj)
    rw [map_sum, map_ofNat] at h
    refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) h
    rw [RootPairing.algebraMap_pairingIn]
    rfl
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int α
  rw [b.height_eq_sum hf, hf, LinearMap.sum_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LinearMap.smul_apply, hsimple j hj, zsmul_eq_mul, mul_comm]

variable {b}

/-- A dominant integral weight takes an integer at every coroot. -/
theorem IsDominantWeight.exists_int {μ : Dual K H} (hμ : IsDominantWeight H b μ) (α : H.root) :
    ∃ z : ℤ, μ (coroot α.1) = z := by
  let := (rootSystem H).indexNeg
  rcases RootPairing.Base.IsPos.or_neg b α with h | h
  · obtain ⟨n, hn⟩ := hμ α h
    exact ⟨n, hn.trans (Int.cast_natCast n).symm⟩
  · obtain ⟨n, hn⟩ := hμ _ h
    refine ⟨-n, ?_⟩
    change μ (coroot ((rootSystem H).reflectionPerm α α).1) = _ at hn
    rw [coroot_reflectionPerm_self, map_neg, neg_eq_iff_eq_neg] at hn
    rw [hn, Int.cast_neg, Int.cast_natCast]

/-- A dominant integral weight takes a natural number at the sum of the positive coroots. -/
theorem IsDominantWeight.exists_nat_sumPosCoroot {μ : Dual K H} (hμ : IsDominantWeight H b μ) :
    ∃ n : ℕ, μ (sumPosCoroot H b) = n := by
  classical
  choose! n hn using hμ
  refine ⟨∑ α : H.root with b.IsPos α, n α, ?_⟩
  rw [sumPosCoroot, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun α hα => hn α (Finset.mem_filter.1 hα).2

end LieAlgebra.IsKilling

end
