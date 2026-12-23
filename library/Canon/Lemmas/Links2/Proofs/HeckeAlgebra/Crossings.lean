import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.LMOV.Congruence.StandardTrace
import Canon.Lemmas.Links2.HeckeA.Parabolic
import Canon.Lemmas.Links2.HeckeA.PermutationBraid
import Canon.QuantumGroup.QNumber

/-!
# Crossings, twists and traces in the Hecke algebra with parameter `s²`

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa works in the Hecke
algebra `H_q(n)` at `q = s²`, for a unit `s` of a commutative ring.  Its crossings, full twists,
positive permutation braids, standard trace and products of two bundles of strands are the official
ones with the framing parameter `x = 1`, and its quantum integers are the balanced ones.  All
statements hold for every unit `s` and every number of strands.

## Main results

* `Published2.Links.HeckeCrossing.crossUnit_eq`, `Published2.Links.HeckeCrossing.crossHom_eq`: the
  crossings and the homomorphisms from the braid groups.
* `Published2.Links.HeckeCrossing.bundleNum_eq`: the quantum integers.
* `Published2.Links.HeckeCrossing.bundleTwist_eq`: the full twists.
* `Published2.Links.HeckeCrossing.permCross_eq`: the positive permutation braids.
* `Published2.Links.HeckeCrossing.stdTrace_eq`: the standard traces.
* `Published2.Links.HeckeCrossing.onBundles_eq`: two elements on neighbouring bundles of strands.
-/

open LMOV.Congruence Published2.HeckeA TensorProduct

namespace Published2.Links.HeckeCrossing

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- **The crossing of two neighbouring strands** is the official positive crossing `x s⁻¹ T i` with
`x = 1`. -/
theorem crossUnit_eq (N : ℕ) (i : Fin (N - 1)) : crossUnit s N i = crossing s 1 i :=
  Units.ext <| by
    simp only [crossUnit, crossing, Units.val_one, one_mul]
    rfl

/-- **The homomorphism from the braid group** that sends the Artin generators to the crossings is
the official one with `x = 1`. -/
theorem crossHom_eq (N : ℕ) : crossHom s N = crossingHom s 1 N :=
  Braid.BraidGroup.hom_ext fun i => by
    rw [crossHom, crossingHom, Braid.BraidGroup.lift_σ, crossUnit_eq]
    exact (Braid.BraidGroup.lift_σ ..).symm

/-- **The quantum integer** `s ^ (1 - n) (1 + s ^ 2 + ⋯ + s ^ (2 n - 2))` of the integrality proof
is the balanced quantum integer `[n]` at `s`. -/
theorem bundleNum_eq (n : ℕ) : bundleNum s n = QuantumGroup.qInt s n := by
  rcases n with _ | n
  · simp [bundleNum, QuantumGroup.qInt, HeckeAlgebraB.ContentRep.qnum]
  · rw [bundleNum, QuantumGroup.qInt, HeckeAlgebraB.ContentRep.qnum_natCast, Int.natAbs_natCast,
      Int.sign_natCast_of_ne_zero n.succ_ne_zero, Int.cast_one, one_mul, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1
    omega

/-- **The full twist** of all strands, the `n`-th power of the product of all crossings, is the
official one with `x = 1`, the image of the square of the Garside element. -/
theorem bundleTwist_eq (n : ℕ) : bundleTwist s n = fullTwist s 1 n := by
  rw [bundleTwist, fullTwist, ← map_pow, crossHom_eq]
  congr 1
  rcases n with _ | n
  · simp [Braid.garside]
  · rw [Braid.garside_eq_halfTwist]
    exact (Braid.artinFamily_σNat (n + 1)).ascProd_pow_succ_eq le_rfl

/-- **The crossings along a reduced word of a permutation** multiply to the official positive
permutation braid of the inverse with `x = 1`. -/
theorem permCross_eq {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    permCross s w = permutationBraidBasis s 1 (m + 1) w⁻¹ := by
  rw [permutationBraidBasis_apply, inv_inv, Garside.Perm.invCount_inv, standardBasis_eq_permBraid,
    Units.val_one, one_mul, permCross]
  rfl

/-- **The Ocneanu trace with parameter zero is the official standard trace**, the coefficient of `1`
in the standard basis. -/
theorem stdTrace_eq (N : ℕ) : stdTrace s N = standardTrace ((s : R) ^ 2 - 1) ((s : R) ^ 2) N := by
  rcases N with _ | m
  · ext x
    obtain ⟨r, rfl⟩ := HeckeAlgebraB.Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
    have h : standardTrace ((s : R) ^ 2 - 1) ((s : R) ^ 2) 0 1 = 1 := by
      rw [← standardBasis_one, standardTrace_standardBasis, if_pos rfl]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
    exact congrArg (r • ·) ((HeckeAlgebraB.Induced.family_one 0 0).trans h.symm)
  · refine (permutationBraidBasis s 1 (m + 1)).ext fun w => ?_
    have h1 : permutationBraidBasis s 1 (m + 1) 1 = 1 := by
      rw [permutationBraidBasis_apply, inv_one, standardBasis_one, Garside.Perm.invCount_one,
        pow_zero, one_smul]
    have h := stdTrace_permCross_mul s w⁻¹ 1
    have h' := standardTrace_permutationBraidBasis_mul s w 1
    rw [permCross_eq, permCross_eq, inv_inv, inv_one, h1, mul_one] at h
    rw [h1, mul_one, mul_one] at h'
    exact h.trans ((if_congr eq_comm rfl rfl).trans h'.symm)

/-- **The product of two elements on neighbouring bundles of `n` strands** is the image of their
tensor product under the official parabolic embedding. -/
theorem onBundles_eq {n : ℕ} (x y : Hk s n) :
    onBundles s x y = parabolic ((s : R) ^ 2 - 1) ((s : R) ^ 2) le_rfl (x ⊗ₜ y) := by
  have h0 : (HeckeAlgebraB.incl _ _ (show 0 + n ≤ n + n by omega)).comp
      (HeckeAlgebraB.shift ((s : R) ^ 2 - 1) ((s : R) ^ 2) 0) =
        HeckeAlgebraB.incl _ _ (Nat.le_add_right n n) :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, HeckeAlgebraB.shift_T, HeckeAlgebraB.incl_T, HeckeAlgebraB.incl_T]
      congr 1
      ext
      simp [HeckeAlgebraB.shiftIdx]
  rw [parabolic_tmul, onBundles, HeckeAlgebraB.slot_of_le _ _ (by omega),
    HeckeAlgebraB.slot_of_le _ _ le_rfl]
  exact congrArg (· * _) (DFunLike.congr_fun h0 x)

end Published2.Links.HeckeCrossing
