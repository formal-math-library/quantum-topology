import Canon.Lemmas.RootSystem.PositiveSum
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn

/-!
# The sum of the positive roots on sums of positive coroots

For a base of a reduced root pairing over `ℤ`, the coroots of positive roots are the positive
coroots of the dual base, so every sum `x` of them pairs with the sum of the positive roots to an
even number `2n`, with `n > 0` unless `x = 0`. Hence if `μ - ν` is a non-zero sum of positive
coroots, the degrees `⟨2ρ, ν⟩` and `⟨2ρ, μ⟩` differ by a positive even number.

## Main results

* `RootPairing.Base.isPos_flip_iff`: a root is positive if and only if its coroot is.
* `RootPairing.Base.exists_sum_pairing_eq_two_mul_of_mem_closure`: the pairing is a positive even
  number on non-zero sums of positive coroots.
* `RootPairing.Base.sum_pairing_add_two_le`: comparable coweights have degrees two or more apart.
-/

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- A simple reflection changes the positivity of the simple root and of its negative only. -/
theorem isPos_reflectionPerm_iff {i j : ι} (hj : j ∈ b.support) :
    b.IsPos (P.reflectionPerm j i) ↔
      i = P.reflectionPerm j j ∨ (i ≠ j ∧ b.IsPos i) := by
  have hneg : ¬ b.IsPos (P.reflectionPerm j j) := fun h =>
    (IsPos.neg_iff_not b j).1 h (isPos_of_mem_support hj)
  constructor
  · intro h
    by_cases hk : P.reflectionPerm j i = j
    · left
      rw [← P.reflectionPerm_self j i, hk]
    · refine Or.inr ⟨fun e => hneg (e ▸ h), ?_⟩
      simpa using h.reflectionPerm hj hk
  · rintro (rfl | ⟨hij, hi⟩)
    · rw [P.reflectionPerm_self]
      exact isPos_of_mem_support hj
    · exact hi.reflectionPerm hj hij

/-- A root is positive if and only if its coroot is positive for the dual base. -/
theorem isPos_flip_iff (i : ι) : b.flip.IsPos i ↔ b.IsPos i := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.toLinearMap.flip
  refine b.induction_reflect i (p := fun i => b.flip.IsPos i ↔ b.IsPos i) (fun i h => ?_)
    (fun i hi => iff_of_true (isPos_of_mem_support hi) (isPos_of_mem_support hi))
    (fun i j h hj => ?_)
  · exact ((IsPos.neg_iff_not b.flip i).trans (not_congr h)).trans (IsPos.neg_iff_not b i).symm
  · exact (b.flip.isPos_reflectionPerm_iff hj).trans <|
      (or_congr Iff.rfl (and_congr Iff.rfl h)).trans (b.isPos_reflectionPerm_iff hj).symm

end RootPairing.Base

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  [P.IsReduced] (b : P.Base)

open scoped Classical in
/-- The coroot of a positive root pairs with the sum of the positive roots to twice a positive
integer. -/
theorem exists_sum_toLinearMap_coroot_eq_two_mul {i : ι} (hi : b.IsPos i) :
    ∃ n : ℕ, 0 < n ∧
      P.toLinearMap (∑ j ∈ Finset.univ.filter b.IsPos, P.root j) (P.coroot i) = 2 * n := by
  obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
  have hh : 0 < ∑ k ∈ b.support, f k := by
    rw [← isPos_flip_iff, isPos_iff, height_eq_sum hf] at hi
    exact hi
  replace hf : P.coroot i = ∑ k ∈ b.support, f k • P.coroot k := hf
  refine ⟨(∑ k ∈ b.support, f k).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hh.le, hf, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_zsmul, map_sum, LinearMap.sum_apply]
  simp_rw [root_coroot_eq_pairing]
  rw [b.sum_pairing_isPos_of_mem_support hk, smul_eq_mul, mul_comm]

open scoped Classical in
/-- A sum of coroots of positive roots pairs with the sum of the positive roots to twice a natural
number, which is zero only for the zero sum. -/
theorem exists_sum_pairing_eq_two_mul_of_mem_closure {x : N}
    (hx : x ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i})) :
    ∃ n : ℕ, (n = 0 → x = 0) ∧
      P.toLinearMap (∑ j ∈ Finset.univ.filter b.IsPos, P.root j) x = 2 * n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨n, hn, h⟩ := b.exists_sum_toLinearMap_coroot_eq_two_mul hi
    exact ⟨n, fun h0 => absurd h0 hn.ne', h⟩
  | zero => exact ⟨0, fun _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hm'⟩ := hx
    obtain ⟨n, hn, hn'⟩ := hy
    exact ⟨m + n, fun h => by rw [hm (by omega), hn (by omega), add_zero],
      by rw [map_add, hm', hn']; push_cast; ring⟩

open scoped Classical in
/-- If `μ - ν` is a non-zero sum of coroots of positive roots, the pairing of the sum of the
positive roots with `μ` exceeds that with `ν` by two or more, and they have the same parity. -/
theorem sum_pairing_add_two_le {μ ν : N}
    (h : μ - ν ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i})) (hne : ν ≠ μ) :
    let δ := P.toLinearMap (∑ j ∈ Finset.univ.filter b.IsPos, P.root j)
    δ ν + 2 ≤ δ μ ∧ Even (δ μ - δ ν) := by
  intro δ
  obtain ⟨n, hn, hn'⟩ := b.exists_sum_pairing_eq_two_mul_of_mem_closure h
  have hn0 : n ≠ 0 := fun h0 => hne (sub_eq_zero.1 (hn h0)).symm
  have hsub : δ μ - δ ν = 2 * n := by rw [← map_sub]; exact hn'
  exact ⟨by omega, ⟨n, by rw [hsub]; ring⟩⟩

end RootPairing.Base
