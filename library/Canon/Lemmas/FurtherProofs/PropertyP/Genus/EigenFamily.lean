/-
Eigenvectors of commuting shifts.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Families of eigenvectors

Operators which shift a family of lines, numbered modulo four, have a joint eigenvector for every
fourth root of their fourth powers.

## Main results

* `FurtherProofs.PropertyP.exists_eigenfamily`
-/

open Finset Function

noncomputable section

namespace FurtherProofs.PropertyP

section Eliminate

variable {W Q J : Type*} [AddCommGroup W] [Module ℂ W] [Fintype Q]

/-- If a sum of joint eigenvectors is a joint eigenvector up to a subspace, then only those with the
same eigenvalues matter. -/
theorem sum_sub_sum_mem {R : J → W →ₗ[ℂ] W} {K : Submodule ℂ W} (hK : ∀ j, ∀ x ∈ K, R j x ∈ K)
    {t : Q → J → ℂ} {c : ℂ} [∀ q, Decidable (∀ j, t q j = c)] {u : Q → W}
    (hu : ∀ q j, R j (u q) = t q j • u q)
    (h : ∀ j, R j (∑ q, u q) - c • ∑ q, u q ∈ K) :
    ∑ q, u q - ∑ q with ∀ j, t q j = c, u q ∈ K := by
  classical
  -- the vectors with other eigenvalues are removed one by one
  suffices H : ∀ s : Finset Q, (∀ q ∈ s, ¬ ∀ j, t q j = c) → ∃ a : Q → ℂ, (∀ q ∈ s, a q = 0) ∧
      (∀ q, (∀ j, t q j = c) → a q = 1) ∧ ∑ q, u q - ∑ q, a q • u q ∈ K by
    obtain ⟨a, h1, h2, h3⟩ := H (univ.filter fun q => ¬ ∀ j, t q j = c) fun q hq =>
      (mem_filter.1 hq).2
    convert h3 using 2
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [h2 q hq, one_smul]
    · rw [h1 q (mem_filter.2 ⟨mem_univ q, hq⟩), zero_smul]
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨fun _ => 1, by simp, fun _ _ => rfl, by simp⟩
  | insert p s hp ih =>
    intro hs
    obtain ⟨a, h1, h2, h3⟩ := ih fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨j, hj⟩ := not_forall.1 (hs p (mem_insert_self p s))
    have hj' : c - t p j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
    refine ⟨fun q => (t q j - t p j) / (c - t p j) * a q, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · rcases mem_insert.1 hq with rfl | hq
      · simp
      · simp [h1 q hq]
    · simp [h2 q hq, hq j, div_self hj']
    · have h4 : ∑ q, ((t q j - t p j) / (c - t p j) * a q) • u q =
          (c - t p j)⁻¹ • (R j (∑ q, a q • u q) - t p j • ∑ q, a q • u q) := by
        rw [map_sum, smul_sum, ← sum_sub_distrib, smul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [map_smul, hu, smul_smul, smul_smul, ← sub_smul, smul_smul]
        congr 1
        ring
      have h5 := K.smul_mem (c - t p j)⁻¹ (K.sub_mem (K.sub_mem (hK j _ h3)
        (K.smul_mem (t p j) h3)) (h j))
      convert h5 using 1
      rw [h4, map_sub]
      refine smul_right_injective W hj' ?_
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hj', one_smul, ← mul_assoc]
      module

end Eliminate

section Family

variable {W J : Type*} [AddCommGroup W] [Module ℂ W] [Fintype J] [DecidableEq J]

/-- Induction over the families of natural numbers. -/
theorem pi_induction {P : (J → ℕ) → Prop} (h0 : P 0) (h1 : ∀ k j, P k → P (k + Pi.single j 1))
    (k : J → ℕ) : P k := by
  induction hn : ∑ j, k j generalizing k with
  | zero =>
    rw [sum_eq_zero_iff] at hn
    rwa [show k = 0 from funext fun j => hn j (mem_univ j)]
  | succ n ih =>
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    have h2 : k - Pi.single j 1 + Pi.single j 1 = k := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp
        omega
      · simp [hi]
    have h3 : ∑ i, (k - Pi.single j 1 : J → ℕ) i + 1 = n + 1 := by
      rw [← hn]
      conv_rhs => rw [← h2]
      simp [sum_add_distrib]
    rw [← h2]
    exact h1 _ j (ih _ (by omega))

/-- The lines `V q` are shifted by the operators `T j`.  If a sum of vectors `U q 1` in these lines
is multiplied by `c` when an operator is applied four times, up to the subspace `K`, then its part
for the root `w⁻¹` of `c` is a sum of vectors which are shifted to one another. -/
theorem exists_eigenfamily {δ : J → ZMod 4} {V : (J → ZMod 4) → Submodule ℂ W}
    {T : J → W →ₗ[ℂ] W} (hT : ∀ j q, ∀ x ∈ V q, T j x ∈ V (q + Pi.single j (δ j)))
    (hV : ∀ q, ∀ x ∈ V q, ∀ y ∈ V q, y ≠ 0 → ∃ t : ℂ, x = t • y) {K : Submodule ℂ W}
    (hK : ∀ j, ∀ x ∈ K, T j x ∈ K) {U : (J → ZMod 4) → (J → ℕ) → W}
    (hU : ∀ q, U q 1 ∈ V (q + δ))
    (hUT : ∀ q m j, T j (U q m) = U q (m + Pi.single j 1)) {w c : ℂ} (hw : c * w ^ 4 = 1)
    (hrec : ∀ j, ∑ q, U q (1 + Pi.single j 4) - c • ∑ q, U q 1 ∈ K) :
    ∃ v : (J → ZMod 4) → W, (∀ q, v q ∈ V q) ∧
      (∀ q j, w • T j (v q) = v (q + Pi.single j (δ j))) ∧
      ∑ r : J → ZMod 4, w ^ (∑ j, (r j).val) • ∑ q, U q (1 + fun j => (r j).val) -
        ∑ q, v q ∈ K := by
  classical
  have hT4 : ∀ q m j, (T j ^ 4) (U q m) = U q (m + Pi.single j 4) := fun q m j => by
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, hUT, add_assoc,
      ← Pi.single_add]
    rfl
  have hV4 : ∀ q j, ∀ x ∈ V q, (T j ^ 4) x ∈ V q := fun q j x hx => by
    have h1 := hT j _ _ (hT j _ _ (hT j _ _ (hT j _ _ hx)))
    simp only [add_assoc, ← Pi.single_add] at h1
    rw [show δ j + (δ j + (δ j + δ j)) = 4 * δ j by ring, show (4 : ZMod 4) = 0 from rfl, zero_mul,
      Pi.single_zero, add_zero] at h1
    exact h1
  have ht : ∀ q j, ∃ t : ℂ, (T j ^ 4) (U q 1) = t • U q 1 := fun q j => by
    by_cases h : U q 1 = 0
    · exact ⟨0, by rw [h, map_zero, smul_zero]⟩
    · exact hV _ _ (hV4 _ j _ (hU q)) _ (hU q) h
  choose t ht using ht
  have h1 := sum_sub_sum_mem (R := fun j => T j ^ 4) (K := K) (fun j x hx => by
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply]
    exact hK j _ (hK j _ (hK j _ (hK j _ hx)))) ht (c := c) fun j => by
      rw [map_sum]
      simpa only [hT4] using hrec j
  set G : Finset (J → ZMod 4) := univ.filter fun q => ∀ j, t q j = c
  have h2 : ∀ k, ∑ q, U q (1 + k) - ∑ q ∈ G, U q (1 + k) ∈ K := pi_induction (by simpa using h1)
    fun k j hk => by
      have h3 := hK j _ hk
      rw [map_sub, map_sum, map_sum] at h3
      simpa only [hUT, add_assoc] using h3
  have h3 : ∀ q ∈ G, ∀ j k, U q (1 + k + Pi.single j 4) = c • U q (1 + k) := fun q hq j =>
    pi_induction (by
      rw [add_zero, ← hT4, ht, (mem_filter.1 hq).2 j]) fun k i hk => by
        have h4 := congrArg (T i) hk
        rw [map_smul, hUT, hUT] at h4
        rwa [← add_assoc, add_right_comm]
  have h4 : ∀ q m, U q (1 + m) ∈ V fun j => q j + δ j + m j * δ j := fun q => pi_induction (by
    convert hU q using 2
    · ext j
      simp
    · simp) fun k j hk => by
      have h5 := hT j _ _ hk
      rw [hUT, add_assoc 1] at h5
      convert h5 using 2
      ext i
      by_cases hi : i = j
      · subst hi
        simp
        ring
      · simp [hi]
  let p : (J → ZMod 4) → (J → ZMod 4) → J → ZMod 4 := fun q r j => q j - δ j - r j * δ j
  let f : (J → ZMod 4) → J → ℕ := fun r j => (r j).val
  have hf : ∀ r j, f (r + Pi.single j 1) = f r + Pi.single j 1 ∨
      f r + Pi.single j 1 = f (r + Pi.single j 1) + Pi.single j 4 := fun r j => by
    have h5 : ∀ a : ZMod 4, (a + 1).val = a.val + 1 ∨ a.val + 1 = (a + 1).val + 4 := by decide
    refine (h5 (r j)).imp (fun h => ?_) fun h => ?_ <;> ext i <;> by_cases hi : i = j
    · subst hi
      simpa [f] using h
    · simp [f, hi]
    · subst hi
      simpa [f] using h
    · simp [f, hi]
  let v : (J → ZMod 4) → W := fun q => ∑ r : J → ZMod 4, w ^ (∑ j, f r j) •
    if p q r ∈ G then U (p q r) (1 + f r) else 0
  refine ⟨v, fun q => ?_, fun q j => ?_, ?_⟩
  · refine (V q).sum_mem fun r _ => (V q).smul_mem _ ?_
    split_ifs with h
    · convert h4 _ _ using 2
      ext j
      simp only [p, f, ZMod.natCast_zmod_val]
      ring
    · exact (V q).zero_mem
  · simp only [v, map_sum, smul_sum, map_smul, smul_smul]
    refine Eq.trans (sum_congr rfl fun r _ => ?_)
      (Equiv.sum_comp (Equiv.addRight (Pi.single j 1)) _)
    have h5 : p (q + Pi.single j (δ j)) (r + Pi.single j 1) = p q r := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [p]
        ring
      · simp [p, hi]
    rw [Equiv.coe_addRight, h5]
    split_ifs with h
    · have h6 : ∑ i, (f r + Pi.single j 1 : J → ℕ) i = ∑ i, f r i + 1 := by simp [sum_add_distrib]
      rw [hUT, add_assoc, ← pow_succ', ← h6]
      rcases hf r j with h7 | h7
      · rw [h7]
      · rw [h7, ← add_assoc, h3 _ h, smul_smul]
        congr 1
        simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true, pow_add]
        linear_combination w ^ (∑ i, f (r + Pi.single j 1) i) * hw
    · simp
  · have h5 : ∑ q, v q = ∑ r, w ^ (∑ j, f r j) • ∑ q ∈ G, U q (1 + f r) := by
      simp only [v]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← smul_sum]
      congr 1
      have h6 : ∀ q, p q r = Equiv.subRight (δ + r * δ) q := fun q => by
        ext j
        simp only [p, Equiv.subRight_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
        ring
      simp only [h6]
      rw [Equiv.sum_comp (Equiv.subRight (δ + r * δ)) fun q => if q ∈ G then U q (1 + f r) else 0,
        sum_ite_mem, univ_inter]
    rw [h5, ← sum_sub_distrib]
    refine K.sum_mem fun r _ => ?_
    rw [← smul_sub]
    exact K.smul_mem _ (h2 _)

end Family

end FurtherProofs.PropertyP
