/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Torsion modules with a derivative along the function

Let `s` act on an abelian group and let `∂` be additive with `∂ (s c) = c + s ∂ c`, as a vector
field with `v s = 1` is. Where non-zero integers act bijectively and every element is killed by a
power of `s`, the elements killed by `s` decide: a map commuting with `s` and `∂` is zero when it
kills them, injective when it is so on them, and when it is onto each of them comes from one.

## Main results

* `LanglandsSatake.eq_zero_of_smul_derivative_eq_zero`
* `LanglandsSatake.map_eq_zero_of_torsion`
* `LanglandsSatake.bijective_of_surjective_torsion`
-/

namespace LanglandsSatake

variable {R L N : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
  (s : R) {δ : L →+ L} {δ' : N →+ N}

variable (hδ : ∀ c, δ (s • c) = c + s • δ c)
  (hL : ∀ n : ℕ, n ≠ 0 → Function.Bijective fun c : L => n • c)

include hδ in
/-- The derivative of a power. -/
theorem derivative_pow_smul (m : ℕ) (c : L) :
    δ (s ^ (m + 1) • c) = (m + 1) • (s ^ m • c) + s ^ (m + 1) • δ c := by
  induction m generalizing c with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_smul] using hδ c
  | succ m ih =>
    rw [pow_succ' s (m + 1), mul_smul, hδ, ih, smul_add, smul_comm s (m + 1), ← mul_smul,
      ← pow_succ', ← add_assoc, add_comm (s ^ (m + 1) • c), ← succ_nsmul, ← mul_smul,
      ← pow_succ']

include hδ hL in
/-- An element killed by `s ^ m` on which `s ∂` is `-j`, with `j = 0` or `m < j`, is zero. -/
theorem eq_zero_of_euler {j m : ℕ} {c : L} (hc : s ^ m • c = 0) (hj : s • δ c + j • c = 0)
    (hjm : j = 0 ∨ m < j) : c = 0 := by
  induction m with
  | zero => rwa [pow_zero, one_smul] at hc
  | succ m ih =>
    refine ih ?_ (hjm.imp_right fun h => by omega)
    have h := derivative_pow_smul s hδ m c
    rw [hc, map_zero, pow_succ, mul_smul, eq_neg_of_add_eq_zero_left hj, smul_neg,
      smul_comm (s ^ m) j] at h
    rcases hjm with rfl | hjm
    · exact (hL (m + 1) (Nat.succ_ne_zero m)).1 (show (m + 1) • (s ^ m • c) = (m + 1) • (0 : L) by
        simpa using h.symm)
    · refine (hL (j - (m + 1)) (by omega)).1 (show (j - (m + 1)) • (s ^ m • c) =
        (j - (m + 1)) • (0 : L) from ?_)
      rw [nsmul_zero]
      refine add_right_cancel (b := (m + 1) • (s ^ m • c)) ?_
      rw [← add_nsmul, Nat.sub_add_cancel hjm.le, zero_add]
      exact (add_neg_eq_zero.1 h.symm).symm

include hδ hL in
/-- **On a torsion element `s ∂` vanishes only at zero.** -/
theorem eq_zero_of_smul_derivative_eq_zero {c : L} (hc : ∃ m : ℕ, s ^ m • c = 0)
    (h : s • δ c = 0) : c = 0 :=
  hc.elim fun _ hm => eq_zero_of_euler s hδ hL hm (j := 0) (by rw [h, zero_smul, add_zero])
    (.inl rfl)

include hδ in
/-- `s ∂ + m + 1` lowers the torsion by one. -/
theorem pow_smul_euler {m : ℕ} {c : L} (hc : s ^ (m + 1) • c = 0) :
    s ^ m • (s • δ c + (m + 1) • c) = 0 := by
  rw [smul_add, ← mul_smul, ← pow_succ, smul_comm, add_comm, ← derivative_pow_smul s hδ, hc,
    map_zero]

variable (hδ' : ∀ c, δ' (s • c) = c + s • δ' c)
  (hN : ∀ n : ℕ, n ≠ 0 → Function.Bijective fun c : N => n • c)
  (g : L →+ N) (hg : ∀ c, g (s • c) = s • g c) (hgδ : ∀ c, g (δ c) = δ' (g c))

include hg in
/-- Maps commuting with `s` commute with its powers. -/
theorem map_pow_smul_eq (m : ℕ) (c : L) : g (s ^ m • c) = s ^ m • g c := by
  induction m generalizing c with
  | zero => rw [pow_zero, one_smul, one_smul]
  | succ m ih => rw [pow_succ, mul_smul, ih, hg, mul_smul]

include hδ hδ' hN hg hgδ in
/-- **A map of torsion modules that kills what `s` kills is zero.** -/
theorem map_eq_zero_of_torsion (h : ∀ c, s • c = 0 → g c = 0) {c : L}
    (hc : ∃ m : ℕ, s ^ m • c = 0) : g c = 0 := by
  obtain ⟨m, hc⟩ := hc
  induction m generalizing c with
  | zero => rw [pow_zero, one_smul] at hc; rw [hc, map_zero]
  | succ m ih =>
    have h1 : s • δ' (g c) + (m + 1) • g c = 0 := by
      rw [← hgδ, ← hg, ← map_nsmul, ← map_add]
      exact ih (pow_smul_euler s hδ hc)
    refine eq_zero_of_euler s hδ' hN (m := m) ?_ h1 (.inr (Nat.lt_succ_self m))
    rw [← map_pow_smul_eq s g hg]
    exact h _ (by rwa [← mul_smul, ← pow_succ'])

variable (φ : L →+ L) (hφ : ∀ c, φ (s • c) = s • φ c) (hφδ : ∀ c, φ (δ c) = δ (φ c))

include hδ hL hφ hφδ in
/-- What `s` kills in the image comes from what it kills. -/
theorem exists_eq_map_of_torsion {m : ℕ} {n c : L} (hn : s • n = 0) (hc : s ^ m • c = 0)
    (h : φ c = n) : ∃ d, s • d = 0 ∧ φ d = n := by
  induction m generalizing n c with
  | zero => exact ⟨0, smul_zero _, by rw [pow_zero, one_smul] at hc; rw [← h, hc]⟩
  | succ m ih =>
    rcases m with _ | m
    · exact ⟨c, by rwa [zero_add, pow_one] at hc, h⟩
    have he : s • δ n = -n := by
      have := hδ n
      rw [hn, map_zero] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    obtain ⟨d, hd, hd'⟩ := ih (n := (m + 1) • n) (by rw [smul_comm, hn, nsmul_zero])
      (pow_smul_euler s hδ hc) (by
        rw [map_add, hφ, hφδ, map_nsmul, h, he, succ_nsmul n (m + 1)]; abel)
    obtain ⟨d', rfl⟩ := (hL (m + 1) (Nat.succ_ne_zero m)).2 d
    refine ⟨d', (hL (m + 1) (Nat.succ_ne_zero m)).1 ?_, (hL (m + 1) (Nat.succ_ne_zero m)).1
      ((map_nsmul φ _ d').symm.trans hd')⟩
    exact (smul_comm _ _ _).trans (hd.trans (nsmul_zero _).symm)

include hδ hL hφ hφδ in
/-- **An endomorphism onto a torsion module is bijective** if what `s` kills is cyclic. -/
theorem bijective_of_surjective_torsion (hsurj : Function.Surjective φ)
    (htor : ∀ c : L, ∃ m : ℕ, s ^ m • c = 0) (hR : ∀ (a : R) c, φ (a • c) = a • φ c)
    {e : L} (he : s • e = 0) (hcyc : ∀ c : L, s • c = 0 → ∃ a : R, c = a • e) :
    Function.Bijective φ := by
  refine ⟨(injective_iff_map_eq_zero φ).2 fun c hc => ?_, hsurj⟩
  obtain ⟨b, hb⟩ := hsurj e
  obtain ⟨d, hd, hd'⟩ := exists_eq_map_of_torsion s hδ hL φ hφ hφδ he (htor b).choose_spec hb
  obtain ⟨v, rfl⟩ := hcyc d hd
  obtain ⟨u, hu⟩ := hcyc (φ e) (by rw [← hφ, he, map_zero])
  have hker : ∀ c, s • c = 0 → φ c = 0 → c = 0 := fun c hsc hc => by
    obtain ⟨a, rfl⟩ := hcyc c hsc
    rw [hR, hu] at hd' hc
    rw [← hd', smul_comm a v, hc, smul_zero]
  obtain ⟨m, hm⟩ := htor c
  induction m with
  | zero => rwa [pow_zero, one_smul] at hm
  | succ m ih =>
    refine ih (hker _ (by rwa [← mul_smul, ← pow_succ']) ?_)
    rw [map_pow_smul_eq s φ hφ, hc, smul_zero]

end LanglandsSatake
