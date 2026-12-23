/-
Values of a symmetric integer form prime to an odd modulus.
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination

/-!
# The value of a form with the content of the form modulo an odd number

Modulo an odd number `ℓ`, a symmetric integer matrix `M` takes, on some vector with a prescribed
coordinate `1`, a value whose greatest common divisor with `ℓ` divides all entries of `M`.

## Main results

* `HenningsSmall.exists_gcd_form_dvd`
-/

open Finset Matrix

namespace HenningsSmall

variable {ι : Type*} [Fintype ι]

/-- The value of an integer matrix on a vector of natural numbers. -/
def formValue (M : Matrix ι ι ℤ) (x : ι → ℕ) : ℤ :=
  (fun c => (x c : ℤ)) ⬝ᵥ M *ᵥ fun c => (x c : ℤ)

/-- The value as a double sum over a set that carries the vector. -/
theorem formValue_eq_sum (M : Matrix ι ι ℤ) {x : ι → ℕ} {A : Finset ι} (h : ∀ c ∉ A, x c = 0) :
    formValue M x = ∑ a ∈ A, ∑ b ∈ A, (x a : ℤ) * M a b * x b := by
  rw [formValue, dotProduct, ← sum_subset (subset_univ A) (fun a _ ha => by simp [h a ha])]
  refine sum_congr rfl fun a _ => ?_
  rw [mulVec, dotProduct, mul_sum, ← sum_subset (subset_univ A) (fun b _ hb => by simp [h b hb])]
  exact sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

variable [DecidableEq ι]

/-- Modulo an odd prime a symmetric form that is not zero takes a non-zero value on a vector with
coordinate `1` at a given place. -/
theorem exists_not_dvd_form {N : Matrix ι ι ℤ} (hN : N.IsSymm) {A : Finset ι} {j : ι} (hj : j ∈ A)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : ∃ a ∈ A, ∃ b ∈ A, ¬ (p : ℤ) ∣ N a b) :
    ∃ x : ι → ℤ, x j = 1 ∧ (∀ c ∉ A, x c = 0) ∧ ¬ (p : ℤ) ∣ x ⬝ᵥ N *ᵥ x := by
  by_contra! hall
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h2 : ∀ z : ℤ, (p : ℤ) ∣ 2 * z → (p : ℤ) ∣ z := fun z hz =>
    (hP.dvd_mul.1 hz).resolve_left fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h2))
  have val : ∀ (s t : ι) (u w : ℤ),
      ((Pi.single j 1 : ι → ℤ) + Pi.single s u + Pi.single t w) ⬝ᵥ
          N *ᵥ ((Pi.single j 1 : ι → ℤ) + Pi.single s u + Pi.single t w) =
        N j j + 2 * u * N j s + 2 * w * N j t + u * u * N s s + 2 * u * w * N s t +
          w * w * N t t := fun s t u w => by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single,
      Pi.smul_apply, MulOpposite.op_one, one_smul, one_mul]
    simp only [Matrix.col_apply, op_smul_eq_mul]
    rw [hN.apply j s, hN.apply j t, hN.apply s t]
    ring
  have hz : ∀ (s t : ι) (u w : ℤ), s ∈ A → s ≠ j → t ∈ A → t ≠ j →
      (p : ℤ) ∣ N j j + 2 * u * N j s + 2 * w * N j t + u * u * N s s + 2 * u * w * N s t +
        w * w * N t t := fun s t u w hs hsj ht htj => by
    rw [← val]
    refine hall _ ?_ fun c hc => ?_
    · simp [hsj.symm, htj.symm]
    · simp [show c ≠ j from fun e => hc (e ▸ hj), show c ≠ s from fun e => hc (e ▸ hs),
        show c ≠ t from fun e => hc (e ▸ ht)]
  have hjj : (p : ℤ) ∣ N j j := by
    have := hall (Pi.single j 1) (by simp) fun c hc => by
      simp [show c ≠ j from fun e => hc (e ▸ hj)]
    simpa using this
  have hjs : ∀ s ∈ A, s ≠ j → (p : ℤ) ∣ N j s ∧ (p : ℤ) ∣ N s s := fun s hs hsj => by
    have h1 := hz s s 1 0 hs hsj hs hsj
    have h3 := hz s s (-1) 0 hs hsj hs hsj
    simp only [mul_zero, zero_mul, add_zero] at h1 h3
    obtain ⟨u₁, hu₁⟩ := h1
    obtain ⟨u₃, hu₃⟩ := h3
    obtain ⟨v, hv⟩ := hjj
    have hjs' : (p : ℤ) ∣ N j s := h2 _ (h2 _ ⟨u₁ - u₃, by linear_combination hu₁ - hu₃⟩)
    refine ⟨hjs', ?_⟩
    obtain ⟨u, hu⟩ := hjs'
    exact ⟨u₁ - v - 2 * u, by linear_combination hu₁ - hv - 2 * hu⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h
  refine hab ?_
  rcases eq_or_ne a j with rfl | haj
  · rcases eq_or_ne b a with rfl | hbj
    · exact hjj
    · exact (hjs b hb hbj).1
  · rcases eq_or_ne b j with rfl | hbj
    · rw [← hN.apply a b]; exact (hjs a ha haj).1
    · obtain ⟨u, hu⟩ := hz a b 1 1 ha haj hb hbj
      obtain ⟨v, hv⟩ := hjj
      obtain ⟨a₁, ha₁⟩ := (hjs a ha haj).1
      obtain ⟨a₂, ha₂⟩ := (hjs a ha haj).2
      obtain ⟨b₁, hb₁⟩ := (hjs b hb hbj).1
      obtain ⟨b₂, hb₂⟩ := (hjs b hb hbj).2
      exact h2 _ ⟨u - v - 2 * a₁ - 2 * b₁ - a₂ - b₂,
        by linear_combination hu - hv - 2 * ha₁ - 2 * hb₁ - ha₂ - hb₂⟩

/-- A symmetric form with no common prime factor with an odd number takes, with coordinate `1` at a
given place, a value prime to it. -/
theorem exists_form_not_dvd {N : Matrix ι ι ℤ} (hN : N.IsSymm) {A : Finset ι} {j : ι} (hj : j ∈ A)
    {m : ℕ} (hm : Odd m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ∃ a ∈ A, ∃ b ∈ A, ¬ (p : ℤ) ∣ N a b) :
    ∃ x : ι → ℕ, x j = 1 ∧ (∀ c ∉ A, x c = 0) ∧
      ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ formValue N x := by
  have hw : ∀ p ∈ m.primeFactors, ∃ x : ι → ℤ,
      x j = 1 ∧ (∀ c ∉ A, x c = 0) ∧ ¬ (p : ℤ) ∣ x ⬝ᵥ N *ᵥ x := fun p hp => by
    obtain ⟨hp, hpm, -⟩ := Nat.mem_primeFactors.1 hp
    refine exists_not_dvd_form hN hj hp (fun h2 => ?_) (h p hp hpm)
    subst h2
    exact Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2 hpm)
  choose w hwj hwA hw using hw
  let r : ι → ℕ → ℕ := fun c p =>
    if hp : p ∈ m.primeFactors then (w p hp c % (p : ℤ)).toNat else 0
  have hne : ∀ p ∈ m.primeFactors, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hco : Set.Pairwise (m.primeFactors : Set ℕ) (Function.onFun Nat.Coprime fun p => p) :=
    fun p hp q hq hpq =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq
  let X : ι → ℕ := fun c =>
    if c = j then 1 else if c ∈ A then
      (Nat.chineseRemainderOfFinset (r c) (fun p => p) m.primeFactors hne hco : ℕ) else 0
  refine ⟨X, by simp [X], fun c hc => ?_, fun p hp hpm hdvd => ?_⟩
  · simp [X, hc, show c ≠ j from fun e => hc (e ▸ hj)]
  have hm0 : m ≠ 0 := fun h0 => by simp [h0] at hm
  have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpm, hm0⟩
  refine hw p hpmem ?_
  have hX : ∀ c, ((X c : ℤ) : ZMod p) = ((w p hpmem c : ℤ) : ZMod p) := fun c => by
    by_cases hcj : c = j
    · subst hcj; simp [X, hwj]
    by_cases hc : c ∈ A
    · have hk := (Nat.chineseRemainderOfFinset (r c) (fun p => p) m.primeFactors hne hco).2 p hpmem
      simp only [X, if_neg hcj, if_pos hc, Int.cast_natCast]
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk]
      simp only [r, dif_pos hpmem]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast hp.ne_zero))]
      exact ZMod.intCast_mod _ _
    · simp [X, hcj, hc, hwA p hpmem c hc]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
  rw [formValue] at hdvd
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul] at hdvd ⊢
  simpa only [hX] using hdvd

/-- Modulo an odd number a symmetric matrix takes on some vector with coordinate `1` at a given
place a value whose greatest common divisor with the number divides all its entries. -/
theorem exists_gcd_form_dvd {M : Matrix ι ι ℤ} (hM : M.IsSymm) {A : Finset ι} {j : ι} (hj : j ∈ A)
    {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∃ x : ι → ℕ, x j = 1 ∧ (∀ c ∉ A, x c = 0) ∧
      ∀ a ∈ A, ∀ b ∈ A, (Int.gcd (formValue M x) ℓ : ℤ) ∣ M a b := by
  set d := Nat.gcd ℓ ((A ×ˢ A).gcd fun q => (M q.1 q.2).natAbs) with hd
  obtain ⟨m, hm⟩ : d ∣ ℓ := Nat.gcd_dvd_left _ _
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hm; simp [hm] at hℓ
  have hdM : ∀ a ∈ A, ∀ b ∈ A, (d : ℤ) ∣ M a b := fun a ha b hb => by
    rw [Int.natCast_dvd]
    exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (b := (a, b)) (mem_product.2 ⟨ha, hb⟩))
  let N : Matrix ι ι ℤ := Matrix.of fun a b => M a b / (d : ℤ)
  have hN : N.IsSymm := Matrix.IsSymm.ext fun a b => by simp [N, hM.apply a b]
  have hMN : ∀ a ∈ A, ∀ b ∈ A, M a b = d * N a b := fun a ha b hb =>
    (Int.mul_ediv_cancel' (hdM a ha b hb)).symm
  have hmodd : Odd m := (Nat.odd_mul.1 (hm ▸ hℓ)).2
  obtain ⟨x, hxj, hxA, hx⟩ := exists_form_not_dvd hN hj hmodd fun p hp hpm => by
    by_contra! hall
    have h1 : d * p ∣ ℓ := hm ▸ mul_dvd_mul_left d hpm
    have h2 : d * p ∣ (A ×ˢ A).gcd fun q => (M q.1 q.2).natAbs := by
      refine Finset.dvd_gcd fun q hq => ?_
      obtain ⟨ha, hb⟩ := mem_product.1 hq
      rw [← Int.natCast_dvd, hMN _ ha _ hb]
      push_cast
      exact mul_dvd_mul_left _ (hall _ ha _ hb)
    have h3 : d * p ∣ d * 1 := by rw [mul_one]; exact Nat.dvd_gcd h1 h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd0) h3))
  refine ⟨x, hxj, hxA, fun a ha b hb => ?_⟩
  have hQ : formValue M x = d * formValue N x := by
    rw [formValue_eq_sum M hxA, formValue_eq_sum N hxA, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b hb => by rw [hMN a ha b hb]; ring
  have hone : Int.gcd (formValue N x) m = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpd' : (p : ℤ) ∣ (Int.gcd (formValue N x) m : ℤ) := Int.natCast_dvd_natCast.2 hpd
    exact hx p hp (Int.natCast_dvd_natCast.1 (hpd'.trans (Int.gcd_dvd_right _ _)))
      (hpd'.trans (Int.gcd_dvd_left _ _))
  rw [hQ, hm, Nat.cast_mul, Int.gcd_mul_left, hone, mul_one, Int.natAbs_natCast]
  exact hdM a ha b hb

end HenningsSmall
