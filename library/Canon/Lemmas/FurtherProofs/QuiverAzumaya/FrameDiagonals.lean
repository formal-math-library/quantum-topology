import Canon.Lemmas.FurtherProofs.QuiverAzumaya.DiagonalPolynomial
import Mathlib.Algebra.BigOperators.Option

/-!
# Monomial counts with several diagonals

Sums of products of the numbers `powerCount`, with one argument that is distinguished, which are
polynomial along the diagonals of the distinguished argument and any other one.

* `FurtherProofs.QuiverAzumaya.eq_zero_of_polynomial_frames`: the vanishing, from that at `0`.
-/

open Finset Function

namespace FurtherProofs.QuiverAzumaya

/-- A sum of products of such numbers that is zero at zero and polynomial along the diagonals of the
first argument and each other one is zero where the first argument is the sum of the others. -/
theorem eq_zero_of_polynomial_frames {ι I : Type} [Fintype ι] [Fintype I] {ℓ : ℕ} (hℓ : 0 < ℓ)
    [Nonempty ι] {n : Option ι → ℕ} (hn : ∀ k, 0 < n k) (α : I → Option ι → ℕ)
    (hα : ∀ i k, α i k ≤ n k * (ℓ - 1)) {h : (Option ι → ℕ) → ℕ}
    (hh : ∀ a, h a = ∑ i, ∏ k, powerCount (n k) ℓ (a k) (α i k))
    (hpol : ∀ (i : ι) (a : Option ι → ℕ), ∃ (P : Polynomial ℂ) (N : ℕ), ∀ m ≥ N, ∀ a',
      a' none = a none + m → a' (some i) = a (some i) + m → (∀ k ≠ i, a' (some k) = a (some k)) →
        (h a' : ℂ) = P.eval (m : ℂ))
    (h0 : h 0 = 0) {a : Option ι → ℕ} (ha : a none ≡ ∑ i, a (some i) [MOD ℓ]) : h a = 0 := by
  classical
  -- one step, along the diagonals of one other argument
  have step (i : ι) (a b : Option ι → ℕ) (hab : ∀ k ≠ i, a (some k) = b (some k)) (hb : h b = 0)
      (hmod : a none + b (some i) ≡ b none + a (some i) [MOD ℓ]) : h a = 0 := by
    let τ (j : I) : ℂ :=
      ∏ k ∈ univ.erase i, (powerCount (n (some k)) ℓ (b (some k)) (α j (some k)) : ℂ)
    have hsum (c : Option ι → ℕ) (hc : ∀ k ≠ i, c (some k) = b (some k)) : (h c : ℂ) =
        ∑ j, τ j * (powerCount (n none) ℓ (c none) (α j none) *
          powerCount (n (some i)) ℓ (c (some i)) (α j (some i)) : ℕ) := by
      rw [hh, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.prod_option, ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc, mul_comm (τ j),
        Nat.cast_mul, Nat.cast_prod]
      exact congrArg _ (prod_congr rfl fun k hk => by rw [hc k (ne_of_mem_erase hk)])
    have key := eq_zero_of_polynomial_diagonals (hn none) (hn (some i)) hℓ τ (fun j => α j none)
      (fun j => α j (some i)) (fun j => hα j none) (fun j => hα j _) (fun c => ?_)
      ((hsum b fun _ _ => rfl).symm.trans (by rw [hb, Nat.cast_zero])) hmod
    · exact_mod_cast (hsum a hab).trans key
    · obtain ⟨P, N, hP⟩ := hpol i (update (update b none c) (some i) 0)
      refine ⟨P, N, fun k hk => ?_⟩
      have h1 := hP k hk (update (update b none (k + c)) (some i) k) (by simp [add_comm]) (by simp)
        fun k hk => by simp [hk]
      rw [hsum _ fun k hk => by simp [hk]] at h1
      simpa using h1
  suffices key : ∀ (S : Finset ι) (a : Option ι → ℕ), (∀ i ∉ S, a (some i) = 0) →
      a none ≡ ∑ i ∈ S, a (some i) [MOD ℓ] → h a = 0 from
    key univ a (fun i hi => absurd (mem_univ i) hi) ha
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha h1
    exact step (Classical.arbitrary ι) a 0 (fun k _ => ha k (notMem_empty k)) h0
      (by simpa [ha] using h1)
  | insert i S hi ih =>
    intro a ha h1
    rw [sum_insert hi] at h1
    refine step i a (update (update a none (∑ i ∈ S, a (some i))) (some i) 0)
      (fun k hk => by simp [hk]) (ih _ (fun k hk => ?_) ?_) (by simpa [add_comm] using h1)
    · by_cases hki : k = i
      · simp [hki]
      · simpa [hki] using ha k (by simp [hki, hk])
    · refine congrArg (· % ℓ) ?_
      rw [update_of_ne (by simp), update_self]
      exact sum_congr rfl fun k hk => by simp [ne_of_mem_of_not_mem hk hi]

end FurtherProofs.QuiverAzumaya
