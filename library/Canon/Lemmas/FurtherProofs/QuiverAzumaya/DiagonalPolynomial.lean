import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Monomial counts that are polynomial along the diagonals

A quantum plane at a root of unity of order `ℓ` is free over the `ℓ`-th powers of its variables, so
the dimensions of its homogeneous parts, twisted by characters of a finite group, are sums of the
numbers `powerCount d ℓ a α`. If a sum of products of two such numbers, for two planes, is
polynomial along every diagonal, then it is one product of linear forms on all pairs of degrees
whose difference has a given class modulo `ℓ`, and it vanishes there as soon as it does at one of
these pairs.

* `FurtherProofs.QuiverAzumaya.powerCount`: the numbers.
* `FurtherProofs.QuiverAzumaya.eq_zero_of_polynomial_diagonals`: the vanishing.
-/

open Polynomial Finset

namespace FurtherProofs.QuiverAzumaya

/-- The number of monomials of degree `a` in `d` variables whose exponents are those of a fixed
monomial of degree `α` plus multiples of `ℓ`. -/
def powerCount (d ℓ a α : ℕ) : ℕ :=
  if α ≤ a ∧ ℓ ∣ a - α then ((a - α) / ℓ + d - 1).choose (d - 1) else 0

/-- A product with a factor for each of the multiples `ℓ, …, D ℓ` vanishes at minus these. -/
theorem prod_add_mul_eq_zero {D ℓ m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ D) {z : ℂ} (hz : z = -(ℓ * m)) :
    ∏ j ∈ range D, (z + ℓ * (j + 1)) = 0 := by
  refine prod_eq_zero (mem_range.2 (by omega : m - 1 < D)) ?_
  rw [hz, Nat.cast_sub h1]
  ring

/-- The number of monomials is a polynomial on the class of `α` modulo `ℓ`. -/
theorem powerCount_eq {D ℓ a α : ℕ} (hℓ : 0 < ℓ) (hα : α ≤ (D + 1) * (ℓ - 1)) :
    (D.factorial * ℓ ^ D : ℂ) * powerCount (D + 1) ℓ a α =
      if a ≡ α [MOD ℓ] then ∏ j ∈ range D, ((a - α : ℂ) + ℓ * (j + 1)) else 0 := by
  unfold powerCount
  by_cases h : α ≤ a ∧ ℓ ∣ a - α
  · obtain ⟨hle, m, hm⟩ := h
    obtain rfl : a = α + ℓ * m := by omega
    have hmod : α + ℓ * m ≡ α [MOD ℓ] := by simp [Nat.ModEq]
    rw [if_pos ⟨hle, m, hm⟩, if_pos hmod, hm, Nat.mul_div_cancel_left m hℓ]
    have e := Nat.ascFactorial_eq_factorial_mul_choose m D
    rw [Nat.ascFactorial_eq_prod_range] at e
    have e' : ((D.factorial * (m + D).choose D : ℕ) : ℂ) = ∏ j ∈ range D, ((m : ℂ) + (j + 1)) := by
      rw [← e]
      push_cast
      exact prod_congr rfl fun j _ => by ring
    rw [show m + (D + 1) - 1 = m + D by omega, Nat.add_sub_cancel, mul_right_comm, ← Nat.cast_mul,
      e', ← card_range D, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring
  · rw [if_neg h, Nat.cast_zero, mul_zero]
    split_ifs with hmod
    · have hlt : a < α := by
        by_contra hle
        exact h ⟨not_lt.1 hle, (Nat.modEq_iff_dvd' (not_lt.1 hle)).1 hmod.symm⟩
      obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hlt.le).1 hmod
      refine (prod_add_mul_eq_zero (m := m) ?_ ?_ ?_).symm
      · rcases Nat.eq_zero_or_pos m with rfl | h1
        · omega
        · exact h1
      · by_contra hD
        have : ℓ * (D + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ (by omega)
        have h2 : (D + 1) * (ℓ - 1) < ℓ * (D + 1) := by
          rw [mul_comm ℓ]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have : α = a + ℓ * m := by omega
        rw [this]
        push_cast
        ring
    · rfl

/-- The products vanish at `-1, …, -D` on the class of these numbers. -/
theorem prod_neg_sub_eq_zero {D ℓ n α : ℕ} (hℓ : 0 < ℓ) (h1 : 1 ≤ n) (hn : n ≤ D)
    (hα : α ≤ (D + 1) * (ℓ - 1)) (h : n * (ℓ - 1) ≡ α [MOD ℓ]) :
    ∏ j ∈ range D, ((-n - α : ℂ) + ℓ * (j + 1)) = 0 := by
  have h2 : ℓ ∣ α + n := by
    have h3 := h.add_right n
    rw [show n * (ℓ - 1) + n = ℓ * n by rw [← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hℓ, mul_comm]] at h3
    exact (Nat.modEq_zero_iff_dvd.1 (h3.symm.trans (Nat.modEq_zero_iff_dvd.2 ⟨n, rfl⟩)))
  obtain ⟨m, hm⟩ := h2
  refine prod_add_mul_eq_zero (m := m) ?_ ?_ ?_
  · rcases Nat.eq_zero_or_pos m with rfl | h1'
    · omega
    · exact h1'
  · by_contra hD
    have h3 : ℓ * (D + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ (by omega)
    have h4 : (D + 1) * (ℓ - 1) + (D + 1) = ℓ * (D + 1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ, mul_comm]
    omega
  · have : (α : ℂ) + n = ℓ * m := by exact_mod_cast hm
    rw [← this]
    ring

/-- A product of `D + E` monic linear polynomials in degree at least `D + E`. -/
theorem coeff_prod_mul_prod {D E m : ℕ} (hm : D + E ≤ m) (s t : ℕ → ℂ) :
    ((∏ j ∈ range D, (X + C (s j))) * ∏ j ∈ range E, (X + C (t j))).coeff m =
      if m = D + E then 1 else 0 := by
  have h : ∀ (n : ℕ) (s : ℕ → ℂ), (∏ j ∈ range n, (X + C (s j))).Monic ∧
      (∏ j ∈ range n, (X + C (s j))).natDegree = n := fun n s =>
    ⟨monic_prod_of_monic _ _ fun j _ => monic_X_add_C _, by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
      simp⟩
  have hdeg := (h D s).1.natDegree_mul (h E t).1
  rw [(h D s).2, (h E t).2] at hdeg
  split_ifs with he
  · rw [he, ← hdeg]
    exact ((h D s).1.mul (h E t).1).coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Polynomial diagonals.** A sum of products of two such numbers that is polynomial along every
diagonal, for large arguments, and zero at one pair is zero at all pairs whose difference is the
same modulo `ℓ`. -/
theorem eq_zero_of_polynomial_diagonals {ι : Type*} [Fintype ι] {d e ℓ : ℕ} (hd : 0 < d)
    (he : 0 < e) (hℓ : 0 < ℓ) (τ : ι → ℂ) (α β : ι → ℕ) (hα : ∀ i, α i ≤ d * (ℓ - 1))
    (hβ : ∀ i, β i ≤ e * (ℓ - 1))
    (hpol : ∀ c : ℕ, ∃ (P : Polynomial ℂ) (K : ℕ), ∀ k ≥ K,
      ∑ i, τ i * (powerCount d ℓ (k + c) (α i) * powerCount e ℓ k (β i) : ℕ) = P.eval (k : ℂ))
    {a₀ b₀ : ℕ} (h0 : ∑ i, τ i * (powerCount d ℓ a₀ (α i) * powerCount e ℓ b₀ (β i) : ℕ) = 0)
    {a b : ℕ} (hab : a + b₀ ≡ a₀ + b [MOD ℓ]) :
    ∑ i, τ i * (powerCount d ℓ a (α i) * powerCount e ℓ b (β i) : ℕ) = 0 := by
  classical
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_one.2 hd
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_one.2 he
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  let δ : ℕ := a₀ + b₀ * (ℓ - 1)
  let T : ℕ → Finset ι := fun r => univ.filter fun i => r + δ ≡ α i [MOD ℓ] ∧ r ≡ β i [MOD ℓ]
  let G : ℕ → ℂ → ℂ → ℂ := fun r x y => ∑ i ∈ T r, τ i *
    ((∏ j ∈ range D, (x - α i + ℓ * (j + 1))) * ∏ j ∈ range E, (y - β i + ℓ * (j + 1)))
  let N : ℂ := (D.factorial * ℓ ^ D) * (E.factorial * ℓ ^ E)
  have hN : N ≠ 0 := by
    simp [N, hℓ', Nat.factorial_ne_zero]
  -- the sum is a polynomial in both arguments on the class of `(r + δ, r)`
  have hG : ∀ {r a b : ℕ}, a ≡ r + δ [MOD ℓ] → b ≡ r [MOD ℓ] →
      N * ∑ i, τ i * (powerCount (D + 1) ℓ a (α i) * powerCount (E + 1) ℓ b (β i) : ℕ) =
        G r a b := fun {r a b} ha hb => by
    rw [mul_sum]
    simp only [G, T]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have e1 := powerCount_eq (a := a) hℓ (hα i)
    have e2 := powerCount_eq (a := b) hℓ (hβ i)
    rw [Nat.cast_mul, show N * (τ i * ((powerCount (D + 1) ℓ a (α i) : ℂ) *
      (powerCount (E + 1) ℓ b (β i) : ℂ))) = τ i * (((D.factorial * ℓ ^ D : ℂ) *
      powerCount (D + 1) ℓ a (α i)) * ((E.factorial * ℓ ^ E : ℂ) *
      powerCount (E + 1) ℓ b (β i))) by simp only [N]; ring, e1, e2]
    have h1 : a ≡ α i [MOD ℓ] ↔ r + δ ≡ α i [MOD ℓ] := ⟨ha.symm.trans, ha.trans⟩
    have h2 : b ≡ β i [MOD ℓ] ↔ r ≡ β i [MOD ℓ] := ⟨hb.symm.trans, hb.trans⟩
    simp only [h1, h2]
    by_cases hr1 : r + δ ≡ α i [MOD ℓ] <;> by_cases hr2 : r ≡ β i [MOD ℓ] <;> simp [hr1, hr2]
  -- along a diagonal this polynomial does not depend on the class
  let S : ℕ → ℕ → ℂ[X] := fun r c => ∑ i ∈ T r, C (τ i) *
    ((∏ j ∈ range D, (X + C (((δ + ℓ * c : ℕ) : ℂ) - α i + ℓ * (j + 1)))) *
      ∏ j ∈ range E, (X + C (-(β i : ℂ) + ℓ * (j + 1))))
  have hS : ∀ r c x, (S r c).eval x = G r (x + (δ + ℓ * c : ℕ)) x := fun r c x => by
    simp only [S, G, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    refine sum_congr rfl fun i _ => ?_
    congr 2 <;> exact prod_congr rfl fun j _ => by ring
  have hS0 : ∀ r c, S 0 c = S r c := fun r c => by
    obtain ⟨P, K, hP⟩ := hpol (δ + ℓ * c)
    have h : ∀ r, S r c = C N * P := fun r => by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun m : ℕ => ((r + ℓ * (K + m) : ℕ) : ℂ)) (fun m m' h => ?_) fun m => ?_)
      · simpa [hℓ.ne'] using Nat.cast_injective (R := ℂ) h
      · have hk : K ≤ r + ℓ * (K + m) := by nlinarith
        have e := hG (r := r) (a := r + ℓ * (K + m) + (δ + ℓ * c)) (b := r + ℓ * (K + m))
          (by rw [← add_assoc, add_right_comm r]; simp [Nat.ModEq]) (by simp [Nat.ModEq])
        simp only [Set.mem_ofPred_eq, hS, eval_mul, eval_C]
        rw [← hP _ hk, e]
        push_cast
        rfl
    exact (h 0).trans (h r).symm
  -- its roots
  let c₀ : ℂ := ∑ i ∈ T 0, τ i
  have hroots : ∀ c, E ≤ c → S 0 c = C c₀ *
      ((∏ j ∈ range D, (X + C (((δ + ℓ * c : ℕ) : ℂ) + (j + 1)))) *
        ∏ j ∈ range E, (X + C ((j : ℂ) + 1))) := fun c hc => by
    have hle : E ≤ δ + ℓ * c :=
      (hc.trans (Nat.le_mul_of_pos_left c hℓ)).trans (Nat.le_add_left _ _)
    let n : ℕ → ℕ := fun i => if i < E then i + 1 else (δ + ℓ * c) + (i - E) + 1
    refine sub_eq_zero.1 (eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range (D + E))
      (v := fun i => -(n i : ℂ)) ?_ ?_ ?_)
    · intro i _ j _ h
      have h' : n i = n j := Nat.cast_injective (R := ℂ) (neg_injective h)
      simp only [n] at h'
      split_ifs at h' <;> omega
    · rw [card_range, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_prod_mul_prod hm]
      simp only [S, finsetSum_coeff, coeff_C_mul, coeff_prod_mul_prod hm, c₀]
      rw [← sum_mul, sub_self]
    · intro i hi
      rw [eval_sub, sub_eq_zero]
      simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
      by_cases hiE : i < E
      · have hn : (n i : ℂ) = (i + 1 : ℕ) := by simp [n, hiE]
        have e : ∏ j ∈ range E, (-((i + 1 : ℕ) : ℂ) + ((j : ℂ) + 1)) = 0 :=
          prod_eq_zero (mem_range.2 hiE) (by push_cast; ring)
        rw [hn, hS0 ((i + 1) * (ℓ - 1)) c, hS, e, mul_zero, mul_zero]
        exact sum_eq_zero fun i' hi' => by
          rw [prod_neg_sub_eq_zero hℓ (by omega) hiE (hβ i') (mem_filter.1 hi').2.2, mul_zero,
            mul_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiE)
        have hk : k < D := by
          have := mem_range.1 hi
          omega
        have hn : -(n (E + k) : ℂ) = -((k + 1 : ℕ) : ℂ) - (δ + ℓ * c : ℕ) := by
          simp only [n, if_neg hiE, Nat.add_sub_cancel_left]
          push_cast
          ring
        have e : ∏ j ∈ range D, (-((k + 1 : ℕ) : ℂ) - (δ + ℓ * c : ℕ) +
            (((δ + ℓ * c : ℕ) : ℂ) + ((j : ℂ) + 1))) = 0 :=
          prod_eq_zero (mem_range.2 hk) (by push_cast; ring)
        have hδ : (k + 1 + δ) * (ℓ - 1) + δ ≡ (k + 1) * (ℓ - 1) [MOD ℓ] := by
          rw [add_mul, add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ]
          simp [Nat.ModEq]
        rw [hn, hS0 ((k + 1 + δ) * (ℓ - 1)) c, hS, e, zero_mul, mul_zero]
        exact sum_eq_zero fun i' hi' => by
          rw [sub_add_cancel, prod_neg_sub_eq_zero hℓ (by omega) hk (hα i')
            (hδ.symm.trans (mem_filter.1 hi').2.1), zero_mul, mul_zero]
  -- so the polynomial in both arguments is a multiple of one product
  have hprod : ∀ r (x y : ℂ), G r x y =
      c₀ * ((∏ j ∈ range D, (x + (j + 1))) * ∏ j ∈ range E, (y + (j + 1))) := fun r x y => by
    let A : ℂ[X] := ∑ i ∈ T r, C (τ i) * ((∏ j ∈ range D, (X + C (-(α i : ℂ) + ℓ * (j + 1)))) *
      C (∏ j ∈ range E, (y - β i + ℓ * (j + 1))))
    let B : ℂ[X] := C c₀ * ((∏ j ∈ range D, (X + C ((j : ℂ) + 1))) *
      C (∏ j ∈ range E, (y + (j + 1))))
    have hA : ∀ x, A.eval x = G r x y := fun x => by
      simp only [A, G, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
      refine sum_congr rfl fun i _ => ?_
      congr 2
      exact prod_congr rfl fun j _ => by ring
    have hB : ∀ x, B.eval x =
        c₀ * ((∏ j ∈ range D, (x + (j + 1))) * ∏ j ∈ range E, (y + (j + 1))) := fun x => by
      simp only [B, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [← hA, ← hB]
    refine congrArg (eval x) (eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => y + ((δ + ℓ * (E + m) : ℕ) : ℂ)) (fun m m' h => ?_) fun m => ?_))
    · have h1 := Nat.cast_injective (R := ℂ) (add_left_cancel h)
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hℓ (Nat.add_left_cancel h1))
    · have h1 := congrArg (eval y) ((hS0 r (E + m)).symm.trans (hroots (E + m) (by omega)))
      rw [hS] at h1
      simp only [Set.mem_ofPred_eq, hA, hB]
      rw [h1]
      simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
      congr 2
      exact prod_congr rfl fun j _ => by ring
  have hδ : a₀ ≡ b₀ + δ [MOD ℓ] := by
    rw [add_left_comm, add_comm b₀, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ]
    simp [Nat.ModEq]
  have hc₀ : c₀ = 0 := by
    have h1 := hG hδ rfl
    rw [h0, mul_zero, hprod] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_right (mul_ne_zero ?_ ?_) <;>
    · refine prod_ne_zero_iff.2 fun j _ => ?_
      rw [← add_assoc, ← Nat.cast_add]
      exact Nat.cast_add_one_ne_zero _
  have h2 : a ≡ b + δ [MOD ℓ] := Nat.ModEq.add_right_cancel' b₀ <| hab.trans <| by
    rw [add_comm a₀, add_assoc, add_comm δ]
    exact hδ.add_left b
  have h1 := hG h2 rfl
  rw [hprod, hc₀, zero_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hN

end FurtherProofs.QuiverAzumaya
