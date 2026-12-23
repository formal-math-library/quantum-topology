import Canon.Lemmas.FoamCategories.Kirby.PolNonzero

/-!
# The symmetrised polynomial representation

A vector of the polynomial representation of `n + 1` parallel strands killed by all turnbacks is
determined by its signed counts in the degrees `0, …, n + 1`, each of which can be any scalar. So
the image of the symmetriser has one dimension in each of these degrees
(Hogancamp–Rose–Wedrich, Proposition Pol of symobj).

## Main results

* `FoamCat.Kirby.Pol.invariant_apply`: an invariant vector is constant up to sign in each degree.
* `FoamCat.Kirby.Pol.eq_zero_of_signedCount`: its signed counts determine it.
* `FoamCat.Kirby.Pol.exists_signedCount`: every value of a signed count is attained.
-/

namespace FoamCat.Kirby.Pol

open Equiv Finset

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The sign of a monomial is an involution. -/
theorem sign_mul_self (s : Fin n → Bool) : sign k s * sign k s = 1 := by
  rw [sign, ← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  split_ifs
  · rw [← mul_pow]; simp
  · rw [one_mul]

/-- Signs and weights: two monomials of one weight differ by a permutation of the strands. -/
theorem exists_perm_of_weight {s t : Fin n → Bool} (h : weight s = weight t) :
    ∃ w : Perm (Fin n), t = s ∘ w := by
  have hc : ∀ u : Fin n → Bool, Fintype.card {j // u j = true} = weight u := by
    intro u
    rw [Fintype.card_subtype, weight, sum_boole]
    rfl
  let e₁ : {j // t j = true} ≃ {j // s j = true} :=
    Fintype.equivOfCardEq (by rw [hc, hc, h])
  refine ⟨e₁.extendSubtype, funext fun j => ?_⟩
  by_cases hj : t j = true
  · exact hj.trans (extendSubtype_mem e₁ j hj).symm
  · have := extendSubtype_not_mem e₁ j hj
    simp_all

/-- In a vector killed by all turnbacks the signed coefficients depend on the degree alone. -/
theorem invariant_apply {f : (Fin (n + 1) → Bool) → k}
    (hf : ∀ i : Fin n, turn k i.castSucc i.succ f = 0) {s t : Fin (n + 1) → Bool}
    (h : weight s = weight t) : sign k t * f t = sign k s * f s := by
  obtain ⟨w, rfl⟩ := exists_perm_of_weight h
  clear h
  have hw : w ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top w
  induction hw using Submonoid.closure_induction generalizing s with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    by_cases hs : s i.castSucc = s i.succ
    · have : s ∘ swap i.castSucc i.succ = s := by
        funext j
        simp only [Function.comp_apply, swap_apply_def]
        split_ifs <;> simp_all
      rw [this]
    · have h0 : f s + f (s ∘ swap i.castSucc i.succ) = 0 := by
        simpa [turn_apply, hs] using congrFun (hf i) s
      rw [(weight_sign_swap (k := k) i s hs).2, eq_neg_of_add_eq_zero_right h0, neg_mul_neg]
  | one => rfl
  | mul u v _ _ hu hv =>
    rw [Perm.coe_mul, ← Function.comp_assoc, hv, hu]

/-- The weight of a monomial is at most the number of strands, and every such weight occurs. -/
theorem exists_weight {r : ℕ} (hr : r ≤ n) : ∃ s : Fin n → Bool, weight s = r := by
  refine ⟨fun j => decide ((j : ℕ) < r), ?_⟩
  rw [weight, sum_boole]
  simp [Fin.card_filter_val_lt, hr]

/-- The monomials of one degree among invariant vectors: the signed count is their common signed
coefficient times their number. -/
theorem signedCount_invariant {f : (Fin (n + 1) → Bool) → k}
    (hf : ∀ i : Fin n, turn k i.castSucc i.succ f = 0) (s : Fin (n + 1) → Bool) :
    signedCount k (weight s) f =
      (univ.filter fun t : Fin (n + 1) → Bool => weight t = weight s).card • (sign k s * f s) := by
  simp only [signedCount, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sum_filter, ← sum_const]
  exact sum_congr rfl fun t ht => invariant_apply hf (mem_filter.1 ht).2.symm

section Field

variable {k : Type*} [Field k] [CharZero k]

/-- An invariant vector is determined by its signed counts. -/
theorem eq_zero_of_signedCount {f : (Fin (n + 1) → Bool) → k}
    (hf : ∀ i : Fin n, turn k i.castSucc i.succ f = 0) (h : ∀ r, signedCount k r f = 0) :
    f = 0 := by
  funext s
  have hs := h (weight s)
  rw [signedCount_invariant hf, smul_eq_zero] at hs
  rcases hs with hs | hs
  · exact absurd (card_eq_zero.1 hs) (ne_empty_of_mem (mem_filter.2 ⟨mem_univ s, rfl⟩))
  · have := congrArg (sign k s * ·) hs
    simpa [← mul_assoc, sign_mul_self] using this

/-- In each degree up to the number of strands every scalar is the signed count of an invariant
vector of that degree alone. -/
theorem exists_signedCount {r : ℕ} (hr : r ≤ n + 1) (c : k) :
    ∃ f : (Fin (n + 1) → Bool) → k, (∀ i : Fin n, turn k i.castSucc i.succ f = 0) ∧
      signedCount k r f = c ∧ ∀ r', r' ≠ r → signedCount k r' f = 0 := by
  obtain ⟨s, rfl⟩ := exists_weight hr
  set N : k := ((univ.filter fun t : Fin (n + 1) → Bool => weight t = weight s).card : k)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2
    (card_ne_zero.2 ⟨s, mem_filter.2 ⟨mem_univ s, rfl⟩⟩)
  refine ⟨fun t => if weight t = weight s then sign k t * (c / N) else 0, fun i => ?_, ?_,
    fun r' hr' => sum_eq_zero fun t _ => ?_⟩
  · funext t
    by_cases ht : t i.castSucc = t i.succ
    · simp [turn_apply, ht]
    · simp only [turn_apply, if_neg ht, (weight_sign_swap (k := k) i t ht).1,
        (weight_sign_swap (k := k) i t ht).2, Pi.zero_apply]
      split_ifs <;> ring
  · simp only [signedCount, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_filter, sum_congr rfl (g := fun _ => c / N), sum_const, nsmul_eq_mul,
      mul_div_cancel₀ c hN]
    intro t ht
    rw [if_pos (mem_filter.1 ht).2, ← mul_assoc, sign_mul_self, one_mul]
  · rcases eq_or_ne (weight t) r' with h | h
    · simp only [if_pos h]
      rw [if_neg (h.trans_ne hr'), mul_zero]
    · rw [if_neg h]

end Field

end FoamCat.Kirby.Pol
