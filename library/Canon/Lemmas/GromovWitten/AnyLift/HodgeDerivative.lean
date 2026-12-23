/-
The derivative of triple Hodge integrals in the weights.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.AnyInsertion
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.FlagNumber
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing
import Mathlib.RingTheory.Derivation.Basic

/-!
# The derivative of triple Hodge integrals in the weights

An integral against three dual Hodge polynomials is the power `g` of the product of the weights
times an exponential of Chern characters.  So a derivation of the coefficients inserts Chern
characters, and by Mumford's formula the derivative is a sum of integrals of the same kind.

## Main definitions

* `GromovWitten.AnyLift.tripleHodge`: the integral against three dual Hodge polynomials.
* `GromovWitten.AnyLift.mumfordTerm`: Mumford's formula without its Bernoulli factor.

## Main results

* `SplitProduct.derivation_taylorPart`: the derivative of a Taylor part along the weights.
* `GromovWitten.AnyLift.derivation_tripleHodge`: **the derivative of a triple Hodge integral**.
-/

noncomputable section

open Finset SplitProduct
open scoped Nat

namespace SplitProduct

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A derivation of a Taylor part acts on the weights. -/
theorem derivation_taylorPart (D : Derivation ℚ A A) (w : ℕ → A) (M : ℕ) {f : Multiset ℕ → A}
    (hf : ∀ c, D (f c) = 0) :
    D (taylorPart w M f) = ∑ p ∈ range ((M + 1) / 2),
      algebraMap ℚ A (1 / (2 * p + 1)) * D (w p) *
        taylorPart w (M - 1 - 2 * p) fun c => f (p ::ₘ c) := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [taylorPart_zero, hf]
    refine eq_of_natCast_mul_eq hM ?_
    have h1 : (M : A) * D (taylorPart w M f) = D (M * taylorPart w M f) := by
      rw [D.leibniz, ← map_natCast (algebraMap ℚ A), D.map_algebraMap]
      simp
    have h2 : ∀ p ∈ range ((M + 1) / 2),
        D (w p * taylorPart w (M - 1 - 2 * p) fun c => f (p ::ₘ c)) =
          D (w p) * (taylorPart w (M - 1 - 2 * p) fun c => f (p ::ₘ c)) +
          ∑ q ∈ range ((M - 1 - 2 * p + 1) / 2), algebraMap ℚ A (1 / (2 * q + 1)) * D (w q) *
            (w p * taylorPart w (M - 1 - 2 * p - 1 - 2 * q) fun c => f (p ::ₘ q ::ₘ c)) :=
      fun p hp => by
        rw [D.leibniz, ih _ (by have := Finset.mem_range.1 hp; omega) fun c => hf _, smul_eq_mul,
          smul_eq_mul, mul_sum, add_comm, mul_comm (D (w p))]
        exact congrArg _ (sum_congr rfl fun q _ => by ring)
    have h3 : ∑ p ∈ range ((M + 1) / 2), ∑ q ∈ range ((M - 1 - 2 * p + 1) / 2),
        algebraMap ℚ A (1 / (2 * q + 1)) * D (w q) *
          (w p * taylorPart w (M - 1 - 2 * p - 1 - 2 * q) fun c => f (p ::ₘ q ::ₘ c)) =
        ∑ q ∈ range ((M + 1) / 2), algebraMap ℚ A (1 / (2 * q + 1)) * D (w q) *
          (((M - 1 - 2 * q : ℕ) : A) * taylorPart w (M - 1 - 2 * q) fun c => f (q ::ₘ c)) := by
      simp only [natCast_mul_taylorPart, mul_sum, Finset.sum_sigma']
      refine Finset.sum_bij' (fun x _ => (⟨x.2, x.1⟩ : (_ : ℕ) × ℕ))
        (fun x _ => (⟨x.2, x.1⟩ : (_ : ℕ) × ℕ)) (fun x hx => ?_) (fun x hx => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) fun x _ => ?_
      · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
        omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
        omega
      · simp only [Multiset.cons_swap x.1 x.2,
          show M - 1 - 2 * x.1 - 1 - 2 * x.2 = M - 1 - 2 * x.2 - 1 - 2 * x.1 by omega]
    rw [h1, natCast_mul_taylorPart, map_sum, sum_congr rfl h2, sum_add_distrib, h3,
      ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨j, hj⟩ : ∃ j, M = 2 * p + 1 + j :=
      Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hp; omega)
    have e : algebraMap ℚ A (1 / (2 * p + 1)) * ((2 * p + 1 : ℕ) : A) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one, Nat.cast_mul, Nat.cast_two,
        one_div_mul_cancel (by positivity), map_one]
    push_cast at e
    rw [show M - 1 - 2 * p = j by omega, hj]
    push_cast
    linear_combination -(D (w p) * taylorPart w j fun c => f (p ::ₘ c)) * e

end SplitProduct

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The integral of `∏ ψ ^ d` against three dual Hodge polynomials. -/
def tripleHodge (w : Fin 3 → K) (g : ℕ) (d : Multiset ℕ) : K :=
  hodgeNumber g d (∏ i, dualHodgePolynomial g (w i))

/-- Mumford's formula for `ch_{2p+1}` without its Bernoulli factor, over the numbers `F` of psi
classes, the loop of the irreducible boundary having the factor `W`. -/
def mumfordTerm (W : K) (F : ℕ → Multiset ℕ → K) (g p : ℕ) (d : Multiset ℕ) : K :=
  F g ((2 * p + 2) ::ₘ d) - (d.map fun k => F g ((k + (2 * p + 1)) ::ₘ d.erase k)).sum +
    (1 / 2) * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
      ((if 0 < g then W * F (g - 1) (a ::ₘ (2 * p - a) ::ₘ d) else 0) +
        ∑ g' ∈ range (g + 1), splitMul (fun e => F g' (a ::ₘ e))
          (fun e => F (g - g') ((2 * p - a) ::ₘ e)) d)

/-- The weights of the Chern characters in three dual Hodge polynomials. -/
def hodgeWeight (w : Fin 3 → K) (p : ℕ) : K :=
  ∑ i, (-(w i)⁻¹) ^ (2 * p + 1) * (((2 * p + 1)! : ℕ) : K)

variable {w : Fin 3 → K}

/-- The Taylor parts are the integrals in the right degree. -/
theorem prod_pow_mul_taylorPart (hw : ∀ i, w i ≠ 0) (g i : ℕ) (d : Multiset ℕ) :
    (∏ i, w i) ^ g * taylorPart (hodgeWeight w) i
        (fun c => algebraMap ℚ K (hodgeCharNumber g c d)) =
      if d.sum + i + 3 = 3 * g + d.card then tripleHodge w g d else 0 := by
  split_ifs with h
  · exact (hodgeNumber_prod_dualHodgePolynomial_eq_taylorPart
      (fun _ _ d hi => hodgeNumber_X_eq_zero hi d) univ
      (fun i _ => mul_inv_cancel₀ (hw i)) g d h).symm
  · rw [taylorPart_eq_zero, mul_zero]
    intro c hc
    rw [hodgeCharNumber_eq_zero g c d fun h' => h (by rw [oddDegree] at hc; omega), map_zero]

/-- Above the dimension a triple Hodge integral vanishes. -/
theorem tripleHodge_eq_zero {g : ℕ} {d : Multiset ℕ} (h : 3 * g + d.card < d.sum + 3) :
    tripleHodge w g d = 0 :=
  hodgeNumber_prod_dualHodgePolynomial_eq_zero g d w h

/-- Above the dimension Mumford's formula vanishes. -/
theorem mumfordTerm_tripleHodge_eq_zero (W : K) {g p : ℕ} {d : Multiset ℕ}
    (h : 3 * g + d.card < d.sum + (2 * p + 1) + 3) : mumfordTerm W (tripleHodge w) g p d = 0 := by
  have h1 : tripleHodge w g ((2 * p + 2) ::ₘ d) = 0 :=
    tripleHodge_eq_zero (by rw [Multiset.card_cons, Multiset.sum_cons]; omega)
  have h2 : (d.map fun k => tripleHodge w g ((k + (2 * p + 1)) ::ₘ d.erase k)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    have := Multiset.sum_erase hk
    refine tripleHodge_eq_zero ?_
    rw [Multiset.card_cons, Multiset.card_erase_add_one hk, Multiset.sum_cons]
    omega
  rw [mumfordTerm, h1, h2, Finset.sum_eq_zero fun a ha => ?_]
  · simp
  have ha' := Finset.mem_range.1 ha
  rw [Finset.sum_eq_zero fun g' hg' => ?_, add_zero]
  · split_ifs with hg
    · rw [tripleHodge_eq_zero (by simp only [Multiset.card_cons, Multiset.sum_cons]; omega),
        mul_zero, mul_zero]
    · rw [mul_zero]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  obtain rfl := Multiset.mem_antidiagonal.1 hq
  have := Finset.mem_range.1 hg'
  simp only [Multiset.card_add, Multiset.sum_add] at h
  dsimp only
  by_cases h3 : 3 * g' + (a ::ₘ q.1).card < (a ::ₘ q.1).sum + 3
  · rw [tripleHodge_eq_zero h3, zero_mul]
  · refine mul_eq_zero_of_right _ (tripleHodge_eq_zero ?_)
    simp only [Multiset.card_cons, Multiset.sum_cons] at h3 ⊢
    omega

/-- The Taylor parts of the product of two integrals. -/
theorem prod_pow_mul_taylorPart_splitMul (hw : ∀ i, w i ≠ 0) {g g' i : ℕ} {d d' : Multiset ℕ}
    (h : d.sum + d'.sum + i + 6 = 3 * (g + g') + (d.card + d'.card)) :
    (∏ i, w i) ^ (g + g') * taylorPart (hodgeWeight w) i
        (splitMul (fun c => algebraMap ℚ K (hodgeCharNumber g c d))
          fun c => algebraMap ℚ K (hodgeCharNumber g' c d')) =
      tripleHodge w g d * tripleHodge w g' d' := by
  rw [taylorPart_splitMul, mul_sum]
  have e : ∀ j ∈ range (i + 1), (∏ i, w i) ^ (g + g') *
      ((taylorPart (hodgeWeight w) j fun c => algebraMap ℚ K (hodgeCharNumber g c d)) *
        taylorPart (hodgeWeight w) (i - j) fun c => algebraMap ℚ K (hodgeCharNumber g' c d')) =
      (if d.sum + j + 3 = 3 * g + d.card then tripleHodge w g d else 0) *
        if d'.sum + (i - j) + 3 = 3 * g' + d'.card then tripleHodge w g' d' else 0 := fun j _ => by
    rw [← prod_pow_mul_taylorPart hw, ← prod_pow_mul_taylorPart hw]
    ring
  rw [sum_congr rfl e]
  by_cases hj : ∃ j ∈ range (i + 1), d.sum + j + 3 = 3 * g + d.card
  · obtain ⟨j, hj, hd⟩ := hj
    have := Finset.mem_range.1 hj
    rw [sum_eq_single_of_mem j hj fun k _ hk => by rw [if_neg (by omega), zero_mul], if_pos hd,
      if_pos (by omega)]
  · push Not at hj
    rw [Finset.sum_eq_zero fun j hj' => by rw [if_neg (hj j hj'), zero_mul]]
    by_cases h3 : 3 * g + d.card < d.sum + 3
    · rw [tripleHodge_eq_zero h3, zero_mul]
    · rw [tripleHodge_eq_zero (d := d') (by
        have := hj (3 * g + d.card - d.sum - 3)
        rw [Finset.mem_range] at this
        omega), mul_zero]

/-- **Mumford's formula for the Taylor parts** with one more Chern character. -/
theorem prod_pow_mul_taylorPart_cons (hw : ∀ i, w i ≠ 0) {g p i : ℕ} {d : Multiset ℕ}
    (h : d.sum + (2 * p + 1 + i) + 3 = 3 * g + d.card) :
    (∏ i, w i) ^ g * taylorPart (hodgeWeight w) i
        (fun c => algebraMap ℚ K (hodgeCharNumber g (p ::ₘ c) d)) =
      algebraMap ℚ K (bernoulli (2 * p + 2) / ((2 * p + 2)! : ℕ)) *
        mumfordTerm (∏ i, w i) (tripleHodge w) g p d := by
  have e : (fun c => algebraMap ℚ K (hodgeCharNumber g (p ::ₘ c) d)) = fun c =>
      algebraMap ℚ K (bernoulli (2 * p + 2) / ((2 * p + 2)! : ℕ)) *
        (algebraMap ℚ K (hodgeCharNumber g c ((2 * p + 2) ::ₘ d)) +
          (-1) * (d.map fun k => algebraMap ℚ K
            (hodgeCharNumber g c ((k + (2 * p + 1)) ::ₘ d.erase k))).sum +
          (1 / 2) * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
            ((if 0 < g then 1 else 0) *
                algebraMap ℚ K (hodgeCharNumber (g - 1) c (a ::ₘ (2 * p - a) ::ₘ d)) +
              ∑ g' ∈ range (g + 1), (d.antidiagonal.map fun q =>
                splitMul (fun c => algebraMap ℚ K (hodgeCharNumber g' c (a ::ₘ q.1)))
                  (fun c => algebraMap ℚ K (hodgeCharNumber (g - g') c ((2 * p - a) ::ₘ q.2)))
                  c).sum)) := by
    funext c
    have hs : ∀ s : Multiset ℚ, algebraMap ℚ K s.sum = (s.map (algebraMap ℚ K)).sum :=
      map_multiset_sum (algebraMap ℚ K)
    have h2 : algebraMap ℚ K (1 / 2) = 1 / 2 := by simp
    rw [hodgeCharNumber_cons_eq, insertionStep, map_mul, map_add, map_sub, map_mul, hs, map_sum,
      h2, neg_one_mul, ← sub_eq_add_neg]
    simp only [Multiset.map_map, Function.comp_def, map_mul, map_add, map_sum, map_pow, map_neg,
      map_one, hs, splitMul]
    congr 3
    refine sum_congr rfl fun a _ => ?_
    congr 2
    · split_ifs <;> simp
    · exact sum_congr rfl fun g' _ => Multiset.sum_map_sum_map _ _
  simp only [e, taylorPart_const_mul, taylorPart_add, taylorPart_sum, taylorPart_multiset_sum]
  rw [mul_left_comm, mumfordTerm]
  congr 1
  rw [mul_add, mul_add, prod_pow_mul_taylorPart hw, if_pos (by
    rw [Multiset.card_cons, Multiset.sum_cons]; omega), sub_eq_add_neg, mul_left_comm,
    mul_left_comm ((∏ i, w i) ^ g) (1 / 2), neg_one_mul]
  congr 2
  · congr 1
    rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun k hk => ?_)
    have := Multiset.sum_erase hk
    rw [prod_pow_mul_taylorPart hw, if_pos]
    rw [Multiset.card_cons, Multiset.card_erase_add_one hk, Multiset.sum_cons]
    omega
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [mul_left_comm, mul_add]
    congr 2
    · split_ifs with hg
      · obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
        rw [one_mul, Nat.succ_eq_add_one, pow_succ', mul_assoc, Nat.add_sub_cancel,
          prod_pow_mul_taylorPart hw, if_pos]
        simp only [Multiset.card_cons, Multiset.sum_cons]
        omega
      · rw [zero_mul, mul_zero]
    · rw [mul_sum]
      refine sum_congr rfl fun g' hg' => ?_
      have := Finset.mem_range.1 hg'
      rw [splitMul, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
      obtain rfl := Multiset.mem_antidiagonal.1 hq
      obtain ⟨g'', hg''⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 this)
      obtain rfl := hg''
      rw [Nat.add_sub_cancel_left, prod_pow_mul_taylorPart_splitMul hw]
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add, Multiset.sum_add] at h ⊢
      omega

/-- The logarithmic derivative of the product of the weights. -/
theorem derivation_prod_weights (D : Derivation ℚ K K) (hw : ∀ i, w i ≠ 0) :
    D (∏ i, w i) = (∏ i, w i) * ∑ i, D (w i) / w i := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp only [D.leibniz, smul_eq_mul]
  field_simp
  ring

/-- **The derivative of a triple Hodge integral** in the weights. -/
theorem derivation_tripleHodge (D : Derivation ℚ K K) (hw : ∀ i, w i ≠ 0) (g : ℕ)
    (d : Multiset ℕ) {N : ℕ} (hN : 3 * g + d.card ≤ 2 * N) :
    D (tripleHodge w g d) = g * (∑ i, D (w i) / w i) * tripleHodge w g d +
      ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
        (∑ i, D (w i) / w i ^ (2 * p + 2)) *
        mumfordTerm (∏ i, w i) (tripleHodge w) g p d := by
  by_cases h0 : 3 * g + d.card < d.sum + 3
  · rw [tripleHodge_eq_zero h0, map_zero, mul_zero, zero_add]
    exact (Finset.sum_eq_zero fun p _ => by
      rw [mumfordTerm_tripleHodge_eq_zero _ (by omega), mul_zero]).symm
  obtain ⟨M, hM⟩ : ∃ M, d.sum + M + 3 = 3 * g + d.card :=
    ⟨3 * g + d.card - d.sum - 3, by omega⟩
  set W := ∏ i, w i with hW
  have hW0 : W ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  have e : tripleHodge w g d = W ^ g * taylorPart (hodgeWeight w) M
      fun c => algebraMap ℚ K (hodgeCharNumber g c d) := by
    rw [prod_pow_mul_taylorPart hw, if_pos hM]
  have hDW : D W = W * ∑ i, D (w i) / w i := derivation_prod_weights D hw
  have hθ : ∀ p, D (hodgeWeight w p) = ((2 * p + 1 : ℕ) : K) * (((2 * p + 1)! : ℕ) : K) *
      ∑ i, D (w i) / w i ^ (2 * p + 2) := fun p => by
    rw [hodgeWeight, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := hw i
    simp only [D.leibniz, D.leibniz_pow, map_neg, D.leibniz_inv, D.map_natCast, smul_eq_mul,
      nsmul_eq_mul, mul_zero, zero_add, Nat.add_sub_cancel, (even_two_mul p).neg_pow, inv_pow]
    field_simp
    ring
  have hterm : ∀ p ∈ range ((M + 1) / 2), W ^ g * (algebraMap ℚ K (1 / (2 * p + 1)) *
      D (hodgeWeight w p) * taylorPart (hodgeWeight w) (M - 1 - 2 * p)
        fun c => algebraMap ℚ K (hodgeCharNumber g (p ::ₘ c) d)) =
      algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) * (∑ i, D (w i) / w i ^ (2 * p + 2)) *
        mumfordTerm W (tripleHodge w) g p d := fun p hp => by
    have := Finset.mem_range.1 hp
    have hq : algebraMap ℚ K (1 / (2 * p + 1)) * (((2 * p + 1 : ℕ) : K) *
        (((2 * p + 1)! : ℕ) : K)) * algebraMap ℚ K (bernoulli (2 * p + 2) / ((2 * p + 2)! : ℕ)) =
        algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) := by
      rw [← map_natCast (algebraMap ℚ K), ← map_natCast (algebraMap ℚ K), ← map_mul, ← map_mul,
        ← map_mul, Nat.factorial_succ (2 * p + 1)]
      congr 1
      have h1 : (((2 * p + 1)! : ℕ) : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero _
      push_cast
      field_simp
      ring
    rw [mul_left_comm, prod_pow_mul_taylorPart_cons hw (by omega), hθ, ← hq]
    ring
  have hT := derivation_taylorPart D (hodgeWeight w) M
    (f := fun c => algebraMap ℚ K (hodgeCharNumber g c d)) fun c => D.map_algebraMap _
  rw [← sum_subset (range_mono (by omega : (M + 1) / 2 ≤ N)) fun p _ hp => by
    rw [mumfordTerm_tripleHodge_eq_zero _ (by rw [Finset.mem_range] at hp; omega), mul_zero],
    ← sum_congr rfl hterm, ← mul_sum, ← hT, e,
    D.leibniz, D.leibniz_pow, hDW, smul_eq_mul, smul_eq_mul, add_comm]
  congr 1
  rcases g with _ | g
  · simp
  · rw [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    ring

end GromovWitten.AnyLift
