import Canon.Lemmas.FoamCategories.ColouredKR.RootReduction
import Canon.Lemmas.FoamCategories.ColouredKR.RootSubstitution
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# An alphabet whose inverse series is short

Let `E` be the generating polynomial of `m` variables and `M = m + d`.  Modulo the polynomials
that multiply the Vandermonde determinant into the ideal of the `M`th powers of the variables,
the inverse series of `E` stops at degree `d`.  The monomial of the exponents of the determinant
shifted by a partition in a box of `m` rows and `d` columns shows that products of elementary
symmetric polynomials for such shapes do not vanish there.

## Main results

* `FoamCat.exists_short_inverse`: the ring, the two polynomials and the products that survive.
-/

open MvPolynomial

namespace FoamCat

/-- A permutation that adds a set to the exponents in the same way as the identity adds a set
closed upwards is the identity. -/
theorem eq_id_of_shift {m : ℕ} {S S₀ : Finset (Fin m)} (τ : Equiv.Perm (Fin m))
    (hS₀ : ∀ i j : Fin m, i ≤ j → i ∈ S₀ → j ∈ S₀)
    (h : ∀ j : Fin m, (τ j : ℕ) + (if j ∈ S then 1 else 0) = j + (if j ∈ S₀ then 1 else 0)) :
    τ = 1 ∧ S = S₀ := by
  have hle : ∀ n, ∀ j : Fin m, m ≤ (j : ℕ) + n → (τ j : ℕ) ≤ j := by
    intro n
    induction n with
    | zero => exact fun j hj => absurd hj (by omega)
    | succ n ih =>
      intro j hj
      by_contra hlt
      have hj' := h j
      have hmem : j ∈ S₀ := by
        by_contra hn
        rw [if_neg hn] at hj'
        omega
      rw [if_pos hmem] at hj'
      have hτ : (τ j : ℕ) = j + 1 := by omega
      have hlt' : (j : ℕ) + 1 < m := hτ ▸ (τ j).isLt
      set j' : Fin m := ⟨j + 1, hlt'⟩ with hj'def
      have h₁ := h j'
      rw [if_pos (hS₀ j j' (Fin.le_def.2 (Nat.le_succ _)) hmem)] at h₁
      have h₂ := ih j' (show m ≤ (j : ℕ) + 1 + n by omega)
      have h₃ : τ j' ≠ τ j := fun e => by
        have := congrArg Fin.val (τ.injective e)
        simp [hj'def] at this
      rw [Ne, Fin.ext_iff] at h₃
      have h₄ : (j' : ℕ) = j + 1 := rfl
      split_ifs at h₁ <;> omega
  have hid : ∀ n, ∀ j : Fin m, (j : ℕ) < n → τ j = j := by
    intro n
    induction n with
    | zero => exact fun j hj => absurd hj (by omega)
    | succ n ih =>
      intro j hj
      refine Fin.ext (le_antisymm (hle m j (by omega)) ?_)
      by_contra hlt
      have := τ.injective (ih (τ j) (by omega))
      omega
  have hτ : τ = 1 := Equiv.ext fun j => hid m j j.isLt
  refine ⟨hτ, Finset.ext fun j => ?_⟩
  have hj := h j
  rw [hτ, Equiv.Perm.one_apply] at hj
  by_cases h₁ : j ∈ S <;> by_cases h₂ : j ∈ S₀ <;> simp_all

/-- The root polynomial of a product of linear generating polynomials. -/
theorem rootPoly_prod_lin {ι A : Type*} [CommRing A] (s : Finset ι) (z : ι → A) :
    (∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)).natDegree ≤ s.card ∧
      rootPoly (∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)).coeff s.card =
        ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPoly_zero]
  | insert i s hi ih =>
    have h1 : (1 + Polynomial.C (z i) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      add_comm s.card]
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 ih.1), ?_⟩
    rw [rootPoly_mul h1 ih.1, ih.2]
    congr 1
    simp [rootPoly_succ, rootPoly_zero, Polynomial.coeff_one, sub_eq_add_neg]

variable (k : Type) [Field k] (m d : ℕ)

/-- The polynomials that multiply the Vandermonde determinant into the ideal of the powers
`m + d` of the variables. -/
noncomputable def vandermondeColon : Ideal (MvPolynomial (Fin m) k) :=
  Submodule.comap
    (LinearMap.mulRight (MvPolynomial (Fin m) k) (Matrix.vandermonde (X (R := k) (σ := Fin m))).det)
    (Ideal.span (Set.range fun j : Fin m => (X j : MvPolynomial (Fin m) k) ^ (m + d)))

variable {k m d}

/-- Polynomials in the ideal of the powers have no small monomials. -/
theorem coeff_eq_zero_of_mem_powers {p : MvPolynomial (Fin m) k} {μ : Fin m →₀ ℕ}
    (hμ : ∀ j, μ j < m + d)
    (hp : p ∈ Ideal.span (Set.range fun j : Fin m => (X j : MvPolynomial (Fin m) k) ^ (m + d))) :
    p.coeff μ = 0 := by
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hp
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_comm, X_pow_eq_monomial, coeff_monomial_mul', if_neg]
  intro h
  have h' := h j
  rw [Finsupp.single_eq_same] at h'
  have := hμ j
  omega

/-- The coefficient of the shifted exponents of the determinant. -/
theorem coeff_esymm_mul_vandermonde (c l : ℕ) (hl : l ≤ m) :
    ∃ μ : Fin m →₀ ℕ, (∀ j : Fin m, μ j ≤ c + (j : ℕ) + (if l = 0 then 0 else 1)) ∧
      (esymm (Fin m) k m ^ c * esymm (Fin m) k l *
        (Matrix.vandermonde (X (R := k) (σ := Fin m))).det).coeff μ = 1 := by
  classical
  set S₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m => m - l ≤ (j : ℕ) with hS₀
  have hcard : S₀.card = l := by
    rw [hS₀, show (Finset.univ.filter fun j : Fin m => m - l ≤ (j : ℕ)) =
      (Finset.univ.filter fun j : Fin m => (j : ℕ) < m - l)ᶜ by ext; simp, Finset.card_compl,
      Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le m l)]
    omega
  let expo : Finset (Fin m) → Equiv.Perm (Fin m) → Fin m →₀ ℕ := fun S σ =>
    (∑ i, Finsupp.single i c) + (∑ i ∈ S, Finsupp.single i 1) +
      ∑ i : Fin m, Finsupp.single (σ i) (i : ℕ)
  have hexpo : ∀ S σ j, expo S σ j =
      c + (if j ∈ S then 1 else 0) + ((σ.symm j : Fin m) : ℕ) := fun S σ j => by
    simp only [expo, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_ite_eq',
      Finset.sum_eq_single (σ.symm j) (fun i _ hi => if_neg fun e => hi (by simp [← e]))
        (fun h => absurd (Finset.mem_univ _) h), if_pos (σ.apply_symm_apply j)]
  have hprod : esymm (Fin m) k m ^ c * esymm (Fin m) k l *
      (Matrix.vandermonde (X (R := k) (σ := Fin m))).det =
      ∑ S ∈ Finset.powersetCard l Finset.univ, ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : k) • monomial (expo S σ) (1 : k) := by
    have htop : esymm (Fin m) k m ^ c = monomial (∑ i, Finsupp.single i c) 1 := by
      have hu := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
      rw [Finset.card_fin] at hu
      rw [esymm_eq_sum_monomial, hu,
        Finset.sum_singleton, monomial_pow, one_pow, Finset.smul_sum]
      simp
    rw [htop, esymm_eq_sum_monomial, Finset.mul_sum, Finset.sum_mul, Matrix.det_apply']
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_congr rfl fun i _ => (Matrix.vandermonde_apply _ (σ i) i).trans
      (X_pow_eq_monomial ..), ← monomial_sum_one, smul_monomial, smul_eq_mul, mul_one,
      mul_left_comm, monomial_mul, monomial_mul, ← map_intCast (C : k →+* MvPolynomial (Fin m) k),
      C_mul_monomial, one_mul, one_mul, mul_one]
  refine ⟨expo S₀ 1, fun j => ?_, ?_⟩
  · rw [hexpo, show (1 : Equiv.Perm (Fin m)).symm j = j from rfl]
    by_cases hl0 : l = 0
    · rw [if_pos hl0, if_neg (fun hj => by
        rw [hS₀, Finset.mem_filter] at hj; have := j.isLt; omega)]
      omega
    · rw [if_neg hl0]
      split_ifs <;> omega
  · rw [hprod, coeff_sum, Finset.sum_eq_single S₀ ?_ (fun h => absurd
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩) h), coeff_sum,
      Finset.sum_eq_single 1 ?_ (fun h => absurd (Finset.mem_univ _) h)]
    · simp
    · intro σ _ hσ
      rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
      intro e
      refine hσ ?_
      have := (eq_id_of_shift σ.symm (S := S₀) (S₀ := S₀) (fun i j hij hi => by
        simp only [hS₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hij) fun j => by
          have := congrArg (fun f => f j) e
          simp only [hexpo] at this
          simp only [show (1 : Equiv.Perm (Fin m)).symm j = j from rfl] at this
          omega).1
      exact (Equiv.symm_symm σ).symm.trans (congrArg Equiv.symm this)
    · intro S _ hS
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
      intro e
      refine hS ?_
      exact (eq_id_of_shift σ.symm (S := S) (S₀ := S₀) (fun i j hij hi => by
        simp only [hS₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hij) fun j => by
          have := congrArg (fun f => f j) e
          simp only [hexpo] at this
          simp only [show (1 : Equiv.Perm (Fin m)).symm j = j from rfl] at this
          omega).2

/-- The coefficient of degree `p` of the remainder of a power by the polynomial of all variables,
times the determinant, lies in the ideal of the powers if the power is high. -/
theorem topCoeff_mem_vandermondeColon {p : ℕ} {q : ℕ} (hp : p + 1 = m) (hq : m + d ≤ q) :
    topCoeff (∏ j : Fin m, (Polynomial.X - Polynomial.C (X (R := k) j))) p (Polynomial.X ^ q) ∈
      vandermondeColon k m d := by
  classical
  set Q := ∏ j : Fin m, (Polynomial.X - Polynomial.C (X (R := k) j)) with hQ
  set r := Polynomial.X ^ q %ₘ Q with hr
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg : r.natDegree < m := by
    have h := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ q) hQm (fun h1 => by
      have := congrArg Polynomial.natDegree h1
      rw [hQ, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin,
        Polynomial.natDegree_one] at this
      omega)
    rwa [hQ, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin] at h
  have hval : ∀ j : Fin m, ∑ i : Fin m, r.coeff (i : ℕ) * X (R := k) j ^ (i : ℕ) = X j ^ q := by
    intro j
    rw [Fin.sum_univ_eq_sum_range fun i => r.coeff i * X (R := k) j ^ i,
      ← Polynomial.eval_eq_sum_range' hdeg]
    have h := congrArg (Polynomial.eval (X (R := k) j)) (Polynomial.modByMonic_add_div
      (Polynomial.X ^ q) Q)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      show Q.eval (X (R := k) j) = 0 by
        rw [hQ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp), zero_mul, add_zero] at h
    exact h
  show topCoeff Q p (Polynomial.X ^ q) *
      (Matrix.vandermonde (X (R := k) (σ := Fin m))).det ∈
    Ideal.span (Set.range fun j : Fin m => (X j : MvPolynomial (Fin m) k) ^ (m + d))
  rw [topCoeff_apply, ← hr]
  have h := Matrix.det_updateCol_sum (Matrix.vandermonde (X (R := k) (σ := Fin m)))
    ⟨p, by omega⟩ fun i => r.coeff (i : ℕ)
  rw [smul_eq_mul] at h
  rw [← h, Matrix.det_apply']
  refine sum_mem fun σ _ => Ideal.mul_mem_left _ _ ?_
  have he : ∀ i, (∑ l : Fin m, r.coeff (l : ℕ) •
      Matrix.vandermonde (X (R := k) (σ := Fin m)) i l) = X i ^ q := fun i => by
    simpa [smul_eq_mul] using hval i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨p, by omega⟩ : Fin m))]
  refine Ideal.mul_mem_right _ _ ?_
  rw [Matrix.updateCol_self, he, ← Nat.sub_add_cancel hq, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

variable (k m d)

/-- **A ring with an alphabet whose inverse series is short.**  Up to degree `d` in each of the
`m` rows the products of the top elementary symmetric polynomial with one more do not vanish. -/
theorem exists_short_inverse :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (E R : Polynomial A),
      E.coeff 0 = 1 ∧ E.natDegree ≤ m ∧ R.coeff 0 = 1 ∧ R.natDegree ≤ d ∧ E * R = 1 ∧
        ∀ c l, l ≤ m → c + (if l = 0 then 0 else 1) ≤ d → E.coeff m ^ c * E.coeff l ≠ 0 := by
  classical
  rcases m with _ | p
  · refine ⟨k, inferInstance, inferInstance, 1, 1, by simp, by simp, by simp, by simp, by simp,
      fun c l hl _ => ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.1 hl
    simp
  set B := MvPolynomial (Fin (p + 1)) k
  set J := vandermondeColon k (p + 1) d
  set q : B →+* B ⧸ J := Ideal.Quotient.mk J with hq
  set E : Polynomial B := ∏ j : Fin (p + 1), ElementarySyzygy.lin j with hE
  set Q := ∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (X (R := k) j)) with hQ
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hQd : Q.natDegree = p + 1 := by
    rw [hQ, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hEd, hroot⟩ : E.natDegree ≤ p + 1 ∧ rootPoly E.coeff (p + 1) = Q := by
    have h := rootPoly_prod_lin (Finset.univ : Finset (Fin (p + 1))) (X (R := k))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hE0 : E.coeff 0 = 1 := by
    rw [hE, Polynomial.coeff_zero_prod]
    exact Finset.prod_eq_one fun j _ => ElementarySyzygy.coeff_zero_lin _
  set g : ℕ → B := fun i => topCoeff Q p (Polynomial.X ^ i) with hg
  set r : ℕ → B := fun i => if i = 0 then 1 else (-1) ^ i * g (p + i) with hr
  have hsmall : ∀ i < p + 1, g i = if i = p then 1 else 0 := fun i hi => by
    show (Polynomial.X ^ i %ₘ Q).coeff p = _
    rw [(Polynomial.modByMonic_eq_self_iff hQm).2 ?_, Polynomial.coeff_X_pow]
    · simp only [eq_comm]
    · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
      exact_mod_cast hi
  have hrec : ∀ s, ∑ i ∈ Finset.range (p + 2), (-1) ^ i * E.coeff i * g (s + (p + 1 - i)) = 0 := by
    intro s
    have h := topCoeff_mul_self hQm p (Polynomial.X ^ s)
    conv_lhs at h => arg 2; arg 1; rw [← hroot]
    rw [rootPoly, Finset.sum_mul, map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [mul_assoc (Polynomial.C _), ← pow_add, topCoeff_C_mul, add_comm s]
  have hinv : ∀ n, ∑ i ∈ Finset.range (n + 2), E.coeff i * r (n + 1 - i) = 0 := by
    intro n
    have h := hrec n
    set N := max (p + 2) (n + 2)
    have h₁ : ∑ i ∈ Finset.range (p + 2), (-1) ^ i * E.coeff i * g (n + (p + 1 - i)) =
        ∑ i ∈ Finset.range N, (-1) ^ i * E.coeff i * g (n + (p + 1 - i)) :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range, not_lt] at hi; omega), mul_zero, zero_mul]
    have h₂ : ∑ i ∈ Finset.range (n + 2), (-1) ^ i * E.coeff i * g (n + (p + 1 - i)) =
        ∑ i ∈ Finset.range N, (-1) ^ i * E.coeff i * g (n + (p + 1 - i)) :=
      Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => by
        simp only [Finset.mem_range, not_lt] at hi
        by_cases hi' : i ≤ p + 1
        · rw [hsmall _ (by omega), if_neg (by omega), mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]
    rw [h₁, ← h₂] at h
    calc ∑ i ∈ Finset.range (n + 2), E.coeff i * r (n + 1 - i) =
        (-1) ^ (n + 1) * ∑ i ∈ Finset.range (n + 2),
          (-1) ^ i * E.coeff i * g (n + (p + 1 - i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          by_cases hip : i ≤ p + 1
          · have hsq : ((-1 : B) ^ i) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
            rw [show n + (p + 1 - i) = p + (n + 1 - i) by omega, hr]
            simp only
            split_ifs with h0
            · rw [show i = n + 1 by omega] at hsq ⊢
              rw [show p + (n + 1 - (n + 1)) = p by omega, hsmall p (by omega), if_pos rfl]
              linear_combination (-E.coeff (n + 1)) * hsq
            · conv_rhs => rw [show n + 1 = (n + 1 - i) + i by omega, pow_add]
              rw [show n + 1 - i + i - i = n + 1 - i by omega]
              linear_combination (-(E.coeff i * (-1) ^ (n + 1 - i) * g (p + (n + 1 - i)))) * hsq
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            ring
      _ = 0 := by rw [h, mul_zero]
  have hmem : ∀ i, d < i → q (r i) = 0 := fun i hi => by
    rw [hq, Ideal.Quotient.eq_zero_iff_mem, hr]
    simp only
    rw [if_neg (by omega)]
    exact Ideal.mul_mem_left _ _ (topCoeff_mem_vandermondeColon rfl (by omega))
  refine ⟨B ⧸ J, inferInstance, inferInstance, E.map q, (truncPoly r (d + 1)).map q,
    by rw [Polynomial.coeff_map, hE0, map_one], Polynomial.natDegree_map_le.trans hEd, ?_, ?_, ?_,
    fun c l hl hcl h0 => ?_⟩
  · simp [truncPoly, hr, Polynomial.coeff_X_pow]
  · refine Polynomial.natDegree_map_le.trans ?_
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · ext n
    have htr : ∀ i, q ((truncPoly r (d + 1)).coeff i) = q (r i) := fun i => by
      rw [truncPoly, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · rfl
      · rw [map_zero, hmem i (by omega)]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_map, htr, ← map_mul, ← map_sum]
    rcases n with _ | n
    · simp [hE0, hr]
    · rw [hinv n, map_zero, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero n)]
  · rw [Polynomial.coeff_map, Polynomial.coeff_map, ← map_pow, ← map_mul, hq,
      Ideal.Quotient.eq_zero_iff_mem, hE, coeff_prod_lin_univ, coeff_prod_lin_univ] at h0
    obtain ⟨μ, hμ, hone⟩ := coeff_esymm_mul_vandermonde (k := k) c l hl
    exact one_ne_zero (hone.symm.trans (coeff_eq_zero_of_mem_powers (d := d) (fun j => by
      have := hμ j; have := j.isLt; omega) h0))

end FoamCat
