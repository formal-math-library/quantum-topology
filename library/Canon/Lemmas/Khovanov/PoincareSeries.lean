import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Two-variable Poincaré series at `t = -1`

A bigraded family of dimensions `n (i, j)` has the two-variable generating function
`∑ n (i, j) t ^ i q ^ j`, a Laurent polynomial in `t` whose coefficients are Laurent polynomials
in `q`.  Substituting `t = -1` gives the alternating sum `∑ (-1) ^ i n (i, j) q ^ j`.

* `PoincareSeries.eval₂_neg_one_monomial`: the substitution on one monomial.
* `PoincareSeries.eval₂_neg_one_finsum`: the substitution on the whole generating function.
* `PoincareSeries.coeff_finsum_smul_T`, `PoincareSeries.coeff_coeff_finsum`: the coefficients of
  the one-variable and of the two-variable sums.
* `PoincareSeries.coeff_finsum_natCast_smul_T_nonneg`: a sum of natural multiples of monomials
  has no negative coefficient.
* `PoincareSeries.finsum_shift`, `PoincareSeries.finsum_negOnePow_shift`: shifting the two indices
  multiplies the generating function and the alternating sum by a monomial.
-/

namespace PoincareSeries

open LaurentPolynomial

/-- The unit `-1` of a ring, raised to an integer power, is the sign `(-1) ^ i`. -/
theorem neg_one_zpow_val {R : Type*} [Ring R] (i : ℤ) :
    (((-1 : Rˣ) ^ i : Rˣ) : R) = ((i.negOnePow : ℤ) : R) := by
  rcases Int.even_or_odd i with h | h
  · rw [Int.negOnePow_even i h, h.neg_one_zpow]
    simp
  · rw [Int.negOnePow_odd i h, h.neg_one_zpow]
    simp

/-- Substituting `t = -1` in the monomial `t ^ i q ^ j` gives `(-1) ^ i q ^ j`. -/
theorem eval₂_neg_one_monomial (i j : ℤ) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (C (T j) * T i : (ℤ[T;T⁻¹])[T;T⁻¹]) =
      (i.negOnePow : ℤ) • (T j : ℤ[T;T⁻¹]) := by
  rw [eval₂_C_mul_T, RingHom.id_apply, neg_one_zpow_val, zsmul_eq_mul, mul_comm]

/-- Substituting `t = -1` in the generating function `∑ n (i, j) t ^ i q ^ j` of a finitely
supported family of natural numbers gives `∑ (-1) ^ i n (i, j) q ^ j`. -/
theorem eval₂_neg_one_finsum (n : ℤ × ℤ → ℕ) (hn : (Function.support n).Finite) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1)
        (∑ᶠ p : ℤ × ℤ, n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])) =
      ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (n p : ℤ)) • (T p.2 : ℤ[T;T⁻¹]) := by
  have hsupp : (Function.support fun p : ℤ × ℤ =>
      n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).Finite := by
    refine hn.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  rw [map_finsum _ hsupp]
  refine finsum_congr fun p => ?_
  rw [map_nsmul, eval₂_neg_one_monomial, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]

/-- The coefficient of `q ^ j` in a sum of Laurent polynomials with finitely many nonzero terms is
the sum of the coefficients. -/
theorem coeff_finsum {R ι : Type*} [Semiring R] (f : ι → R[T;T⁻¹])
    (hf : (Function.support f).Finite) (j : ℤ) :
    (∑ᶠ p, f p).coeff j = ∑ᶠ p, (f p).coeff j :=
  map_finsum ((Finsupp.applyAddHom j).comp
    (AddMonoidAlgebra.coeffAddEquiv : R[T;T⁻¹] ≃+ (ℤ →₀ R)).toAddMonoidHom) hf

/-- The coefficient of `q ^ j` in `∑ c (i, j) q ^ j`, for a finitely supported family of integers
`c`, is the sum of the `c (i, j)` over `i`. -/
theorem coeff_finsum_smul_T (c : ℤ × ℤ → ℤ) (hc : (Function.support c).Finite) (j : ℤ) :
    (∑ᶠ p : ℤ × ℤ, c p • (T p.2 : ℤ[T;T⁻¹])).coeff j = ∑ᶠ i : ℤ, c (i, j) := by
  have hsupp : (Function.support fun p : ℤ × ℤ => c p • (T p.2 : ℤ[T;T⁻¹])).Finite := by
    refine hc.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  have hterm : ∀ p : ℤ × ℤ, (c p • (T p.2 : ℤ[T;T⁻¹])).coeff j = if p.2 = j then c p else 0 := by
    intro p
    rw [AddMonoidAlgebra.coeff_smul_apply, T_apply]
    split_ifs <;> simp
  have hsupp' : (Function.support fun p : ℤ × ℤ => if p.2 = j then c p else 0).Finite := by
    refine hc.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  rw [coeff_finsum _ hsupp j]
  simp only [hterm]
  rw [finsum_curry _ hsupp']
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ j (fun x hx => if_neg hx)]
  simp

/-- The coefficients of a sum `∑ n (i, j) q ^ j` of natural multiples of monomials are not
negative. -/
theorem coeff_finsum_natCast_smul_T_nonneg (n : ℤ × ℤ → ℕ) (j : ℤ) :
    0 ≤ (∑ᶠ p : ℤ × ℤ, (n p : ℤ) • (T p.2 : ℤ[T;T⁻¹])).coeff j := by
  by_cases hsupp : (Function.support fun p : ℤ × ℤ => (n p : ℤ) • (T p.2 : ℤ[T;T⁻¹])).Finite
  · rw [coeff_finsum _ hsupp j]
    refine finsum_nonneg fun p => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, T_apply]
    split_ifs <;> simp
  · rw [finsum_of_infinite_support hsupp]
    simp

/-- The coefficient of `t ^ i q ^ j` in the generating function `∑ n (i, j) t ^ i q ^ j` of a
finitely supported family of natural numbers is `n (i, j)`. -/
theorem coeff_coeff_finsum (n : ℤ × ℤ → ℕ) (hn : (Function.support n).Finite) (i j : ℤ) :
    ((∑ᶠ p : ℤ × ℤ, n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).coeff i).coeff j =
      (n (i, j) : ℤ) := by
  have hsupp : (Function.support fun p : ℤ × ℤ =>
      n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).Finite := by
    refine hn.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  have hterm : ∀ p : ℤ × ℤ, (n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).coeff i =
      if p.1 = i then n p • (T p.2 : ℤ[T;T⁻¹]) else 0 := by
    intro p
    rw [AddMonoidAlgebra.coeff_smul_apply, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> simp
  have hsupp' : (Function.support fun p : ℤ × ℤ =>
      if p.1 = i then n p • (T p.2 : ℤ[T;T⁻¹]) else 0).Finite := by
    refine hn.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  rw [coeff_finsum _ hsupp i]
  simp only [hterm]
  have hterm' : ∀ p : ℤ × ℤ, (if p.1 = i then n p • (T p.2 : ℤ[T;T⁻¹]) else 0).coeff j =
      if p = (i, j) then (n p : ℤ) else 0 := by
    intro p
    by_cases h1 : p.1 = i
    · rw [if_pos h1, AddMonoidAlgebra.coeff_smul_apply, T_apply]
      by_cases h2 : p.2 = j
      · rw [if_pos h2, if_pos (Prod.ext h1 h2), nsmul_eq_mul, mul_one]
      · rw [if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), smul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h))]
      rfl
  rw [coeff_finsum _ hsupp' j]
  simp only [hterm']
  rw [finsum_eq_single _ (i, j) (fun p hp => if_neg hp), if_pos rfl]

/-- Shifting the two indices of a finitely supported family of natural numbers by `a` and `b`
multiplies its generating function `∑ n (i, j) t ^ i q ^ j` by `t ^ (-a) q ^ (-b)`. -/
theorem finsum_shift (n : ℤ × ℤ → ℕ) (hn : (Function.support n).Finite) (a b : ℤ) :
    ∑ᶠ p : ℤ × ℤ, n (p.1 + a, p.2 + b) • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]) =
      C (T (-b)) * T (-a) *
        ∑ᶠ p : ℤ × ℤ, n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]) := by
  have hsupp : (Function.support fun p : ℤ × ℤ =>
      n p • (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).Finite := by
    refine hn.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  rw [mul_finsum' _ _ hsupp]
  refine Eq.trans ?_ (finsum_comp_equiv ((Equiv.addRight a).prodCongr (Equiv.addRight b)))
  refine finsum_congr fun ⟨i, j⟩ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight]
  rw [mul_smul_comm, mul_mul_mul_comm, ← map_mul, ← T_add, ← T_add, neg_add_cancel_comm_assoc,
    neg_add_cancel_comm_assoc]

/-- Shifting the two indices of a finitely supported family of natural numbers by `a` and `b`
multiplies its alternating sum `∑ (-1) ^ i n (i, j) q ^ j` by `(-1) ^ a q ^ (-b)`. -/
theorem finsum_negOnePow_shift (n : ℤ × ℤ → ℕ) (hn : (Function.support n).Finite) (a b : ℤ) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (n (p.1 + a, p.2 + b) : ℤ)) • (T p.2 : ℤ[T;T⁻¹]) =
      (a.negOnePow : ℤ) • (T (-b) : ℤ[T;T⁻¹]) *
        ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (n p : ℤ)) • (T p.2 : ℤ[T;T⁻¹]) := by
  have hsupp : (Function.support fun p : ℤ × ℤ =>
      ((p.1.negOnePow : ℤ) * (n p : ℤ)) • (T p.2 : ℤ[T;T⁻¹])).Finite := by
    refine hn.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro h0
    exact hp (by simp [h0])
  rw [mul_finsum' _ _ hsupp]
  refine Eq.trans ?_ (finsum_comp_equiv ((Equiv.addRight a).prodCongr (Equiv.addRight b)))
  refine finsum_congr fun ⟨i, j⟩ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight]
  have h1 : ((a.negOnePow : ℤˣ) : ℤ) * ((a.negOnePow : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self a)]
    rfl
  rw [smul_mul_smul_comm, ← T_add, neg_add_cancel_comm_assoc, Int.negOnePow_add, Units.val_mul,
    show ((a.negOnePow : ℤˣ) : ℤ) * (((i.negOnePow : ℤˣ) : ℤ) * ((a.negOnePow : ℤˣ) : ℤ) *
        (n (i + a, j + b) : ℤ)) =
      ((a.negOnePow : ℤˣ) : ℤ) * ((a.negOnePow : ℤˣ) : ℤ) *
        (((i.negOnePow : ℤˣ) : ℤ) * (n (i + a, j + b) : ℤ)) by ring, h1, one_mul]

end PoincareSeries
