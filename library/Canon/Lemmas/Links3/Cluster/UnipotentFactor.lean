/-
Factorisations of power series with non-commuting coefficients by the degrees of their terms.
-/
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Real.Basic

/-!
# Factorisations of unipotent power series

Let `A` be a ring, not necessarily commutative, and let `T` be any set of exponents.  Every power
series over `A` with constant coefficient `1` is in exactly one way a product `a * r` of two such
series, where the terms of `a` have their exponents in `T` and those of `r` have theirs outside `T`,
the constant terms aside: the coefficients of the two factors are found one after the other.

## Main definitions and results

* `MvPowerSeries.unipotentOn T`: the series with constant coefficient `1` whose other terms have
  their exponents in `T`.
* `MvPowerSeries.exists_mul_eq`: the factorisation exists.
* `MvPowerSeries.smul_eq_op_smul_of_mul`: an element of a bimodule that intertwines two products
  intertwines their factors; for the ring itself this is the uniqueness of the factorisation.
* `MvPowerSeries.exists_mul_mul_eq`, `MvPowerSeries.smul_eq_op_smul_of_mul_mul`: the same for three
  factors, whose exponents have positive values, the value zero and negative values of a linear
  function.
-/

open Finset MulOpposite

namespace MvPowerSeries

variable {σ A : Type*} [Ring A]

/-- The power series with constant coefficient `1` all of whose other terms have their exponents in
the set `T`. -/
def unipotentOn (T : Set (σ →₀ ℕ)) : Set (MvPowerSeries σ A) :=
  {f | coeff 0 f = 1 ∧ ∀ n ≠ 0, n ∉ T → coeff n f = 0}

/-- A larger set of exponents allows more series. -/
theorem unipotentOn_mono {T T' : Set (σ →₀ ℕ)} (h : ∀ n ≠ 0, n ∈ T → n ∈ T') :
    (unipotentOn T : Set (MvPowerSeries σ A)) ⊆ unipotentOn T' := fun _ hf =>
  ⟨hf.1, fun n hn hnT => hf.2 n hn fun h' => hnT (h n hn h')⟩

/-- The coefficient of a product of two series with constant coefficient `1` is the sum of their
coefficients and of products of coefficients of lower degree. -/
theorem coeff_mul_eq_add [DecidableEq σ] {a r : MvPowerSeries σ A} (ha : coeff 0 a = 1)
    (hr : coeff 0 r = 1) {n : σ →₀ ℕ} (hn : n ≠ 0) :
    coeff n (a * r) = coeff n a + coeff n r +
      ∑ p ∈ (antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0, coeff p.1 a * coeff p.2 r := by
  have h1 : antidiagonal n = insert (n, 0) (insert (0, n)
      ((antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)) := by
    ext ⟨i, j⟩
    simp only [mem_insert, mem_filter, mem_antidiagonal, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hi : i = 0
      · exact Or.inr (Or.inl ⟨hi, by rw [← h, hi, zero_add]⟩)
      · by_cases hj : j = 0
        · exact Or.inl ⟨by rw [← h, hj, add_zero], hj⟩
        · exact Or.inr (Or.inr ⟨h, hi, hj⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, -⟩)
      · exact add_zero _
      · exact zero_add _
      · exact h
  have h2 := congrArg (fun s => ∑ p ∈ s, coeff p.1 a * coeff p.2 r) h1
  rw [sum_insert (by simp [hn]), sum_insert (by simp), ha, hr, mul_one, one_mul, ← add_assoc] at h2
  exact (coeff_mul n a r).trans h2

/-- In a decomposition of an exponent into two non-zero ones both have a smaller degree. -/
theorem degree_lt_of_mem [DecidableEq σ] {n : σ →₀ ℕ} {p : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (hp : p ∈ (antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0) :
    p.1.degree < n.degree ∧ p.2.degree < n.degree := by
  obtain ⟨h, hi, hj⟩ := mem_filter.1 hp
  have h1 : p.1.degree ≠ 0 := fun h => hi ((Finsupp.degree_eq_zero_iff _).1 h)
  have h2 : p.2.degree ≠ 0 := fun h => hj ((Finsupp.degree_eq_zero_iff _).1 h)
  rw [← mem_antidiagonal.1 h, map_add]
  omega

open Classical in
/-- The coefficients of the two factors of a series, the first being read at the exponents in `T`
and the second at the others: the coefficient of the series minus the contributions of the
coefficients of lower degree. -/
noncomputable def factorCoeff (T : Set (σ →₀ ℕ)) (g : MvPowerSeries σ A) (n : σ →₀ ℕ) : A :=
  coeff n g - ∑ p ∈ ((antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0).attach,
    (if p.1.1 ∈ T then factorCoeff T g p.1.1 else 0) *
      if p.1.2 ∈ T then 0 else factorCoeff T g p.1.2
termination_by n.degree
decreasing_by
  · exact (degree_lt_of_mem p.2).1
  · exact (degree_lt_of_mem p.2).2

open Classical in
/-- **Existence of the factorisation.**  Every power series with constant coefficient `1` is a
product of two such series, the terms of the first having their exponents in `T` and those of the
second outside `T`. -/
theorem exists_mul_eq (T : Set (σ →₀ ℕ)) {g : MvPowerSeries σ A} (hg : coeff 0 g = 1) :
    ∃ a ∈ unipotentOn T, ∃ r ∈ unipotentOn Tᶜ, g = a * r := by
  let a : MvPowerSeries σ A := fun n => if n = 0 then 1 else if n ∈ T then factorCoeff T g n else 0
  let r : MvPowerSeries σ A := fun n => if n = 0 then 1 else if n ∈ T then 0 else factorCoeff T g n
  have ha : ∀ n ≠ 0, coeff n a = if n ∈ T then factorCoeff T g n else 0 := fun n hn => if_neg hn
  have hr : ∀ n ≠ 0, coeff n r = if n ∈ T then 0 else factorCoeff T g n := fun n hn => if_neg hn
  have ha0 : coeff 0 a = 1 := (coeff_apply _ _).trans (if_pos rfl)
  have hr0 : coeff 0 r = 1 := (coeff_apply _ _).trans (if_pos rfl)
  refine ⟨a, ⟨ha0, fun n hn hT => (ha n hn).trans (if_neg hT)⟩, r,
    ⟨hr0, fun n hn hT => (hr n hn).trans (if_pos (not_not.1 hT))⟩, ?_⟩
  ext n
  by_cases hn : n = 0
  · rw [hn, coeff_mul]
    simp [hg, ha0, hr0]
  · have h1 : coeff n a + coeff n r = factorCoeff T g n := by
      rw [ha n hn, hr n hn]
      split_ifs <;> simp
    rw [coeff_mul_eq_add ha0 hr0 hn, h1, factorCoeff, ← sum_attach (s := filter _ _)]
    rw [eq_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    have hp := (mem_filter.1 p.2).2
    rw [ha _ hp.1, hr _ hp.2]

/-- **Uniqueness of the factorisation, for bimodules.**  Let `μ` be an element of a bimodule over
the rings `A` and `A'`, and suppose that it intertwines the products `a * r` and `a' * r'` of
series with constant coefficient `1`, where the exponents of `a` and `a'` lie in `T` and those of
`r` and `r'` outside `T`.  Then it intertwines `a` with `a'` and `r` with `r'`. -/
theorem smul_eq_op_smul_of_mul {A' W : Type*} [Ring A'] [AddCommGroup W] [Module A W]
    [Module A'ᵐᵒᵖ W] [SMulCommClass A A'ᵐᵒᵖ W] {T : Set (σ →₀ ℕ)} {a r : MvPowerSeries σ A}
    {a' r' : MvPowerSeries σ A'} (ha : a ∈ unipotentOn T) (hr : r ∈ unipotentOn Tᶜ)
    (ha' : a' ∈ unipotentOn T) (hr' : r' ∈ unipotentOn Tᶜ) {μ : W}
    (h : ∀ n, coeff n (a * r) • μ = op (coeff n (a' * r')) • μ) (n : σ →₀ ℕ) :
    coeff n a • μ = op (coeff n a') • μ ∧ coeff n r • μ = op (coeff n r') • μ := by
  classical
  induction hd : n.degree using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    by_cases hn : n = 0
    · subst hn
      rw [ha.1, hr.1, ha'.1, hr'.1]
      simp
    · have h1 := h n
      rw [coeff_mul_eq_add ha.1 hr.1 hn, coeff_mul_eq_add ha'.1 hr'.1 hn] at h1
      have h2 : (∑ p ∈ (antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0,
            coeff p.1 a * coeff p.2 r) • μ =
          op (∑ p ∈ (antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0,
            coeff p.1 a' * coeff p.2 r') • μ := by
        rw [op_sum, sum_smul, sum_smul]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨h3, h4⟩ := degree_lt_of_mem hp
        have h5 := (ih _ (hd ▸ h3) p.1 rfl).1
        have h6 := (ih _ (hd ▸ h4) p.2 rfl).2
        rw [mul_smul, h6, smul_comm, h5, op_mul, mul_smul]
      simp only [op_add, add_smul, h2, add_left_inj] at h1
      by_cases hT : n ∈ T
      · have e1 := hr.2 n hn (not_not.2 hT)
        have e2 := hr'.2 n hn (not_not.2 hT)
        rw [e1, e2] at h1 ⊢
        simpa using h1
      · rw [ha.2 n hn hT, ha'.2 n hn hT] at h1 ⊢
        simpa using h1

/-- The series whose exponents lie in a set closed under addition are closed under products. -/
theorem mul_mem_unipotentOn {T : Set (σ →₀ ℕ)} (hT : ∀ m ∈ T, ∀ n ∈ T, m + n ∈ T)
    {a b : MvPowerSeries σ A} (ha : a ∈ unipotentOn T) (hb : b ∈ unipotentOn T) :
    a * b ∈ unipotentOn T := by
  classical
  refine ⟨by rw [coeff_mul]; simp [ha.1, hb.1], fun n hn hnT => ?_⟩
  rw [coeff_mul_eq_add ha.1 hb.1 hn, ha.2 n hn hnT, hb.2 n hn hnT, sum_eq_zero, add_zero, add_zero]
  intro p hp
  obtain ⟨h, h1, h2⟩ := mem_filter.1 hp
  by_cases hi : p.1 ∈ T
  · by_cases hj : p.2 ∈ T
    · exact absurd (mem_antidiagonal.1 h ▸ hT _ hi _ hj) hnT
    · rw [hb.2 _ h2 hj, mul_zero]
  · rw [ha.2 _ h1 hi, zero_mul]

section Sign

variable (l : (σ →₀ ℕ) →+ ℝ)

/-- **The factorisation by the sign of a linear function.**  Every power series with constant
coefficient `1` is a product of three such series, the exponents in which have positive values,
the value zero, and negative values. -/
theorem exists_mul_mul_eq {g : MvPowerSeries σ A} (hg : coeff 0 g = 1) :
    ∃ a ∈ unipotentOn {n | 0 < l n}, ∃ b ∈ unipotentOn {n | l n = 0},
      ∃ c ∈ unipotentOn {n | l n < 0}, g = a * b * c := by
  classical
  obtain ⟨a, ha, r, hr, rfl⟩ := exists_mul_eq {n | 0 < l n} hg
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_mul_eq {n | l n = 0} hr.1
  refine ⟨a, ha, b, hb, c, ⟨hc.1, fun n hn hnT => ?_⟩, (mul_assoc _ _ _).symm⟩
  induction hd : n.degree using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    rcases (not_lt.1 (show ¬ l n < 0 from hnT)).eq_or_lt with h0 | h0
    · exact hc.2 n hn (not_not.2 h0.symm)
    · have h1 := hr.2 n hn (not_not.2 h0)
      rw [coeff_mul_eq_add hb.1 hc.1 hn, hb.2 n hn h0.ne', zero_add, sum_eq_zero, add_zero] at h1
      · exact h1
      · intro p hp
        obtain ⟨h, h2, h3⟩ := mem_filter.1 hp
        by_cases hi : l p.1 = 0
        · have h4 : l p.2 = l n := by rw [← mem_antidiagonal.1 h, map_add, hi, zero_add]
          rw [ih _ (hd ▸ (degree_lt_of_mem hp).2) p.2 h3 (h4 ▸ hnT : ¬ l p.2 < 0) rfl, mul_zero]
        · rw [hb.2 _ h2 hi, zero_mul]

/-- **Uniqueness of the factorisation by the sign of a linear function, for bimodules.**  An element
of a bimodule that intertwines two products of three factors intertwines the factors. -/
theorem smul_eq_op_smul_of_mul_mul {A' W : Type*} [Ring A'] [AddCommGroup W] [Module A W]
    [Module A'ᵐᵒᵖ W] [SMulCommClass A A'ᵐᵒᵖ W] {a b c : MvPowerSeries σ A}
    {a' b' c' : MvPowerSeries σ A'} (ha : a ∈ unipotentOn {n | 0 < l n})
    (hb : b ∈ unipotentOn {n | l n = 0}) (hc : c ∈ unipotentOn {n | l n < 0})
    (ha' : a' ∈ unipotentOn {n | 0 < l n}) (hb' : b' ∈ unipotentOn {n | l n = 0})
    (hc' : c' ∈ unipotentOn {n | l n < 0}) {μ : W}
    (h : ∀ n, coeff n (a * b * c) • μ = op (coeff n (a' * b' * c')) • μ) (n : σ →₀ ℕ) :
    coeff n a • μ = op (coeff n a') • μ ∧ coeff n b • μ = op (coeff n b') • μ ∧
      coeff n c • μ = op (coeff n c') • μ := by
  have hle : ∀ m ∈ ({n | 0 < l n}ᶜ : Set (σ →₀ ℕ)), ∀ n ∈ ({n | 0 < l n}ᶜ : Set (σ →₀ ℕ)),
      m + n ∈ ({n | 0 < l n}ᶜ : Set (σ →₀ ℕ)) := fun m hm n hn =>
    not_lt.2 ((map_add l m n).trans_le (add_nonpos (not_lt.1 hm) (not_lt.1 hn)))
  have h0 : ∀ n ≠ 0, n ∈ {n | l n = 0} → n ∈ ({n | 0 < l n}ᶜ : Set (σ →₀ ℕ)) :=
    fun n _ hn => not_lt.2 (le_of_eq hn)
  have h1 : ∀ n ≠ 0, n ∈ {n | l n < 0} → n ∈ ({n | 0 < l n}ᶜ : Set (σ →₀ ℕ)) :=
    fun n _ (hn : l n < 0) => not_lt.2 hn.le
  have h2 : ∀ n ≠ 0, n ∈ {n | l n < 0} → n ∈ ({n | l n = 0}ᶜ : Set (σ →₀ ℕ)) :=
    fun n _ hn => ne_of_lt hn
  have hr := mul_mem_unipotentOn hle (unipotentOn_mono h0 hb) (unipotentOn_mono h1 hc)
  have hr' := mul_mem_unipotentOn hle (unipotentOn_mono h0 hb') (unipotentOn_mono h1 hc')
  have key := smul_eq_op_smul_of_mul ha hr ha' hr' (μ := μ) fun n => by
    rw [← mul_assoc, ← mul_assoc]
    exact h n
  exact ⟨(key n).1, smul_eq_op_smul_of_mul hb (unipotentOn_mono h2 hc) hb'
    (unipotentOn_mono h2 hc') (fun n => (key n).2) n⟩

end Sign

end MvPowerSeries
