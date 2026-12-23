import Canon.Lemmas.KacMoody.QMatrix
import Mathlib.Tactic.FinCases

/-!
# The matrices `Q` attached to a Cartan matrix by Rouquier's formula

A matrix of polynomials over a commutative ring is of the kind attached to a Cartan matrix `a` if
and only if it is given by Rouquier's formula, with parameters `t i j` and `c i j r s` in the ring:
the entry `Q i j` is `t i j` if `a i j = 0` and
`t i j u ^ m i j + ∑ c i j r s u ^ r v ^ s + t j i v ^ m j i` if not, with `m i j = -a i j`.

## Main result

* `KacMoody.isQMatrix_iff_exists_parameters`
-/

universe u w

open MvPolynomial Finset

namespace KacMoody

variable {I : Type u} {k : Type w} [CommRing k]

/-- The exponents of a monomial in two variables. -/
private noncomputable def exponents (r s : ℕ) : Fin 2 →₀ ℕ := .single 0 r + .single 1 s

private theorem exponents_inj {r s r' s' : ℕ} :
    exponents r s = exponents r' s' ↔ r = r' ∧ s = s' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · simpa [exponents] using DFunLike.congr_fun h 0
  · simpa [exponents] using DFunLike.congr_fun h 1

private theorem exponents_self (e : Fin 2 →₀ ℕ) : exponents (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [exponents]

/-- The coefficients of the entry `Q i j` of Rouquier's matrix for `a i j ≠ 0`. -/
private theorem coeff_formula (t t' : k) (c : ℕ → ℕ → k) (m m' r s : ℕ) :
    coeff (exponents r s) (C t * X 0 ^ m +
        ∑ r ∈ range m, ∑ s ∈ range m', C (c r s) * X 0 ^ r * X 1 ^ s + C t' * X 1 ^ m') =
      (if r = m ∧ s = 0 then t else 0) + (if r < m ∧ s < m' then c r s else 0) +
        if r = 0 ∧ s = m' then t' else 0 := by
  classical
  have key (b : k) (p q : ℕ) : C b * X (0 : Fin 2) ^ p * X 1 ^ q = monomial (exponents p q) b := by
    rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one, exponents]
  have h0 : C t * X (0 : Fin 2) ^ m = monomial (exponents m 0) t := by
    rw [← key, pow_zero, mul_one]
  have h1 : C t' * X (1 : Fin 2) ^ m' = monomial (exponents 0 m') t' := by
    rw [← key, pow_zero, mul_one]
  simp only [h0, h1, key, coeff_add, coeff_sum, coeff_monomial, exponents_inj, ite_and]
  congr 1
  · congr 1
    · simp only [eq_comm]
    · have h (x : ℕ) : (∑ y ∈ range m', if x = r then if y = s then c x y else 0 else 0) =
          if x = r then if s < m' then c x s else 0 else 0 := by
        split_ifs <;> simp [*]
      simp [h]
  · simp only [eq_comm]

/-- **Rouquier's formula.** For a Cartan matrix `a`, with `m i j = -a i j`, the matrices of the kind
attached to `a` are those with zeros on the diagonal and, for `i ≠ j`, the entries `t i j` if
`a i j = 0` and `t i j u ^ m i j + ∑ c i j r s u ^ r v ^ s + t j i v ^ m j i`, the sum over
`r < m i j` and `s < m j i`, if `a i j ≠ 0`. The parameters are units `t i j`, with `t i j = t j i`
if `a i j = 0`, and elements `c i j r s = c j i s r` of the ring. -/
theorem isQMatrix_iff_exists_parameters {a : Matrix I I ℤ} (ha : IsCartanMatrix a)
    {Q : I → I → MvPolynomial (Fin 2) k} :
    IsQMatrix a Q ↔ ∃ (t : I → I → kˣ) (c : I → I → ℕ → ℕ → k),
      (∀ i j, a i j = 0 → t i j = t j i) ∧ (∀ i j r s, c i j r s = c j i s r) ∧
      (∀ i, Q i i = 0) ∧ (∀ i j, i ≠ j → a i j = 0 → Q i j = C (t i j : k)) ∧
      ∀ i j, i ≠ j → a i j ≠ 0 → Q i j = C (t i j : k) * X 0 ^ (-a i j).toNat +
        ∑ r ∈ range (-a i j).toNat, ∑ s ∈ range (-a j i).toNat, C (c i j r s) * X 0 ^ r * X 1 ^ s +
          C (t j i : k) * X 1 ^ (-a j i).toNat := by
  classical
  have hpos {i j : I} (h : i ≠ j) (h0 : a i j ≠ 0) : (-a i j).toNat ≠ 0 := by
    have := ha.nonpos i j h
    omega
  have hsingle (r : ℕ) : Finsupp.single 0 r = exponents r 0 := by simp [exponents]
  have hsingle' (s : ℕ) : Finsupp.single 1 s = exponents 0 s := by simp [exponents]
  constructor
  · intro hQ
    have hswap (i j : I) (r s : ℕ) :
        coeff (exponents r s) (Q i j) = coeff (exponents s r) (Q j i) :=
      hQ.coeff_add_single_swap j i s r
    have hunit (i j : I) :
        ∃ t : kˣ, i ≠ j → (t : k) = coeff (exponents (-a i j).toNat 0) (Q i j) := by
      by_cases h : i = j
      · exact ⟨1, fun h' => absurd h h'⟩
      · exact ⟨(hQ.isUnit_coeff i j h).unit, fun _ => by rw [IsUnit.unit_spec, hsingle]⟩
    choose t ht using hunit
    refine ⟨t, fun i j r s => coeff (exponents r s) (Q i j), fun i j h0 => ?_, hswap, hQ.diag,
      fun i j h h0 => ?_, fun i j h h0 => ?_⟩
    · by_cases h : i = j
      · rw [h]
      · refine Units.ext ?_
        rw [ht i j h, ht j i (Ne.symm h), h0, (ha.zero_iff i j).1 h0]
        exact hswap i j 0 0
    · rw [ht i j h, h0, neg_zero, Int.toNat_zero, ← hsingle, Finsupp.single_zero]
      exact hQ.eq_C_of_eq_zero h h0
    · have hm := hpos h h0
      rw [ht i j h, ht j i h.symm]
      ext e
      rw [← exponents_self e, coeff_formula]
      by_cases h1 : e 0 = (-a i j).toNat ∧ e 1 = 0
      · simp [h1, hm]
      by_cases h2 : e 0 < (-a i j).toNat ∧ e 1 < (-a j i).toNat
      · simp [h1, h2, h2.2.ne]
      by_cases h3 : e 0 = 0 ∧ e 1 = (-a j i).toNat
      · simp [h3, hm.symm, hswap i j]
      rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero, exponents_self]
      by_contra hc
      rcases hQ.support i j h e (mem_support_iff.2 hc) with he | he | he
      · exact h1 (by simp [he])
      · exact h3 (by simp [he])
      · exact h2 he
  · rintro ⟨t, c, ht, hc, hdiag, hQ₀, hQ⟩
    refine ⟨ha, hdiag, fun i j => ?_, fun i j h => ?_, fun i j h e he => ?_⟩
    · by_cases h : i = j
      · rw [h, hdiag, map_zero]
      by_cases h0 : a i j = 0
      · rw [hQ₀ j i (Ne.symm h) ((ha.zero_iff i j).1 h0), hQ₀ i j h h0, rename_C, ht i j h0]
      · rw [hQ j i (Ne.symm h) fun h1 => h0 ((ha.zero_iff i j).2 h1), hQ i j h h0, sum_comm]
        simp only [map_add, map_sum, map_mul, map_pow, rename_C, rename_X, Equiv.swap_apply_left,
          Equiv.swap_apply_right, hc j i]
        simp only [add_comm, add_left_comm, mul_right_comm]
    · rw [hsingle]
      by_cases h0 : a i j = 0
      · simp [hQ₀ i j h h0, h0, exponents]
      · rw [hQ i j h h0, coeff_formula]
        simp [hpos h h0]
    · rw [mem_support_iff, ← exponents_self e] at he
      rw [hsingle, hsingle', ← exponents_self e, exponents_inj, exponents_inj, exponents_self]
      by_cases h0 : a i j = 0
      · rw [hQ₀ i j h h0, coeff_C, exponents_self] at he
        have : e = 0 := by
          by_contra h'
          exact he (if_neg (Ne.symm h'))
        exact .inl (by simp [this, h0])
      · rw [hQ i j h h0, coeff_formula] at he
        by_contra h'
        rw [not_or, not_or] at h'
        exact he (by rw [if_neg h'.1, if_neg h'.2.1, if_neg h'.2.2, add_zero, add_zero])

end KacMoody
