import Canon.Lemmas.Cluster.TropicalValue
import Canon.Published3.Cluster.TropicalValue

/-!
# Tropical values at the basis vectors

In the study of the mutations of a seed with principal coefficients a positive rational function has
a least exponent in each variable. It is the tropical value at the basis vector of the variable.
-/

namespace Published3.Links.TropicalValue

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

/-- A polynomial in which all variables but one are put to one, as a sum over the monomials. -/
theorem axisHom_eq_sum (j : σ) (p : MvPolynomial σ ℕ) :
    Cluster.axisHom j p = ∑ a ∈ p.support, Polynomial.monomial (a j) (p.coeff a) := by
  rw [Cluster.axisHom, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  rw [Finset.prod_eq_single j, if_pos rfl]
  · intro i _ hi
    rw [if_neg hi, one_pow]
  · intro hj
    rw [Finsupp.notMem_support_iff.1 hj, pow_zero]

/-- The exponents of a variable in a polynomial with natural coefficients are those that remain when
the other variables are put to one. -/
theorem coeff_axisHom_ne_zero_iff (j : σ) (p : MvPolynomial σ ℕ) (n : ℕ) :
    (Cluster.axisHom j p).coeff n ≠ 0 ↔ ∃ a ∈ p.support, a j = n := by
  rw [axisHom_eq_sum, Polynomial.finsetSum_coeff, Ne, Finset.sum_eq_zero_iff]
  simp only [Polynomial.coeff_monomial, ite_eq_right_iff, mem_support_iff]
  push Not
  refine exists_congr fun a => ?_
  tauto

/-- The least exponent of a variable is the least weight of a monomial for the weight that is one on
this variable and zero on the others. -/
theorem isLeast_axisOrder (j : σ) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) :
    IsLeast {w : ℤ | ∃ a ∈ p.support, w = Finsupp.weight (Pi.single j 1) a}
      (Cluster.axisOrder j p) := by
  have h : ∀ a : σ →₀ ℕ, Finsupp.weight (Pi.single j (1 : ℤ)) a = a j := fun a => by
    rw [Finsupp.weight_single_index, nsmul_one]
  constructor
  · obtain ⟨a, ha, haj⟩ := (coeff_axisHom_ne_zero_iff j p (Cluster.axisOrder j p)).1
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (Cluster.axisHom_ne_zero j hp))
    exact ⟨a, ha, by rw [h, haj]⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [h]
    exact Nat.cast_le.2 (Polynomial.natTrailingDegree_le_of_ne_zero
      ((coeff_axisHom_ne_zero_iff j p _).2 ⟨a, ha, rfl⟩))

/-- The value of the proofs at a variable is the tropical value at the basis vector of this
variable. -/
theorem hasTropicalValue_iff (j : σ) (z : FractionRing (MvPolynomial σ ℚ)) (v : ℤ) :
    _root_.Cluster.HasTropicalValue j z v ↔
      Published3.Cluster.HasTropicalValue (Pi.single j 1) z v := by
  have h0 : ∀ {q : MvPolynomial σ ℕ}, q ≠ 0 → Cluster.natFractionHom σ q ≠ 0 := fun hq h =>
    hq (Cluster.natFractionHom_injective σ (h.trans (map_zero _).symm))
  constructor
  · rintro ⟨p, q, hp, hq, e, rfl⟩
    exact ⟨p, q, _, _, isLeast_axisOrder j hp, isLeast_axisOrder j hq,
      (eq_div_iff (h0 hq)).2 e, rfl⟩
  · rintro ⟨P, Q, p, q, hp, hq, rfl, rfl⟩
    have hP : P ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha, -⟩ := hp.1
      simp at ha
    have hQ : Q ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha, -⟩ := hq.1
      simp at ha
    refine ⟨P, Q, hP, hQ, div_mul_cancel₀ _ (h0 hQ), ?_⟩
    rw [hp.unique (isLeast_axisOrder j hP), hq.unique (isLeast_axisOrder j hQ)]

end Published3.Links.TropicalValue
