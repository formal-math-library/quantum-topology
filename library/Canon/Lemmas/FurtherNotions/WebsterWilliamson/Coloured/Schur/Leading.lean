import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Staircase
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# The leading monomials of the Schur polynomials

In the lexicographic order, the largest monomial of the Schur polynomial of a partition in `n`
variables is the one with the parts of the partition as exponents. Its coefficient is one.

## Main results

* `WebsterWilliamson.Schur.coeff_jtDet_self`: the coefficient of the largest monomial.
* `WebsterWilliamson.Schur.toLex_le_of_mem_support`: the other monomials are smaller.
* `WebsterWilliamson.Schur.apply_le_of_mem_support`: their exponents are at most the largest part.
-/

open MvPolynomial JacobiTrudi

noncomputable section

namespace WebsterWilliamson.Schur

variable {n : ℕ}

theorem det_pow_eq_sum {S : Type*} [CommRing S] (x : Fin n → S) (a : Fin n → ℕ) :
    (Matrix.of fun i j ↦ x j ^ a i).det =
      ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ∏ j, x (σ j) ^ a j := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-- The exponents of a monomial. -/
abbrev exponents (a : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm a

theorem prod_X_pow (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∏ j, (X (σ j) : MvPolynomial (Fin n) ℤ) ^ a j = monomial (exponents (a ∘ σ.symm)) 1 := by
  rw [← Equiv.prod_comp σ.symm, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- Decreasing exponents are the largest among their permutations. -/
theorem toLex_comp_lt {a : Fin n → ℕ} (ha : StrictAnti a) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    toLex (exponents (a ∘ σ)) < toLex (exponents a) := by
  have h : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hσ (Equiv.ext h)
  let i := Fin.find (fun i ↦ σ i ≠ i) h
  have hi : σ i ≠ i := Fin.find_spec h
  have hlt (j : Fin n) (hj : j < i) : σ j = j := by
    by_contra hj'
    exact (Fin.find_min h hj) hj'
  refine Finsupp.Lex.lt_iff.2 ⟨i, fun j hj ↦ congrArg a (hlt j hj), ha ?_⟩
  refine (lt_or_gt_of_ne hi).resolve_left fun h ↦ hi ?_
  exact σ.injective (hlt _ h)

section Alternant

variable {a : Fin n → ℕ} (ha : StrictAnti a)

include ha

/-- The coefficients of an alternant. -/
theorem coeff_det_pow {d : Fin n →₀ ℕ} (hd : toLex (exponents a) ≤ toLex d) :
    coeff d (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i).det =
      if exponents a = d then 1 else 0 := by
  classical
  rw [det_pow_eq_sum, coeff_sum, Finset.sum_eq_single 1 (fun σ _ hσ ↦ ?_) (by simp)]
  · rw [prod_X_pow, Equiv.Perm.sign_one, Units.val_one, one_smul, coeff_monomial]
    rfl
  · rw [prod_X_pow, coeff_smul, coeff_monomial, if_neg, smul_zero]
    rintro rfl
    exact hd.not_gt (toLex_comp_lt ha fun h ↦ hσ (inv_eq_one.1 h))

theorem degree_det_pow :
    MonomialOrder.lex.degree (Matrix.of fun i j : Fin n ↦
      (X j : MvPolynomial (Fin n) ℤ) ^ a i).det = exponents a := by
  refine MonomialOrder.lex.toSyn.injective (le_antisymm ?_ ?_)
  · refine MonomialOrder.degree_le_iff.2 fun d hd ↦ ?_
    by_contra! h
    replace h : toLex (exponents a) < toLex d := h
    refine mem_support_iff.1 hd ((coeff_det_pow ha h.le).trans (if_neg ?_))
    rintro rfl
    exact h.false
  · refine MonomialOrder.le_degree (mem_support_iff.2 ?_)
    rw [coeff_det_pow ha le_rfl, if_pos rfl]
    exact one_ne_zero

theorem monic_det_pow : MonomialOrder.lex.Monic (Matrix.of fun i j : Fin n ↦
    (X j : MvPolynomial (Fin n) ℤ) ^ a i).det := by
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, degree_det_pow ha, coeff_det_pow ha le_rfl,
    if_pos rfl]

end Alternant

variable {b : Fin n → ℕ} (hb : Antitone b)

include hb

theorem monic_jtDet_and :
    MonomialOrder.lex.Monic (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) ∧
      MonomialOrder.lex.degree (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) =
        exponents b := by
  have h := jtDet_completeHom_mul_alternant (X : Fin n → MvPolynomial (Fin n) ℤ) b
  have h₁ : StrictAnti fun i : Fin n ↦ n - 1 - (i : ℕ) := fun i j hij ↦ by
    have := Fin.lt_def.1 hij
    dsimp only
    omega
  have h₂ : StrictAnti fun i : Fin n ↦ b i + (n - 1 - (i : ℕ)) := fun i j hij ↦
    Nat.add_lt_add_of_le_of_lt (hb hij.le) (h₁ hij)
  have h₃ := congrArg MonomialOrder.lex.leadingCoeff h
  rw [MonomialOrder.leadingCoeff_mul, monic_det_pow h₁, monic_det_pow h₂, mul_one] at h₃
  refine ⟨h₃, ?_⟩
  have h₄ := congrArg MonomialOrder.lex.degree h
  rw [MonomialOrder.degree_mul (MonomialOrder.Monic.ne_zero h₃) (monic_det_pow h₁).ne_zero,
    degree_det_pow h₁, degree_det_pow h₂] at h₄
  exact add_right_cancel (h₄.trans (Finsupp.ext fun _ ↦ rfl))

/-- The coefficient of the largest monomial of a Schur polynomial. -/
theorem coeff_jtDet_self :
    coeff (exponents b) (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) = 1 := by
  obtain ⟨h₁, h₂⟩ := monic_jtDet_and hb
  rw [← h₂]
  exact h₁

/-- The monomials of a Schur polynomial. -/
theorem toLex_le_of_mem_support {d : Fin n →₀ ℕ}
    (hd : d ∈ (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b).support) :
    toLex d ≤ toLex (exponents b) := by
  rw [← (monic_jtDet_and hb).2]
  exact MonomialOrder.lex.le_degree hd

omit hb in
theorem rename_jtDet (σ : Equiv.Perm (Fin n)) :
    rename σ (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) =
      jtDet (completeHom X) b := by
  refine (map_jtDet (rename σ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom _ b).trans
    (congrArg (jtDet · b) (funext fun k ↦ ?_))
  have := map_completeHom (rename σ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom X k
  simpa [completeHom, Equiv.prod_comp σ fun j : Fin n ↦
    geomSeries (X j : MvPolynomial (Fin n) ℤ)] using this

/-- The exponents of the monomials of a Schur polynomial are at most the largest part. -/
theorem apply_le_of_mem_support {d : Fin n →₀ ℕ}
    (hd : d ∈ (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b).support) (j : Fin n) :
    d j ≤ b ⟨0, j.pos⟩ := by
  let i : Fin n := ⟨0, j.pos⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have h₁ : d.mapDomain σ ∈
      (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b).support := by
    rw [mem_support_iff, ← rename_jtDet σ, coeff_rename_mapDomain σ σ.injective]
    exact mem_support_iff.1 hd
  have h₂ : d.mapDomain σ i = d j := by
    rw [← Equiv.swap_apply_right i j]
    exact Finsupp.mapDomain_apply σ.injective d j
  by_contra! h
  exact (toLex_le_of_mem_support hb h₁).not_gt (Finsupp.Lex.lt_iff.2 ⟨i, fun k hk ↦
    (Nat.not_lt_zero _ (Fin.lt_def.1 hk)).elim, h.trans_eq h₂.symm⟩)

end WebsterWilliamson.Schur
