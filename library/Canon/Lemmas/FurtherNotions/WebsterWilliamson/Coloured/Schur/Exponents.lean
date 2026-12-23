import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Raise
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# Schur functions times powers of one variable

The product of a power of the last variable with a Schur function of the other variables is a
combination of powers of the last variable, with symmetric functions of all variables as
coefficients. The coefficient of the largest power is the determinant of Jacobi and Trudi for the
exponents of the bialternant formula. So it is zero or, up to a sign, a Schur function.

## Main definitions

* `WebsterWilliamson.Schur.exponentDet h a`: the determinant for the exponents `a`.

## Main results

* `WebsterWilliamson.Schur.exponentDet_eq`: it is zero or a Schur function, up to a sign.
* `WebsterWilliamson.Schur.exists_eval₂_eq_jtDet`: a Schur function of all variables, as a
  polynomial in the last one.
* `WebsterWilliamson.Schur.exists_eval₂_eq_pow_mul_jtDet`: the product of a power of the last
  variable with a Schur function of the others.
-/

open Polynomial JacobiTrudi Finset

namespace WebsterWilliamson.Schur

variable {n : ℕ} {R : Type*} [CommRing R]

section Exponents

variable (h : ℕ → R)

/-- The determinant of Jacobi and Trudi for the exponents of the bialternant formula. -/
noncomputable def exponentDet (a : Fin n → ℕ) : R :=
  (Matrix.of fun i j : Fin n ↦ extend h ((a i : ℤ) + j + 1 - n)).det

theorem exponentDet_add_top (b : Fin n → ℕ) : exponentDet h (fun j ↦ b j + top j) = jtDet h b := by
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ congrArg (extend h) ?_)
  have := i.isLt
  simp only [top]
  omega

/-- The determinant for some exponents is zero or, up to a sign, a Schur function. -/
theorem exponentDet_eq {c : ℕ} {a : Fin n → ℕ} (ha : ∀ j, a j < c) : exponentDet h a = 0 ∨
    ∃ (u : ℤˣ) (b : Box n c), (∀ i, ∃ j, (b.1 j : ℕ) ≤ a i) ∧
      exponentDet h a = u • jtDet h fun j ↦ b.1 j := by
  by_cases hi : Function.Injective a
  · obtain ⟨σ, b, hb, hσ⟩ := exists_perm_antitone hi ha
    refine .inr ⟨σ.sign, ⟨b, hb⟩, fun i ↦ ⟨σ.symm i, ?_⟩, ?_⟩
    · have := hσ (σ.symm i)
      rw [σ.apply_symm_apply] at this
      exact this ▸ Nat.le_add_right ..
    · have h₁ := Matrix.det_permute σ (Matrix.of fun i j : Fin n ↦ extend h ((a i : ℤ) + j + 1 - n))
      have h₂ : exponentDet h (fun j ↦ b j + top j) = (σ.sign : ℤ) * exponentDet h a := by
        rw [exponentDet, exponentDet, ← h₁]
        refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id, hσ]
      rw [← exponentDet_add_top, h₂, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul,
        Int.units_coe_mul_self, Int.cast_one, one_mul]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hi
    exact .inl (Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp only [Matrix.of_apply, hij]))

end Exponents

variable (x : Fin (n + 1) → R) {A : Subring R}

/-- The complete symmetric functions of all variables but the last one. -/
theorem extend_completeHom_castSucc (p : ℤ) : extend (completeHom fun j ↦ x (Fin.castSucc j)) p =
    extend (completeHom x) p - x (Fin.last n) * extend (completeHom x) (p - 1) := by
  obtain hp | rfl | hp := lt_trichotomy p 0
  · simp [extend_of_neg _ hp, extend_of_neg _ (show p - 1 < 0 by omega)]
  · simp [extend]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = (k + 1 : ℕ) := ⟨(p - 1).toNat, by omega⟩
    rw [extend_natCast, extend_natCast, completeHom_succ_eq_add]
    simp

/-- A Schur function of all variables, as a polynomial in the last one. -/
theorem exists_eval₂_eq_jtDet (hA : ∀ k, completeHom (fun j ↦ x (Fin.castSucc j)) k ∈ A)
    {b : Fin (n + 1) → ℕ} (hb : Antitone b) : ∃ P : A[X], P.natDegree ≤ b 0 ∧
      P.coeff (b 0) = jtDet (completeHom fun j ↦ x (Fin.castSucc j)) (fun j ↦ b j.succ) ∧
        P.eval₂ A.subtype (x (Fin.last n)) = jtDet (completeHom x) b := by
  let h (k : ℕ) : A := ⟨_, hA k⟩
  have hP := jtDet_withVariable h hb le_rfl
  refine ⟨jtDet (withVariable h) b, hP.1, ?_, ?_⟩
  · refine (congrArg A.subtype hP.2).trans ?_
    rw [if_pos rfl, map_mul, map_jtDet]
    simp [h]
  · have h₂ : (fun k ↦ eval₂RingHom A.subtype (x (Fin.last n)) (withVariable h k)) =
        completeHom x := by
      funext k
      induction k with
      | zero => simp [withVariable, h]
      | succ k ih =>
        rw [withVariable_succ, map_add, map_mul, ih, completeHom_succ_eq_add]
        simp [h]
    exact (map_jtDet (eval₂RingHom A.subtype (x (Fin.last n))) _ b).trans (congrArg (jtDet · b) h₂)

/-- The signed elementary symmetric functions of all variables but one, as combinations of powers of
this one. -/
theorem coeff_elemSeries_erase {N : ℕ} (x : Fin N → R) (j : Fin N) (r : ℕ) :
    PowerSeries.coeff r (elemSeries x (univ.erase j)) =
      ∑ e ∈ range (r + 1), x j ^ e * PowerSeries.coeff (r - e) (elemSeries x univ) := by
  have h : elemSeries x (univ.erase j) = geomSeries (x j) * elemSeries x univ := by
    rw [elemSeries, elemSeries, ← mul_prod_erase univ _ (mem_univ j), ← mul_assoc, geomSeries_mul,
      one_mul]
  rw [h, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geomSeries]

/-- A subring with the complete symmetric functions contains the elementary ones. -/
theorem coeff_elemSeries_mem {N : ℕ} {x : Fin N → R} (hA : ∀ k, completeHom x k ∈ A) (r : ℕ) :
    PowerSeries.coeff r (elemSeries x univ) ∈ A := by
  obtain hr | hr := le_or_gt r N
  · obtain ⟨f, hf⟩ := exists_map_eq_prod hA
    have := coeff_prod_X_sub_C x univ (r := r) (k := N - r) (by simp [hr])
    rw [← this, ← hf, coeff_map]
    exact (f.coeff _).2
  · rw [coeff_elemSeries_eq_zero x _ (by simpa using hr)]
    exact zero_mem A

/-- A power of the last variable times a Schur function of the others, as a polynomial in the last
one. -/
theorem exists_eval₂_eq_pow_mul_jtDet (hA : ∀ k, completeHom x k ∈ A) (i : ℕ) (b : Fin n → ℕ) :
    ∃ P : A[X], P.natDegree ≤ n ∧
      P.coeff n = exponentDet (completeHom x) (Fin.cons i fun j ↦ b j + top j) ∧
        P.eval₂ A.subtype (x (Fin.last n)) =
          x (Fin.last n) ^ i * jtDet (completeHom fun j ↦ x (Fin.castSucc j)) b := by
  let z := x (Fin.last n)
  let h := completeHom x
  let E (r : ℕ) : R := PowerSeries.coeff r (elemSeries x univ)
  let B (u : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (Fin.cons u fun (q : Fin n) (s : Fin (n + 1)) ↦ extend h ((b q : ℤ) - q - 1 + s))
  let J (r : ℕ) : R := (B fun s ↦ extend h ((i + (s : ℕ) : ℕ) - (r : ℤ))).det
  have hh (p : ℤ) : extend h p ∈ A := by
    rw [extend]
    split_ifs
    exacts [hA _, zero_mem A]
  have hJ (r : ℕ) : J r ∈ A := by
    rw [show J r = _ from Matrix.det_apply _]
    refine sum_mem fun σ _ ↦ ?_
    rw [Units.smul_def]
    refine zsmul_mem (prod_mem fun s _ ↦ ?_) _
    refine Fin.cases ?_ (fun q ↦ ?_) (σ s)
    exacts [hh _, hh _]
  have h₁ : z ^ i * jtDet (completeHom fun j ↦ x (Fin.castSucc j)) b =
      (B fun s ↦ z ^ (i + (s : ℕ))).det := by
    let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (Fin.cons (Fin.cons (z ^ i) 0)
      fun (q : Fin n) ↦ Fin.cons (extend h ((b q : ℤ) - q - 1))
        fun s : Fin n ↦ extend (completeHom fun j ↦ x (Fin.castSucc j)) ((b q : ℤ) - q + s))
    have hB : (B fun s ↦ z ^ (i + (s : ℕ))).det = B'.det := by
      refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ ↦ z) (fun q ↦ ?_) fun q s ↦ ?_
      · refine Fin.cases ?_ (fun q ↦ ?_) q <;> simp [B, B']
      · refine Fin.cases ?_ (fun q ↦ ?_) q
        · simp [B, B', ← add_assoc, pow_succ']
        · have h₀ : (b q : ℤ) - q - 1 + (s.succ : ℕ) = b q - q + s := by
            push_cast [Fin.val_succ]
            ring
          have h₁ : (b q : ℤ) - q - 1 + (s.castSucc : ℕ) = b q - q + s - 1 := by
            rw [Fin.val_castSucc]; ring
          simp only [B, B', Matrix.of_apply, Fin.cons_succ, h₀, h₁, extend_completeHom_castSucc]
          ring
    rw [hB, Matrix.det_succ_row_zero, Finset.sum_eq_single 0 (fun s _ hs ↦ ?_) (by simp)]
    · simp only [Fin.val_zero, pow_zero, one_mul, B', Matrix.of_apply, Fin.cons_zero]
      exact congrArg _ (congrArg Matrix.det (Matrix.ext fun q s ↦ by simp))
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 hs
      simp [B']
  have h₂ : (B fun s ↦ z ^ (i + (s : ℕ))).det = ∑ r ∈ range (n + 1),
      PowerSeries.coeff r (elemSeries x (univ.erase (Fin.last n))) * J r := by
    have hp (s : Fin (n + 1)) := pow_eq_sum_mul_completeHom x (Fin.last n) (i + s)
    simp only [J, Matrix.det_succ_row_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [B, Matrix.of_apply, Fin.cons_zero]
    rw [hp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have : (Matrix.of (Fin.cons (fun s : Fin (n + 1) ↦ z ^ (i + (s : ℕ)))
          fun (q : Fin n) (s : Fin (n + 1)) ↦ extend h ((b q : ℤ) - q - 1 + s))).submatrix
            Fin.succ s.succAbove = (Matrix.of (Fin.cons (fun s : Fin (n + 1) ↦ extend h
              ((i + (s : ℕ) : ℕ) - (r : ℤ))) fun (q : Fin n) (s : Fin (n + 1)) ↦
                extend h ((b q : ℤ) - q - 1 + s))).submatrix Fin.succ s.succAbove := rfl
    rw [this]
    ring
  let P : A[X] := ∑ r ∈ range (n + 1), ∑ e ∈ range (r + 1),
    monomial e (⟨E (r - e), coeff_elemSeries_mem hA _⟩ * ⟨J r, hJ r⟩)
  refine ⟨P, ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r hr ↦ natDegree_sum_le_of_forall_le _ _ fun e he ↦
      (natDegree_monomial_le _).trans ?_
    rw [Finset.mem_range] at *
    omega
  · rw [finsetSum_coeff, Finset.sum_eq_single n (fun r hr hr' ↦ ?_) (by simp), finsetSum_coeff,
      Finset.sum_eq_single n (fun e _ he ↦ coeff_monomial_of_ne _ he.symm) (by simp),
      coeff_monomial_same]
    · have hE : E (n - n) = 1 := by simp [E, elemSeries, map_prod]
      refine (congrArg (· * J n) hE).trans ((one_mul _).trans ?_)
      refine congrArg Matrix.det (Matrix.ext fun q s ↦ ?_)
      have := s.isLt
      refine Fin.cases ?_ (fun q ↦ ?_) q
      · simp only [B, Matrix.of_apply, Fin.cons_zero]
        exact congrArg (extend h) (by push_cast; ring)
      · simp only [B, Matrix.of_apply, Fin.cons_succ]
        refine congrArg (extend h) ?_
        have := q.isLt
        simp only [top]
        omega
    · rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun e he ↦ coeff_monomial_of_ne _ ?_
      rw [Finset.mem_range] at *
      omega
  · rw [h₁, h₂, eval₂_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [eval₂_finsetSum, coeff_elemSeries_erase, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [eval₂_monomial, mul_comm, mul_assoc]
    rfl

end WebsterWilliamson.Schur
