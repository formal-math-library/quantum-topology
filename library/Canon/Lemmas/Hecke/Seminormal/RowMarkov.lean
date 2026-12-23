/-
The values of Markov traces at the idempotents of the rows.
-/
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric

/-!
# Markov traces at one row

The idempotents `E k` of the rows satisfy `[k + 1] E (k + 1) = E k (1 + [k] T k) E k`, so a family
of traces with the Markov properties `τ (x) = δ τ x`, `τ (x T) = z τ x` takes the values
`τ (E k) ∏ [j + 1] = ∏ (δ + [j] z)`, `j < k`, at them.

* `HeckeAlgebraB.ContentRep.incl_matUnit_row_mul_mul`: the recursion.
* `HeckeAlgebraB.ContentRep.markov_matUnit_row_mul_prod`: the values.
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram Matrix

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The last cell of a tableau that restricts to one row. -/
theorem box_last_of_trunc_eq_row {k : ℕ} {U : Std (k + 1)} (h : U.trunc = Std.row k) :
    U.box (Fin.last k) = (0, k) ∨ U.box (Fin.last k) = (1, 0) := by
  have hbox : ∀ i : Fin k, U.box i.castSucc = (0, i.val) := fun i =>
    congrArg (fun W : Std k => W.box i) h
  have hlt : ∀ i, i < Fin.last k → ∃ a : Fin k, i = a.castSucc := fun i hi =>
    ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  obtain ⟨p, q, hpq⟩ : ∃ p q, U.box (Fin.last k) = (p, q) := ⟨_, _, rfl⟩
  rw [hpq]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · left
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · exact absurd (U.isStdSeq.1 ((hbox ⟨0, hk⟩).trans hpq.symm))
          (Fin.castSucc_lt_last _).ne
    · obtain ⟨i, hi, hib⟩ := U.isStdSeq.2.2 (Fin.last k) (by rw [hpq]; exact hq)
      obtain ⟨a, rfl⟩ := hlt i hi
      rw [hbox, hpq] at hib
      simp only [Prod.mk.injEq, true_and] at hib
      have ha := a.isLt
      rcases lt_or_eq_of_le (show q ≤ k by omega) with hlt' | rfl
      · exact absurd (U.isStdSeq.1 ((hbox ⟨q, hlt'⟩).trans hpq.symm)) (Fin.castSucc_lt_last _).ne
      · rfl
  · right
    obtain ⟨i, hi, hib⟩ := U.isStdSeq.2.1 (Fin.last k) (by rw [hpq]; exact hp)
    obtain ⟨a, rfl⟩ := hlt i hi
    rw [hbox, hpq] at hib
    simp only [Prod.mk.injEq] at hib
    obtain rfl : p = 1 := by omega
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rfl
    · obtain ⟨j, hj, hjb⟩ := U.isStdSeq.2.2 (Fin.last k) (by rw [hpq]; exact hq)
      obtain ⟨b, rfl⟩ := hlt j hj
      rw [hbox, hpq] at hjb
      simp at hjb

/-- The content of the last cell of a tableau that restricts to one row decides whether it is
one row. -/
theorem content_last_of_trunc_eq_row {k : ℕ} {U : Std (k + 2)} (h : U.trunc = Std.row (k + 1)) :
    (U = Std.row (k + 2) ∧ U.content (Fin.last (k + 1)) = (k : ℤ) + 1) ∨
      (U ≠ Std.row (k + 2) ∧ U.content (Fin.last (k + 1)) = -1) := by
  rcases box_last_of_trunc_eq_row h with hb | hb
  · refine Or.inl ⟨Std.ext_trunc_last (h.trans (Std.ext fun j => rfl)) (by rw [hb]; rfl), ?_⟩
    simp [YoungDiagram.Std.content, hb]
  · refine Or.inr ⟨fun e => ?_, by simp [YoungDiagram.Std.content, hb]⟩
    rw [e] at hb
    simp [Std.row] at hb

/-- The idempotent of a row on one more strand is the diagonal of the tableaux that restrict to
it. -/
theorem seminormalRep_incl_matUnit_row (ht : Admissible t) (k : ℕ) :
    seminormalRep ht (k + 1)
        (incl ((t : R) - 1) (t : R) (Nat.le_succ k) (matUnit ht (Std.row k) (Std.row k))) =
      diagonal fun U => if U.trunc = Std.row k then 1 else 0 := by
  ext U V
  rw [seminormalRep_incl_matUnit ht rfl, diagonal_apply]
  by_cases hUV : U = V
  · subst hUV
    simp
  · rw [if_neg hUV, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hUV (Std.ext_trunc_last (h1.trans h2.symm) h3)

/-- **The recursion of the idempotents of the rows.** -/
theorem incl_matUnit_row_mul_mul (ht : Admissible t) (k : ℕ) :
    incl ((t : R) - 1) (t : R) (Nat.le_succ (k + 1))
          (matUnit ht (Std.row (k + 1)) (Std.row (k + 1))) *
        (1 + qnum t ((k : ℤ) + 1) • T ((t : R) - 1) (t : R) (n := k + 2) (Fin.last k)) *
        incl ((t : R) - 1) (t : R) (Nat.le_succ (k + 1))
          (matUnit ht (Std.row (k + 1)) (Std.row (k + 1))) =
      qnum t ((k : ℤ) + 2) • matUnit ht (Std.row (k + 2)) (Std.row (k + 2)) := by
  classical
  apply seminormalRep_injective ht (k + 2)
  rw [map_mul, map_mul, seminormalRep_incl_matUnit_row, map_add, map_one, map_smul, map_smul,
    seminormalRep_matUnit ht rfl]
  ext U V
  rw [mul_diagonal, diagonal_mul]
  by_cases hU : U.trunc = Std.row (k + 1)
  swap
  · rw [if_neg hU, zero_mul, zero_mul, Matrix.smul_apply, Matrix.single_apply, if_neg, smul_zero]
    rintro ⟨rfl, -⟩
    exact hU (Std.ext fun j => rfl)
  by_cases hV : V.trunc = Std.row (k + 1)
  swap
  · rw [if_neg hV, mul_zero, Matrix.smul_apply, Matrix.single_apply, if_neg, smul_zero]
    rintro ⟨-, rfl⟩
    exact hV (Std.ext fun j => rfl)
  rw [if_pos hU, if_pos hV, one_mul, mul_one, Matrix.add_apply, Matrix.smul_apply,
    seminormalRep_T_apply]
  have hL : (posL (Fin.last k : Fin (k + 2 - 1)) : Fin (k + 2)) = (Fin.last k).castSucc := rfl
  have hR : (posR (Fin.last k : Fin (k + 2 - 1)) : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have hcL : ∀ W : Std (k + 2), W.trunc = Std.row (k + 1) →
      W.content (Fin.last k).castSucc = k := fun W hW => by
    have h1 := congrArg (fun X : Std (k + 1) => X.content (Fin.last k)) hW
    exact h1.trans (Std.row_content _ _)
  have hsw : ¬ V.content ∘ Equiv.swap (posL (Fin.last k : Fin (k + 2 - 1)))
      (posR (Fin.last k : Fin (k + 2 - 1))) = U.content := fun h => by
    have h1 := congrFun h (Fin.last k).castSucc
    rw [Function.comp_apply, hL, hR, Equiv.swap_apply_left, hcL U hU] at h1
    rcases content_last_of_trunc_eq_row hV with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  rw [if_neg hsw, add_zero, Matrix.smul_apply, Matrix.single_apply, hL, hR, hcL V hV]
  by_cases hUV : U = V
  swap
  · rw [Matrix.one_apply_ne hUV, if_neg (Ne.symm hUV), if_neg]
    · simp
    · rintro ⟨rfl, rfl⟩
      exact hUV rfl
  subst hUV
  rw [Matrix.one_apply_eq, if_pos rfl]
  rcases content_last_of_trunc_eq_row hU with ⟨e, h2⟩ | ⟨e, h2⟩
  · rw [h2, show (k : ℤ) + 1 - k = 1 by ring, diagC_one, if_pos ⟨e.symm, e.symm⟩,
      show (k : ℤ) + 2 = 1 + ((k : ℤ) + 1) by ring, qnum_add t 1 ((k : ℤ) + 1), qnum_one, zp_one]
    simp only [smul_eq_mul]
    ring
  · rw [h2, show (-1 : ℤ) - k = -((k : ℤ) + 1) by ring,
      if_neg fun e' => e e'.1.symm, diagC, ht.qinv_neg (by omega), smul_zero, smul_eq_mul]
    have h1 := ht.qinv_mul (d := (k : ℤ) + 1) (by omega)
    have h3 := zp_neg_mul t ((k : ℤ) + 1)
    linear_combination (-(zp t (-((k : ℤ) + 1)) * zp t ((k : ℤ) + 1))) * h1 - h3

/-- The only idempotent on one strand is `1`. -/
theorem matUnit_row_one (ht : Admissible t) : matUnit ht (Std.row 1) (Std.row 1) = 1 := by
  rw [← sum_matUnit_self ht 1, Finset.sum_eq_single (Std.row 1) (fun U _ hU => absurd ?_ hU)
    (fun h => absurd (Finset.mem_univ _) h)]
  refine Std.ext fun j => ?_
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  obtain ⟨a, b, hab⟩ : ∃ a b, U.box 0 = (a, b) := ⟨_, _, rfl⟩
  have h1 : a = 0 := by
    by_contra h
    obtain ⟨i, hi, -⟩ := U.isStdSeq.2.1 0 (by rw [hab]; exact Nat.pos_of_ne_zero h)
    exact absurd hi (Fin.not_lt_zero i)
  have h2 : b = 0 := by
    by_contra h
    obtain ⟨i, hi, -⟩ := U.isStdSeq.2.2 0 (by rw [hab]; exact Nat.pos_of_ne_zero h)
    exact absurd hi (Fin.not_lt_zero i)
  rw [hab, h1, h2]
  rfl

/-- **Markov traces at one row.** -/
theorem markov_matUnit_row_mul_prod (ht : Admissible t) {S : Type*} [CommRing S] [Algebra R S]
    (τ : ∀ m, HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] S) (δ z : S)
    (h1 : τ 1 1 = δ) (hcomm : ∀ m x y, τ m (x * y) = τ m (y * x))
    (hincl : ∀ m x, τ (m + 1 + 1) (incl _ _ (Nat.le_succ (m + 1)) x) = δ * τ (m + 1) x)
    (hmark : ∀ m x, τ (m + 1 + 1) (incl _ _ (Nat.le_succ (m + 1)) x *
      T _ _ (n := m + 2) (Fin.last m)) = z * τ (m + 1) x) (k : ℕ) :
    τ (k + 1) (matUnit ht (Std.row (k + 1)) (Std.row (k + 1))) *
        ∏ j ∈ Finset.range (k + 1), algebraMap R S (qnum t ((j : ℤ) + 1)) =
      ∏ j ∈ Finset.range (k + 1), (δ + algebraMap R S (qnum t j) * z) := by
  induction k with
  | zero => simp [matUnit_row_one ht, h1]
  | succ k ih =>
    set e := matUnit ht (Std.row (k + 1)) (Std.row (k + 1)) with he
    have hee : e * e = e := (isIdempotentElem_matUnit_self ht _).eq
    have h2 : algebraMap R S (qnum t ((k : ℤ) + 2)) *
        τ (k + 2) (matUnit ht (Std.row (k + 2)) (Std.row (k + 2))) =
        (δ + algebraMap R S (qnum t ((k : ℤ) + 1)) * z) * τ (k + 1) e := by
      rw [← Algebra.smul_def, ← map_smul, ← incl_matUnit_row_mul_mul ht k, ← he, hcomm,
        ← mul_assoc, ← map_mul, hee, mul_add, mul_one, mul_smul_comm, map_add, map_smul,
        hincl, hmark, Algebra.smul_def]
      ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ _ (k + 1), ← ih,
      show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
    linear_combination (∏ j ∈ Finset.range (k + 1), algebraMap R S (qnum t ((j : ℤ) + 1))) * h2

end ContentRep

end HeckeAlgebraB
