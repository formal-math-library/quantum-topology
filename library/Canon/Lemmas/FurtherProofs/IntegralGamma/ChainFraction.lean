/-
Continued fractions whose terms after the first are at least two in absolute value.
-/
import Canon.Lemmas.LinearAlgebra.ChainMatrix
import Mathlib.Data.Int.Lemmas

/-!
# Chains with large entries

If the entries of a chain after the first are at least two in absolute value and the first is not
zero, then the matrices of all heads and tails of the chain are regular.  Every fraction with a
denominator other than zero is the continued fraction of such a chain.  For `1 / 0` there is the
chain `1, 0`.

## Main definitions and results

* `Matrix.IsHeadRegular a`: no head of the chain has numerator zero.
* `Matrix.det_chain_eq_chainState`: the determinant of a chain, regular or not.
* `Matrix.isChainRegular_of_large`, `Matrix.isHeadRegular_init_of_large`
* `Matrix.exists_large_chain_fraction`
-/

namespace Matrix

variable {n : ℕ}

/-- All heads of a chain have a numerator other than zero. -/
def IsHeadRegular : {n : ℕ} → (Fin n → ℤ) → Prop
  | 0, _ => True
  | _ + 1, b => chainState b 0 0 ≠ 0 ∧ IsHeadRegular (Fin.init b)

/-- The determinant of a chain is the numerator of its continued fraction. -/
theorem det_chain_eq_chainState : ∀ {n : ℕ} (a : Fin n → ℤ), (chain a).det = chainState a 0 0
  | 0, a => by simp [chainState]
  | 1, a => by simp [det_unique, chain_zero_zero, chainState]
  | n + 2, a => by
    have h0 : (chain a).submatrix Fin.succ (Fin.succAbove 0) = chain (Fin.tail a) := by
      ext i j
      exact chain_succ_succ a i j
    have h1 : ((chain a).submatrix Fin.succ (Fin.succAbove 1)).det =
        chainState (Fin.tail (Fin.tail a)) 0 0 := by
      rw [← det_chain_eq_chainState, det_succ_column_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun i _ => ?_]
      · have h2 : ((chain a).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0)
            Fin.succ = chain (Fin.tail (Fin.tail a)) := by
          ext i j
          rw [← chain_succ_succ, ← chain_succ_succ]
          rfl
        have h3 : chain a 1 0 = 1 := (chain_succ_zero a 0).trans (if_pos rfl)
        rw [h2]
        simp [h3]
      · simp [chain_succ_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => ?_, chainState_zero_apply, chainState_one_apply, h0,
      show Fin.succ (0 : Fin (n + 1)) = 1 from rfl, h1, det_chain_eq_chainState]
    · have h3 : chain a 0 1 = 1 := (chain_zero_succ a 0).trans (if_pos rfl)
      simp [chain_zero_zero, h3, sub_eq_add_neg]
    · rw [chain_zero_succ]; simp

/-- If all terms are at least two in absolute value, the numerator exceeds the denominator. -/
theorem abs_chainState_one_lt : ∀ {n : ℕ} (b : Fin n → ℤ), (∀ i, 2 ≤ |b i|) →
    |chainState b 1 0| < |chainState b 0 0|
  | 0, _, _ => by simp [chainState]
  | n + 1, b, h => by
    have ih := abs_chainState_one_lt (Fin.tail b) fun i => h i.succ
    rw [chainState_one_apply, chainState_zero_apply]
    have h1 := abs_sub_abs_le_abs_sub (b 0 * chainState (Fin.tail b) 0 0)
      (chainState (Fin.tail b) 1 0)
    rw [abs_mul] at h1
    nlinarith [h 0, abs_nonneg (chainState (Fin.tail b) 0 0)]

/-- The numerator of a chain with large entries is not zero. -/
theorem chainState_ne_zero_of_large (a : Fin (n + 1) → ℤ) (h0 : a 0 ≠ 0)
    (h : ∀ i : Fin n, 2 ≤ |a i.succ|) : chainState a 0 0 ≠ 0 := by
  have ih := abs_chainState_one_lt (Fin.tail a) h
  rw [chainState_zero_apply, ← abs_pos]
  have h1 := abs_sub_abs_le_abs_sub (a 0 * chainState (Fin.tail a) 0 0)
    (chainState (Fin.tail a) 1 0)
  rw [abs_mul] at h1
  nlinarith [Int.one_le_abs h0, abs_nonneg (chainState (Fin.tail a) 0 0)]

/-- A chain with large entries is regular. -/
theorem isChainRegular_of_large (a : Fin (n + 1) → ℤ) (h0 : a 0 ≠ 0)
    (h : ∀ i : Fin n, 2 ≤ |a i.succ|) : IsChainRegular a := by
  refine ⟨chainState_ne_zero_of_large a h0 h, ?_⟩
  induction n with
  | zero => trivial
  | succ n ih =>
    have h1 : Fin.tail a 0 ≠ 0 := fun h1 => by
      have := h 0
      rw [show a (Fin.succ 0) = 0 from h1] at this
      norm_num at this
    exact ⟨chainState_ne_zero_of_large _ h1 fun i => h i.succ,
      ih (Fin.tail a) h1 fun i => h i.succ⟩

/-- The heads of a chain with large entries are regular. -/
theorem isHeadRegular_init_of_large (a : Fin (n + 1) → ℤ) (h0 : a 0 ≠ 0)
    (h : ∀ i : Fin n, 2 ≤ |a i.succ|) : IsHeadRegular (Fin.init a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h1 : ∀ i : Fin n, 2 ≤ |Fin.init a i.succ| := fun i => h i.castSucc
    exact ⟨chainState_ne_zero_of_large (Fin.init a) h0 h1, ih (Fin.init a) h0 h1⟩

/-- The chain `1, 0` of the fraction `1 / 0` has signature zero. -/
theorem signature_chain_one_zero :
    ((chain (Fin.snoc (fun _ => 1) 0 : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).signature = 0 := by
  have h : (chain (Fin.snoc (fun _ => 1) 0 : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ) =
      !![1, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chain, Fin.snoc]
  obtain ⟨hp, hn⟩ := posInertia_negInertia_of_card_two_of_det_neg
    (B := (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (Fintype.card_fin 2)
    (by simp [det_fin_two])
  rw [h, signature, hp, hn]
  rfl

/-- **Every fraction with positive numerator and non-zero denominator** is, up to a common sign of
its terms, that of a chain with large entries. -/
theorem exists_large_chain_fraction {p q : ℤ} (hp : 0 < p) (hq : q ≠ 0) (hpq : IsCoprime p q) :
    ∃ (l : ℕ) (a : Fin (l + 1) → ℤ), a 0 ≠ 0 ∧ (∀ i : Fin l, 2 ≤ |a i.succ|) ∧
      (chainState a 0 0 = p ∧ chainState a 1 0 = q ∨
        chainState a 0 0 = -p ∧ chainState a 1 0 = -q) := by
  suffices H : ∃ (l : ℕ) (a : Fin (l + 1) → ℤ), p ≤ |a 0| * |q| ∧ (∀ i : Fin l, 2 ≤ |a i.succ|) ∧
      (chainState a 0 0 = p ∧ chainState a 1 0 = q ∨
        chainState a 0 0 = -p ∧ chainState a 1 0 = -q) by
    obtain ⟨l, a, h0, h⟩ := H
    exact ⟨l, a, fun h1 => by simp [h1] at h0; omega, h⟩
  induction hN : q.natAbs using Nat.strong_induction_on generalizing p q with
  | _ N ih =>
    obtain ⟨s, hs, hsq⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |q| = s * q := by
      rcases abs_choice q with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    by_cases h1 : |q| = 1
    · refine ⟨0, fun _ => p * q, ?_, fun i => i.elim0, ?_⟩
      · rw [abs_mul, h1, abs_of_pos hp]; simp
      · rcases hs with rfl | rfl
        · exact Or.inl (by
            obtain rfl : q = 1 := by omega
            simp [chainState])
        · exact Or.inr (by
            obtain rfl : q = -1 := by omega
            simp [chainState])
    · set r := |q| - p % q with hr
      have hqpos : 0 < |q| := abs_pos.2 hq
      have hm0 : p % q ≠ 0 := fun h0 => h1 (Int.isUnit_iff_abs_eq.1
        (hpq.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero h0) dvd_rfl))
      have hm1 := Int.emod_nonneg p hq
      have hm2 := Int.emod_lt_abs p hq
      have hr0 : 0 < r := by omega
      have hr1 : r < |q| := by omega
      have hc : (p / q + s) * q = p + r := by
        have := Int.emod_add_mul_ediv p q
        rw [hr, hsq]
        linear_combination this
      have hcop : IsCoprime |q| (s * r) := by
        have h2 : IsCoprime q r := by
          rw [show r = -p + q * (p / q + s) by linear_combination -hc]
          exact hpq.symm.neg_right.add_mul_left_right _
        rcases hs with rfl | rfl
        · rwa [hsq, one_mul, one_mul]
        · rw [hsq, neg_one_mul, neg_one_mul]
          exact h2.neg_neg
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
      have habs : |s * r| = r := by
        rcases hs with rfl | rfl <;> simp [abs_of_pos hr0]
      obtain ⟨l, b, hb0, hb, hbs⟩ := ih (s * r).natAbs
        (hN ▸ Int.natAbs_lt_iff_sq_lt.2 (sq_lt_sq.2 (habs.trans_lt hr1))) hqpos
        (fun h0 => by rw [h0] at habs; simp at habs; omega) hcop rfl
      rw [habs] at hb0
      have hb2 : 2 ≤ |b 0| := by
        by_contra hlt
        nlinarith [show |b 0| ≤ 1 by omega]
      refine ⟨l + 1, Fin.cons (p / q + s) b, ?_, fun i => ?_, ?_⟩
      · rw [Fin.cons_zero, ← abs_mul, hc, abs_of_pos (by omega)]
        omega
      · rw [Fin.cons_succ]
        refine Fin.cases hb2 (fun j => hb j) i
      · have h00 : chainState (Fin.cons (p / q + s) b : Fin (l + 2) → ℤ) 0 0 =
            (p / q + s) * chainState b 0 0 - chainState b 1 0 := by
          rw [chainState_zero_apply, Fin.cons_zero, Fin.tail_cons]
        have h10 : chainState (Fin.cons (p / q + s) b : Fin (l + 2) → ℤ) 1 0 =
            chainState b 0 0 := by
          rw [chainState_one_apply, Fin.tail_cons]
        rw [h00, h10]
        rcases hs with rfl | rfl <;> rcases hbs with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3, hsq]
        · exact Or.inl ⟨by linear_combination hc, by ring⟩
        · exact Or.inr ⟨by linear_combination -hc, by ring⟩
        · exact Or.inr ⟨by linear_combination -hc, by ring⟩
        · exact Or.inl ⟨by linear_combination hc, by ring⟩

end Matrix
