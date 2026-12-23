/-
The motivic series of a quiver counts representations over finite fields.
-/
import Canon.Lemmas.KnotsQuivers.NormalForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The motivic series counts representations

A representation of a quiver over a finite field `F` with `N` elements, of dimension vector `d`, is
a matrix for each arrow.  There are `N ^ (d · C · d)` of them, and the group `∏ GL (d i) F` acts on
them by changes of bases.  The quotient of the two orders is the sum of `1 / |Aut V|` over the
isomorphism classes of representations `V`; up to a power of `-q` it is the coefficient of the
motivic series at `q ^ 2 = N`.

## Main results

* `KnotsQuivers.eval_coeff_motivicSeries`.
-/

noncomputable section

namespace KnotsQuivers

/-- The value of a quotient of polynomials where the denominator does not vanish. -/
theorem eval_div {s : ℝ} {P Q : Polynomial ℚ} (hQ : Polynomial.aeval s Q ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) s
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) =
      Polynomial.aeval s P / Polynomial.aeval s Q := by
  have hQ0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ≠ 0 := fun h => hQ (by
    rw [(FaithfulSMul.algebraMap_eq_zero_iff _ _).1 h, map_zero])
  have h1 : Polynomial.eval₂ (algebraMap ℚ ℝ) s (RatFunc.denom
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q)) ≠ 0 :=
    fun h => hQ (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ s
      (RatFunc.denom_div_dvd P Q) h)
  rw [eq_div_iff hQ, Polynomial.aeval_def, Polynomial.aeval_def]
  have h2 := RatFunc.eval_mul (f := algebraMap ℚ ℝ) (a := s) h1
    (y := algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) (by simp [RatFunc.denom_algebraMap])
  rw [div_mul_cancel₀ _ hQ0, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at h2
  exact h2.symm

/-- The order of the general linear group over a finite field, over `q`-Pochhammer symbols. -/
theorem card_GL_mul (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (GL (Fin n) F) : ℝ) * √(Nat.card F) ^ n =
      (-√(Nat.card F)) ^ (n ^ 2) * qPochhammerSelf (Nat.card F : ℝ) n := by
  have hs : √(Nat.card F : ℝ) ^ 2 = Nat.card F := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [Matrix.card_GL_field, Fin.prod_univ_eq_prod_range
    (fun i => Fintype.card F ^ n - Fintype.card F ^ i) n, ← Nat.card_eq_fintype_card,
    qPochhammerSelf, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel,
    ← Finset.prod_range_reflect (fun k => 1 - (Nat.card F : ℝ) ^ (1 + k))]
  generalize √(Nat.card F : ℝ) = s at hs ⊢
  have h1 : (((∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) : ℕ)) : ℝ) =
      ∏ i ∈ Finset.range n, -s ^ (2 * i) * (1 - (Nat.card F : ℝ) ^ (1 + (n - 1 - i))) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos hi'.le), pow_mul, hs, Nat.cast_pow,
      Nat.cast_pow, show n = i + (1 + (n - 1 - i)) by omega, pow_add]
    rw [show i + (1 + (n - 1 - i)) = n by omega]
    ring
  rw [h1, Finset.prod_mul_distrib, mul_right_comm]
  congr 1
  rw [Finset.prod_neg, Finset.card_range, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    mul_assoc, ← pow_add, mul_comm 2, Finset.sum_range_id_mul_two, neg_pow s]
  congr 1
  · rcases n.even_or_odd with h | h
    · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
    · rw [h.neg_one_pow, h.pow.neg_one_pow]
  · cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel, ← Nat.mul_succ, pow_two (n + 1)]

/-- **The motivic series counts representations.**  Over a finite field `F`, at `q² = |F|`, the
coefficient at `d` is the number of representations of the quiver on the spaces `F ^ d i`, over the
number of changes of bases of these spaces, up to the factor `(-q) ^ ⟨d, d⟩`. -/
theorem eval_coeff_motivicSeries {σ : Type*} [Fintype σ] (C : Matrix σ σ ℕ) (d : σ →₀ ℕ)
    (F : Type*) [Field F] [Fintype F] :
    RatFunc.eval (algebraMap ℚ ℝ) √(Nat.card F)
        (MvPowerSeries.coeff d (motivicSeries (C.map (↑)))) =
      (-√(Nat.card F)) ^ eulerForm (C.map (↑)) d *
        (Nat.card (∀ i j, Fin (C i j) → Matrix (Fin (d j)) (Fin (d i)) F) /
          Nat.card (∀ i, GL (Fin (d i)) F)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ∑ i, ∑ j, d i * d j * C i j := ⟨_, rfl⟩
  have hq : quadraticForm (C.map (↑)) d = m := by
    rw [hm, quadraticForm, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply]
    ring
  have hR : Nat.card (∀ i j, Fin (C i j) → Matrix (Fin (d j)) (Fin (d i)) F) = Nat.card F ^ m := by
    simp [Nat.card_pi, hm, Finset.prod_pow_eq_pow_sum, ← pow_mul, Matrix]
  have hs : √(Nat.card F : ℝ) ^ 2 = Nat.card F := Real.sq_sqrt (Nat.cast_nonneg _)
  have hG := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => card_GL_mul F (d i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum] at hG
  have hPQ : MvPowerSeries.coeff d (motivicSeries (C.map (↑))) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) ((-Polynomial.X) ^ m * Polynomial.X ^ ∑ i, d i) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ i, qPochhammerSelf (Polynomial.X ^ 2) (d i)) := by
    rw [coeff_motivicSeries, hq]
    simp [qPochhammerSelf, div_mul_eq_mul_div]
  have hQ : Polynomial.aeval √(Nat.card F : ℝ) (∏ i, qPochhammerSelf (Polynomial.X ^ 2) (d i) :
      Polynomial ℚ) = ∏ i, qPochhammerSelf (Nat.card F : ℝ) (d i) := by
    simp [qPochhammerSelf]
  have hs0 : √(Nat.card F : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 Nat.card_pos)).ne'
  have hG0 : ∏ i, (Nat.card (GL (Fin (d i)) F) : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hΦ := right_ne_zero_of_mul (hG ▸ mul_ne_zero hG0 (pow_ne_zero _ hs0))
  rw [hPQ, eval_div (hQ ▸ hΦ), hQ, hR, Nat.card_pi, eulerForm, hq]
  have hs1 : -√(Nat.card F : ℝ) ≠ 0 := neg_ne_zero.2 hs0
  have hN : ((Nat.card F ^ m : ℕ) : ℝ) = (-√(Nat.card F : ℝ)) ^ m * (-√(Nat.card F : ℝ)) ^ m := by
    rw [← mul_pow, neg_mul_neg, ← pow_two, hs, Nat.cast_pow]
  have he : (∑ i, (d i : ℤ) ^ 2) = ((∑ i, d i ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [hN, he, zpow_sub₀ hs1, zpow_natCast, zpow_natCast, Nat.cast_prod, map_mul, map_pow, map_pow,
    map_neg, Polynomial.aeval_X, ← mul_div_assoc, div_mul_eq_mul_div,
    ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero m hs1), div_eq_div_iff hΦ hG0, mul_assoc,
    mul_comm (_ ^ ∑ i, d i), hG]
  ring

end KnotsQuivers
