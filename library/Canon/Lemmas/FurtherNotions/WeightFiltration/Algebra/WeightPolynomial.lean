/-
The weight polynomial as a finite sum.
-/
import Canon.Algebra.Module.GradedModule.WeightPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The weight polynomial as a finite sum

The weight polynomial of filtered spaces of finite dimension, almost all of them zero, is a finite
sum.

## Main results

* `FurtherNotions.WeightFiltration.exists_weightPolynomial_eq`
-/

open Module Finset

namespace FurtherNotions.WeightFiltration

universe u v

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- The dimension of a factor of a filtration. -/
theorem finrank_gr (F : IncreasingFiltration K A) (k : ℕ) :
    (finrank K (F.gr k) : ℤ) = finrank K (F k) - finrank K (F.below k) := by
  have h1 : F.below k ≤ F k := by
    cases k with
    | zero => exact bot_le
    | succ k => exact F.monotone k.le_succ
  rw [← (Submodule.comapSubtypeEquivOfLe h1).finrank_eq, eq_sub_iff_add_eq]
  exact_mod_cast Submodule.finrank_quotient_add_finrank _

/-- Only finitely many factors of a filtration do not vanish. -/
theorem exists_finrank_gr_eq_zero (F : IncreasingFiltration K A) :
    ∃ M, ∀ k, M ≤ k → finrank K (F.gr k) = 0 := by
  obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian K A)
    ⟨F, F.monotone⟩
  refine ⟨M + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hk)
  have h : F (k + 1) = F.below (k + 1) :=
    (hM _ (Nat.le_of_succ_le hk)).symm.trans (hM k (Nat.le_of_succ_le_succ hk))
  have h1 := finrank_gr F (k + 1)
  rwa [congrArg (fun S : Submodule K A => (finrank K S : ℤ)) h, sub_self, Nat.cast_eq_zero] at h1

/-- The weight polynomial as a finite sum. -/
theorem exists_weightPolynomial_eq {V : ℕ → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (F : ∀ i, IncreasingFiltration K (V i)) {N : ℕ}
    (hN : ∀ i, N ≤ i → finrank K (V i) = 0) : ∃ M₀, ∀ M, M₀ ≤ M →
      IncreasingFiltration.weightPolynomial F = ∑ k ∈ range M,
        ((-1) ^ k * ∑ i ∈ range N, (-1) ^ i * (finrank K ((F i).gr k) : ℤ)) •
          LaurentPolynomial.T (k : ℤ) := by
  choose M hM using fun i => exists_finrank_gr_eq_zero (F i)
  refine ⟨(range N).sup M, fun M' hM' => ?_⟩
  rw [IncreasingFiltration.weightPolynomial, finsum_eq_finsetSum_of_support_subset
    (s := range N ×ˢ range M') _ ?_, sum_product_right]
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← pow_add, add_comm k, Int.coe_negOnePow_natCast]
  · rintro ⟨i, k⟩ h
    by_contra h'
    refine h ?_
    suffices h0 : finrank K ((F i).gr k) = 0 by simp [h0]
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, not_and_or, not_lt] at h'
    rcases lt_or_ge i N with hi | hi
    · exact hM i k ((le_sup (f := M) (mem_range.2 hi)).trans
        (hM'.trans (h'.resolve_left hi.not_ge)))
    · have := hN i hi
      have := finrank_gr (F i) k
      have h1 := (F i k).finrank_le
      have h2 := ((F i).below k).finrank_le
      omega

/-- The weight polynomial is additive when the dimensions of the steps of the filtrations are. -/
theorem weightPolynomial_eq_add {V V₁ V₂ : ℕ → Type v} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] [∀ i, AddCommGroup (V₁ i)]
    [∀ i, Module K (V₁ i)] [∀ i, FiniteDimensional K (V₁ i)] [∀ i, AddCommGroup (V₂ i)]
    [∀ i, Module K (V₂ i)] [∀ i, FiniteDimensional K (V₂ i)]
    {F : ∀ i, IncreasingFiltration K (V i)} {F₁ : ∀ i, IncreasingFiltration K (V₁ i)}
    {F₂ : ∀ i, IncreasingFiltration K (V₂ i)} {N : ℕ} (h₁ : ∀ i, N ≤ i → finrank K (V₁ i) = 0)
    (h₂ : ∀ i, N ≤ i → finrank K (V₂ i) = 0) (h : ∀ i, N ≤ i → finrank K (V i) = 0)
    (hF : ∀ i k, finrank K (F i k) = finrank K (F₁ i k) + finrank K (F₂ i k)) :
    IncreasingFiltration.weightPolynomial F =
      IncreasingFiltration.weightPolynomial F₁ + IncreasingFiltration.weightPolynomial F₂ := by
  obtain ⟨M, hM⟩ := exists_weightPolynomial_eq F h
  obtain ⟨M₁, hM₁⟩ := exists_weightPolynomial_eq F₁ h₁
  obtain ⟨M₂, hM₂⟩ := exists_weightPolynomial_eq F₂ h₂
  have hgr i k : (finrank K ((F i).gr k) : ℤ) =
      finrank K ((F₁ i).gr k) + finrank K ((F₂ i).gr k) := by
    have hb : finrank K ((F i).below k) =
        finrank K ((F₁ i).below k) + finrank K ((F₂ i).below k) := by
      cases k with
      | zero =>
        exact (finrank_bot K (V i)).trans
          (congrArg₂ (· + ·) (finrank_bot K (V₁ i)) (finrank_bot K (V₂ i))).symm
      | succ k => exact hF i k
    rw [finrank_gr, finrank_gr, finrank_gr, hF, hb]
    push_cast
    ring
  rw [hM (M + M₁ + M₂) (by omega), hM₁ (M + M₁ + M₂) (by omega), hM₂ (M + M₁ + M₂) (by omega),
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [hgr, mul_add, sum_add_distrib, add_smul]

end FurtherNotions.WeightFiltration
