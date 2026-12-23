/-
The triangle inequality from identities between counts of each multiplicity.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Subadditive
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Subadditivity from identities of counts

The product of two matrices over power series in `U` is the matrix of the convolution of the
counts.  So the identities that the Leibniz rule and associativity give for the counts of each
multiplicity bound the towers of the middle complex of a triangle.

## Main results

* `FloerTheory.InfinityTriangle.seriesMatrix_mul`: products are convolutions.
* `FloerTheory.InfinityTriangle.finrank_folded_le_add_of_convolve`: the inequality for counts.
-/

open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels Matrix Module

noncomputable section

namespace FloerTheory.InfinityTriangle

variable {K : Type*} [Field K]

/-- The product of matrices over power series is that of the convolution. -/
theorem seriesMatrix_mul {G G' G'' : Type*} [Fintype G'] (c : G → G' → ℤ → K)
    (d : G' → G'' → ℤ → K) :
    seriesMatrix d * seriesMatrix c = seriesMatrix (convolve c d) := by
  refine Matrix.ext fun z x => PowerSeries.ext fun n => ?_
  simp only [Matrix.mul_apply, seriesMatrix, Matrix.of_apply, map_sum, PowerSeries.coeff_mul,
    PowerSeries.coeff_mk, convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_bij' (fun i _ => (n : ℤ) - i) (fun k _ => ((n : ℤ) - k).toNat)
    (fun i hi => ?_) (fun k hk => ?_) (fun i hi => ?_) (fun k hk => ?_) fun i hi => ?_
  all_goals simp only [Finset.mem_range, Finset.mem_Icc] at *
  · omega
  · omega
  · omega
  · omega
  · rw [mul_comm, sub_sub_cancel, Nat.cast_sub (by omega)]

/-- **The towers of the middle of a triangle are at most those of the outer two together**, from
the identities of the counts: both maps commute with the differentials and their composite is
null homotopic, at every multiplicity. -/
theorem finrank_folded_le_add_of_convolve {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {cA : A → A → ℤ → K} {cB : B → B → ℤ → K} {cC : C → C → ℤ → K}
    {MA : A → ℤ} {MB : B → ℤ} {MC : C → ℤ}
    (hA : IsGradedBy cA MA) (hB : IsGradedBy cB MB) (hC : IsGradedBy cC MC)
    (posA : ∀ x y n, n < 0 → cA x y n = 0) (posB : ∀ x y n, n < 0 → cB x y n = 0)
    (posC : ∀ x y n, n < 0 → cC x y n = 0)
    (sqA : ∀ v, foldedDifferential cA (foldedDifferential cA v) = 0)
    (sqB : ∀ v, foldedDifferential cB (foldedDifferential cB v) = 0)
    (f : A → B → ℤ → K) (g : B → C → ℤ → K) (h : A → C → ℤ → K)
    (hf : ∀ x y n, 0 ≤ n → convolve f cB x y n = convolve cA f x y n)
    (hg : ∀ x y n, 0 ≤ n → convolve g cC x y n = convolve cB g x y n)
    (hh : ∀ x y n, 0 ≤ n → convolve f g x y n = convolve h cC x y n + convolve cA h x y n)
    (e : A ⊕ C ≃ B) (r : A ⊕ C → A ⊕ C → Prop) [IsStrictOrder (A ⊕ C) r]
    (f_diag : ∀ x, f x (e (Sum.inl x)) 0 ≠ 0)
    (f_low : ∀ x z, z ≠ x → f x (e (Sum.inl z)) 0 ≠ 0 → r (Sum.inl z) (Sum.inl x))
    (g_diag : ∀ y, g (e (Sum.inr y)) y 0 ≠ 0)
    (g_low : ∀ y z, z ≠ y → g (e (Sum.inr y)) z 0 ≠ 0 → r (Sum.inr z) (Sum.inr y))
    (d_low : ∀ y x, cB (e (Sum.inr y)) (e (Sum.inl x)) 0 ≠ 0 → r (Sum.inl x) (Sum.inr y))
    (h_low : ∀ x y, h x y 0 ≠ 0 → r (Sum.inr y) (Sum.inl x)) :
    finrank K (LinearMap.ker (foldedDifferential cB)) +
        finrank K (LinearMap.range (foldedDifferential cA)) +
          finrank K (LinearMap.range (foldedDifferential cC)) ≤
      finrank K (LinearMap.ker (foldedDifferential cA)) +
        finrank K (LinearMap.ker (foldedDifferential cC)) +
          finrank K (LinearMap.range (foldedDifferential cB)) := by
  refine finrank_folded_le_add hA hB hC posA posB posC sqA sqB f g h ?_ ?_ ?_ e r f_diag f_low
    g_diag g_low d_low h_low
  all_goals rw [seriesMatrix_mul, seriesMatrix_mul]
  · exact Matrix.ext fun z x => PowerSeries.ext fun n => by
      simpa [seriesMatrix] using hf x z n n.cast_nonneg
  · exact Matrix.ext fun z x => PowerSeries.ext fun n => by
      simpa [seriesMatrix] using hg x z n n.cast_nonneg
  · rw [seriesMatrix_mul]
    exact Matrix.ext fun z x => PowerSeries.ext fun n => by
      simpa [seriesMatrix] using hh x z n n.cast_nonneg

end FloerTheory.InfinityTriangle
