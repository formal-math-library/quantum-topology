/-
The folded homology of the middle of a triangle is at most that of the outer two together.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Gauge
import Canon.Lemmas.FloerTheory.InfinityTriangle.Triangular

/-!
# Towers in a surgery triangle over a field

Over a field, of any characteristic, let the signed counts of three graded complexes, two chain
maps over power series in `U` and a null homotopy of their composite be given.  If modulo `U`
they are triangular, the number of towers of the middle complex, which is the dimension of its
folded homology, is at most the sum of those of the outer two.  Ozsváth and Szabó use this for
`HF^∞` in *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10.

## Main results

* `FloerTheory.InfinityTriangle.finrank_folded_le_add`: the inequality.
-/

open FloerAnalysis.GradedTower Matrix Module
open scoped PowerSeries LaurentSeries

noncomputable section

namespace FloerTheory.InfinityTriangle

/-- The constant coefficient detects units. -/
theorem isLocalHom_constantCoeff {K : Type*} [Field K] :
    IsLocalHom (PowerSeries.constantCoeff (R := K)) :=
  ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩

variable {K : Type*} [Field K] {A B C : Type*}
  {cA : A → A → ℤ → K} {cB : B → B → ℤ → K} {cC : C → C → ℤ → K}
  {MA : A → ℤ} {MB : B → ℤ} {MC : C → ℤ}

/-- **The towers of the middle of a triangle are at most those of the outer two together**: the
folded homology, kernel over range, is subadditive. -/
theorem finrank_folded_le_add [Fintype A] [Fintype B] [Fintype C]
    (hA : IsGradedBy cA MA) (hB : IsGradedBy cB MB) (hC : IsGradedBy cC MC)
    (posA : ∀ x y n, n < 0 → cA x y n = 0) (posB : ∀ x y n, n < 0 → cB x y n = 0)
    (posC : ∀ x y n, n < 0 → cC x y n = 0)
    (sqA : ∀ v, foldedDifferential cA (foldedDifferential cA v) = 0)
    (sqB : ∀ v, foldedDifferential cB (foldedDifferential cB v) = 0)
    (f : A → B → ℤ → K) (g : B → C → ℤ → K) (h : A → C → ℤ → K)
    (hf : seriesMatrix cB * seriesMatrix f = seriesMatrix f * seriesMatrix cA)
    (hg : seriesMatrix cC * seriesMatrix g = seriesMatrix g * seriesMatrix cB)
    (hh : seriesMatrix g * seriesMatrix f =
      seriesMatrix cC * seriesMatrix h + seriesMatrix h * seriesMatrix cA)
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
  classical
  have := isLocalHom_constantCoeff (K := K)
  have hranks := rank_add_rank_le_of_triangular (PowerSeries.constantCoeff (R := K))
    (algebraMap K⟦X⟧ K⸨X⸩) e r (seriesMatrix_mul_self hA posA sqA)
    (seriesMatrix_mul_self hB posB sqB) hf hg hh (by simpa [seriesMatrix] using f_diag)
    (by simpa [seriesMatrix] using f_low) (by simpa [seriesMatrix] using g_diag)
    (by simpa [seriesMatrix] using g_low) (by simpa [seriesMatrix] using d_low)
    (by simpa [seriesMatrix] using h_low)
  rw [rank_seriesMatrix hA posA, rank_seriesMatrix hB posB, rank_seriesMatrix hC posC] at hranks
  have hdA := (foldedDifferential cA).finrank_range_add_finrank_ker
  have hdB := (foldedDifferential cB).finrank_range_add_finrank_ker
  have hdC := (foldedDifferential cC).finrank_range_add_finrank_ker
  rw [finrank_finsupp_self] at hdA hdB hdC
  have hcard : Fintype.card B = Fintype.card A + Fintype.card C := by
    rw [← Fintype.card_congr e, Fintype.card_sum]
  omega

end FloerTheory.InfinityTriangle
