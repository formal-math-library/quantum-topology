/-
The holonomy of piecewise smooth loops of configurations as a series of iterated integrals.
-/
import Canon.Lemmas.KZ.LoopCompletion
import Canon.Lemmas.KZ.HolonomyFormula.Series

/-!
# The holonomy of piecewise smooth loops

Every class of loops of configurations has a representative that is smooth on the pieces of a
subdivision, and on such a loop the term of degree `k` of the holonomy is the sum over the words
of `k` pairs `i < j` of the iterated integral of `(2πi)⁻¹ d log (z i - z j)` times the product of
the chords.

## Main results

* `KZ.component_loopHolonomy_eq_sum`, `KZ.exists_piecewise_smooth_representative`.
-/

open Set ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open scoped unitInterval ContDiff

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- **The formula for the holonomy of a piecewise smooth loop.** -/
theorem component_loopHolonomy_eq_sum (γ : Path x x) {τ : ℕ → ℝ} (hτ : Monotone τ) {N : ℕ}
    (h0 : τ 0 = 0) (h1 : τ N = 1)
    (h : ∀ i < N, ContDiffOn ℝ 1 (pathPoints γ) (Icc (τ i) (τ (i + 1)))) (k : ℕ) :
    component (HorizontalAlgebra.gradedPart ℂ n) k (loopHolonomy x (MulOpposite.op
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      ∑ w : Fin k → IncreasingPair n,
        FlatTransport.wordInt increasingPairForm (pathPoints γ) 0 k w 1 •
          (List.ofFn fun i => chordFamily ℂ n (w i).1.1 (w i).1.2).prod := by
  have hc : FlatTransport.IsCurve (pathPoints γ) 0 1 := by
    have := FlatTransport.isCurve_of_contDiffOn_pieces hτ (N := N)
      (continuous_pathPoints γ).continuousOn h
    rwa [h0, h1] at this
  refine coeff_pathTransport_eq_sum (isAlgFlat_chordFamily n) (fun i => dif_pos rfl)
    (fun i j => ?_) γ hc k
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [chordFamily_of_ne ℂ n hij, chordFamily_of_ne ℂ n hij.symm]
    exact HorizontalAlgebra.chord_comm ℂ i j hij

/-- **Representatives.** Every class of loops has a representative smooth on the pieces of a
uniform subdivision. -/
theorem exists_piecewise_smooth_representative (g : LoopGroup x) :
    ∃ (δ : Path x x) (N : ℕ), 0 < N ∧
      g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∧
      ∀ i < N, ContDiffOn ℝ ∞ (pathPoints δ) (Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨δ, N, hN, hhom, h⟩ := exists_piecewise_affine_homotopic γ
    refine ⟨δ, N, hN, congrArg MulOpposite.op
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hhom)), fun i hi => ?_⟩
    exact ((by simp only [AffineMap.lineMap_apply_module]; fun_prop :
      ContDiff ℝ ∞ fun t : ℝ => AffineMap.lineMap (pathPoints δ ((i : ℝ) / N))
        (pathPoints δ ((i + 1 : ℕ) / N)) ((N : ℝ) * t - i))).contDiffOn.congr (h i hi)

end KZ

end
