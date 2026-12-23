/-
First lemmas: splitting by the `Spin^c` classes.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap

/-!
# Splitting by the `Spin^c` classes: first lemmas
-/

noncomputable section

open scoped Manifold ContDiff DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

open HeegaardFloer

section Levels

variable {R : Type*} [CommRing R] {G ι : Type*} [Fintype ι] [DecidableEq ι] {L : Set ℤ}
  {c : G → G → ℤ → R} {S : ι → Set G}

/-- A bijection of generators that carries the counts carries the homology of the levels. -/
theorem nonempty_levelHomology_equiv {G' : Type*} (E : G ≃ G') {c' : G' → G' → ℤ → R} (L : Set ℤ)
    (h : ∀ x y n, c' (E x) (E y) n = c x y n) :
    Nonempty (levelHomology c L ≃ₗ[R[X]] levelHomology c' L) := by
  let F : G × L ≃ G' × L := E.prodCongr (Equiv.refl _)
  refine FloerAnalysis.nonempty_polynomialHomology_equiv (Finsupp.domLCongr F) (fun v => ?_)
    fun v => ?_
  all_goals induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r => ?_
  all_goals obtain ⟨x, k⟩ := p
  · simp only [lowerLevel, Finsupp.linearCombination_single, map_smul, Finsupp.domLCongr_single]
    congr 1
    by_cases hk : (k : ℤ) - 1 ∈ L
    · rw [dif_pos hk, dif_pos (show ((F (x, k)).2 : ℤ) - 1 ∈ L from hk)]
      simp [F]
    · rw [dif_neg hk, dif_neg (show ((F (x, k)).2 : ℤ) - 1 ∉ L from hk), map_zero]
  · simp only [levelDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.domLCongr_single]
    congr 1
    refine ((Finsupp.domLCongr F (R := R) (M := R)).toAddEquiv.map_finsum _).trans ?_
    rw [← finsum_comp_equiv F]
    simp [F, h]

end Levels

end KnotFloer.SurgeryFormula
