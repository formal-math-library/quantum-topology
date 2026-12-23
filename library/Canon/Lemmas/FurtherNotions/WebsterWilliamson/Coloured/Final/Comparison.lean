import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Assembly
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.PieceLetters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Word
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ExactLetters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.PieceBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedBaseChange
import Canon.Soergel.Singular.Hochschild.ColouredClosure

/-!
# The second page for the closure of a coloured braid

The sheaf of the diagram of the closure of a coloured braid has the weight filtration of a perverse
sheaf, and the second page of its spectral sequence is the coloured triply graded homology of the
braid.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isPerverse_page_colouredClosure`
-/

open CategoryTheory Limits WebsterWilliamson QuotientStack Soergel.Singular
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- **Coloured homology is the invariant of Webster and Williamson**: the second page of every
perverse weight filtration of the sheaf of the closure of a coloured braid. -/
theorem exists_isPerverse_page_colouredClosure {n : ℕ} {μ : Fin n → ℕ}
    (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ) {k : Type} [Field k] [Fintype k]
    {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E k) :
    (∃ W : Adic.PureFiltration (Adic.diagramSheaf F (colouredClosure w h) r), W.IsPerverse) ∧
      ∀ W : Adic.PureFiltration (Adic.diagramSheaf F (colouredClosure w h) r), W.IsPerverse →
        ∀ j a l : ℤ, Nonempty (W.page 2 j a l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (-l) (j - a) (-a)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have (S : QuotientStack k) := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  obtain ⟨i, hi, e⟩ : ∃ i, μ = levelLabels i 0 ∧ colouredClosure w h = closedBraid w i :=
    ⟨_, rfl, rfl⟩
  subst hi
  rw [e]
  have hN : ClosedBaseChange (∑ r, levelLabels i 0 r) k F ℓ := closedBaseChange k F ℓ _
  have H (j b : ℤ) (ε : ℕ) (hε : ε ≤ 1) (hj : 2 * b + j = ε) :
      ∃ φ, ∃ u : Fin w.length → ℕ → ℤ_[ℓ]ˣ, IsLevelClasses (j := j) (b := b) c hN hε φ u :=
    (exists_isLevelClasses_adicPiece c hN hε hj).imp fun _ h ↦ ⟨_, h⟩
  obtain ⟨hf, hW, hp⟩ := exists_isPerverse_page_wordPiece r hasRankBases_adicPiece
    (fun t _ ↦ exists_isExactFamily_wordArrow (IntegerRing E) c hN t) H
  refine ⟨hW, fun W hW j a l ↦ ?_⟩
  obtain ⟨θ⟩ := hp W hW j a l
  obtain ⟨θ'⟩ := nonempty_homology_equiv_colouredHomology r hf h H j a l
  rw [colourTwist_levelLabels] at θ'
  exact ⟨θ.toLinearEquiv.trans θ'⟩

end FurtherNotions.WebsterWilliamson
