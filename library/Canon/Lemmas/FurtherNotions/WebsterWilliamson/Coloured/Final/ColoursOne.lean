import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Soergel.Singular.Hochschild.ColouredClosure
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# The comparison for colours one

If the second page of the weight filtrations for the closure of a coloured braid is coloured
homology, then for all colours one it is triply graded homology.

## Main results

* `FurtherNotions.WebsterWilliamson.colouredClosure_one`: the diagram for colours one.
* `FurtherNotions.WebsterWilliamson.forall_page_one_equiv`
-/

open Soergel Soergel.Singular WebsterWilliamson Braid.BraidGroup

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The letters of a word do not change equal colours. -/
theorem endColours_one : endColours w (fun _ ↦ 1) = fun _ ↦ 1 := by
  induction w with
  | nil => rfl
  | cons _ _ h => exact h

/-- With all colours one, the diagram of the closure of a coloured braid is that of the braid. -/
theorem colouredClosure_one : colouredClosure w endColours_one = uncolouredClosure w :=
  congrArg (closedBraid w) (funext (Quotient.ind fun e ↦ congrFun endColours_one e.2))

/-- **Colours one.** The second page is triply graded homology. -/
theorem forall_page_one_equiv {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]
    [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {r : SquareRoot E Fq}
    (H : (∃ W : Adic.PureFiltration (Adic.diagramSheaf F (colouredClosure w endColours_one) r),
      W.IsPerverse) ∧
        ∀ W : Adic.PureFiltration (Adic.diagramSheaf F (colouredClosure w endColours_one) r),
          W.IsPerverse → ∀ j k l : ℤ, Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
            colouredHomology (AlgebraicClosure ℚ_[ℓ]) (fun _ ↦ 1) w endColours_one
              (-l) (j - k) (-k))) :
    (∃ W : Adic.PureFiltration (Adic.diagramSheaf F (uncolouredClosure w) r), W.IsPerverse) ∧
      ∀ W : Adic.PureFiltration (Adic.diagramSheaf F (uncolouredClosure w) r), W.IsPerverse →
        ∀ j k l : ℤ, Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          tripleHomology (rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-k)
            (j + k - Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))) (-l)) := by
  rw [colouredClosure_one] at H
  refine ⟨H.1, fun W hW j k l ↦ ?_⟩
  obtain ⟨e⟩ := H.2 W hW j k l
  obtain ⟨e'⟩ := nonempty_colouredHomology_unit_equiv (AlgebraicClosure ℚ_[ℓ]) w endColours_one
    (-l) (j - k) (-k)
  rw [show j - k - 2 * -k = j + k by ring] at e'
  exact ⟨e.trans e'⟩

end FurtherNotions.WebsterWilliamson
