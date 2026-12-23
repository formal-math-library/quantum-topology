import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramPages
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# Weight filtrations of the sheaf of the closure of a braid word

The sheaf of the closure of a braid word with all labels one has the weight filtration of a perverse
sheaf. The second page of its chromatographic spectral sequence is the triply graded homology of the
braid.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isPerverse_diagramSheaf`
* `FurtherNotions.WebsterWilliamson.nonempty_page_diagramSheaf_equiv`
-/

open CategoryTheory Triangulated WebsterWilliamson Supplements.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k}

/-- The sheaf of the closure of a braid word has the weight filtration of a perverse sheaf. -/
theorem exists_isPerverse_diagramSheaf :
    ∃ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w 1) r), W.IsPerverse :=
  (exists_isFiltration_diagramSheaf w F r).elim fun W h ↦
    ⟨⟨W, h.1.some, h.2.1, h.2.2.2⟩,
      h.2.2.1.imp fun _ hd _ _ hij ↦ isPerverse_shift_quotient h.2.1 hd.2 hij⟩

/-- **The second page** of the chromatographic spectral sequence of the sheaf of the closure of a
braid word is the triply graded homology of the braid, if the weight filtration is that of a
perverse sheaf. -/
theorem nonempty_page_diagramSheaf_equiv
    {W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w 1) r)} (hW : W.IsPerverse)
    (j a l : ℤ) : Nonempty (W.page 2 j a l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
        (j + a - Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  have h : SpectralObject.IsFiltration Adic.IsPerverse Adic.IsPure
      (Adic.diagramSheaf F (closedBraid w 1) r) W.toSpectralObject :=
    ⟨⟨W.iso⟩, W.finite, hW.imp fun d hd ↦
      ⟨Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso W.iso) (hd _), fun _ ↦ hd _⟩,
      W.isPure⟩
  exact nonempty_page_equiv_of_isFiltration_diagramSheaf h j a l

end FurtherNotions.WebsterWilliamson
