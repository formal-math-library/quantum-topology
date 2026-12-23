import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingCells
import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingExtensions

/-!
# The sheaf of a labelled diagram is a constructible complex

The constant sheaf on the big Bruhat cells of the crossings of a labelled diagram has constructible
extensions. So the definition of the sheaf of the diagram always takes its first case.

## Main results

* `FurtherNotions.WebsterWilliamson.constructibleComplex_crossingCells`
* `FurtherNotions.WebsterWilliamson.exists_diagramSheaf_eq_twistShift`
-/

open CategoryTheory WebsterWilliamson QuotientStack Supplements.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {D : LabelledDiagram} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The extension of the constant sheaf from the big Bruhat cells of some crossings is
constructible. -/
theorem constructibleComplex_crossingCells (s : Set D.Crossing) (U : OpenPart (diagramStack D k)) :
    Adic.constructibleComplex _ F E (Adic.openExtension F E (crossingCells D k s) U) :=
  constructibleComplex_openExtension (fun _ _ _ _ ↦ mem_crossingCells_iff) F E

/-- The sheaf of a labelled diagram is a twist of a shift of the extension of the constant sheaf,
for every diagram. -/
theorem exists_diagramSheaf_eq_twistShift (r : SquareRoot E k) :
    ∃ h : Adic.constructibleComplex _ F E (Adic.openExtension F E
      (crossingCells D k {c | D.IsPositive c}) (crossingCells D k {c | ¬ D.IsPositive c})),
    Adic.diagramSheaf F D r = (Adic.twistShift _ F r (∑ᶠ c, D.label (D.ending (.inr (c, 0))) *
      D.label (D.ending (.inr (c, 1))) : ℕ)).obj ((Adic.ofLattice _ F E).obj ⟨_, h⟩) :=
  have h := constructibleComplex_crossingCells (F := F) (E := E) {c | D.IsPositive c}
    (crossingCells D k {c | ¬ D.IsPositive c})
  ⟨h, dif_pos h⟩

end FurtherNotions.WebsterWilliamson
