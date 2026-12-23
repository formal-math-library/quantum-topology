import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.StatementNotions.WebsterWilliamson.Adic.Hypercohomology

/-!
# The exact sequences of hypercohomology

Distinguished triangles of complexes of `ℓ`-adic systems have exact sequences of hypercohomology
groups.
-/

open CategoryTheory WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (j : ℤ)

instance : (Adic.derivedPushforward S F E j).IsHomological :=
  letI := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  letI := (ObjectProperty.ι (Adic.IsModule ℓ) ⋙
    Weil.pushforward S F (IntegerRing E)).rightDerivedPlusCommShift
  haveI := (ObjectProperty.ι (Adic.IsModule ℓ) ⋙
    Weil.pushforward S F (IntegerRing E)).isTriangulated_rightDerivedFunctorPlus
  inferInstanceAs (_ ⋙ _ : _ ⥤ _).IsHomological

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The hypercohomology of a complex with a given lattice. -/
def hypercohomologyLatticeIso :
    Adic.ofLattice S F E ⋙ Adic.hypercohomology S F E j ≅ (Adic.constructibleComplex S F E).ι ⋙
      Adic.derivedPushforward S F E j ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _ :=
  ScalarExtension.extensionIso _ _

/-- Distinguished triangles have exact sequences of hypercohomology groups. -/
instance : (Adic.hypercohomology S F E j).IsHomological := by
  have := flat_algebraicClosure (E := E)
  have := isHomological_comp (Adic.derivedPushforward S F E j)
    (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) exact_map_extendRep
  have : (Adic.ofLattice S F E ⋙ Adic.hypercohomology S F E j).IsHomological :=
    .of_iso (hypercohomologyLatticeIso S F E j).symm
  exact ScalarExtension.isHomological_of_comp _

end FurtherNotions.WebsterWilliamson
