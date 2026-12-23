import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TwistDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares

/-!
# Half twists of sections with support

The sections of a half twist with support in a closed substack are the half twists of the sections
of the complex.

## Main definitions

* `FurtherNotions.WebsterWilliamson.supportSheaf U V j`: the cohomology sheaves with support outside
  `U`, on the open substack `V`.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_supportSheaf_sheafTwist_iso`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (U V : OpenPart S)

/-- The cohomology sheaf in degree `j` with support in the complement of `U`, on the open substack
`V`. -/
abbrev supportSheaf (j : ℤ) :
    Plus (Adic.ModuleSystem S F E) ⥤ Adic.ModuleSystem (Weil.openSubstack V) F E :=
  Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
    Adic.restriction F E V

/-- The cohomology sheaves of a half twist with support in a closed substack. -/
theorem nonempty_supportSheaf_sheafTwist_iso (r : SquareRoot E k) (d j : ℤ) :
    Nonempty ((Adic.sheafTwist S F r d).mapDerivedPlus ⋙ supportSheaf U V j ≅
      supportSheaf U V j ⋙ Adic.sheafTwist (Weil.openSubstack V) F r d) := by
  let α (U : OpenPart S) := (sheafTwistRestrictionIso (F := F) U r d).symm
  have : (kernelMap (α U)).Additive := { }
  let c : Adic.closedImage F E U ⋙ Adic.sheafTwist S F r d ≅
      kernelMap (α U) ⋙ Adic.closedImage F E U := Iso.refl _
  obtain ⟨e⟩ := nonempty_rightAdjoint_square c
  exact ⟨(compSquare e (compSquare ((kernelMap (α U)).mapDerivedPlusHomologyIso j).symm
    (compSquare c (α V)))).symm⟩

end FurtherNotions.WebsterWilliamson
