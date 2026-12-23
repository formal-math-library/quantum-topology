import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Systems
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse

/-!
# Complexes with pure sections with support

## Main definition

* `FurtherNotions.WebsterWilliamson.HasPureSupport S F E v`: on an open part of every irreducible closed
  substack, the cohomology sheaves of the sections with support in it are pure.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The cohomology sheaf in degree `j` of the sections of a complex with support outside `U`, on the
open part `V`. -/
abbrev supportCohomology (U V : OpenPart S) (j : ℤ) :
    Plus (WeilSystem S F (IntegerRing E)) ⥤ WeilSystem S F (IntegerRing E) :=
  (supportPart F _ U).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ j ⋙ extendedPart F _ V

/-- The uniform Weil sheaves with nearly adic stalks of weight `a`. -/
def pureSystem (a : ℤ) : ObjectProperty (WeilSystem S F (IntegerRing E)) :=
  fun W ↦ uniformSystem S F _ W ∧ HasStalkWeights W {a} ∧
    ∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W)

variable (S F E) in
/-- On an open part of every irreducible closed substack, the sections of a complex with support in
it have uniform cohomology sheaves, with stalks of weight `v + j` in degree `j`. -/
def HasPureSupport (v : ℤ) : ObjectProperty (Plus (WeilSystem S F (IntegerRing E))) := fun L ↦
  ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧
    (∀ j, pureSystem (v + j) ((supportCohomology U V j).obj L)) ∧
      ∃ b, ∀ j > b, IsZero ((supportCohomology U V j).obj L)

end FurtherNotions.WebsterWilliamson
