import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack

/-!
# Degrees of the restrictions to a closed substack

The restriction `i^*` to a closed substack is exact, and the sections `i^!` with support are left
exact.

## Main results

* `WebsterWilliamson.Adic.isZero_homology_closedRestriction`
* `WebsterWilliamson.Adic.isZero_homology_closedSupport`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (U V : OpenPart S) {K : Plus (ModuleSystem S F E)} {j : ℤ}

/-- The restriction of a complex to a closed substack has cohomology only in the degrees of the
complex. -/
theorem isZero_homology_closedRestriction (h : IsZero ((Plus.homologyFunctor _ j).obj K)) :
    IsZero ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ closedImage F E U ⋙
      restriction F E V).obj K) :=
  (closedImage F E U ⋙ restriction F E V).map_isZero
    (((closedImage F E U).leftAdjoint.map_isZero h).of_iso
      (((closedImage F E U).leftAdjoint.mapDerivedPlusHomologyIso j).app K))

/-- The sections with support in a closed substack have cohomology only from the least degree of the
complex on. -/
theorem isZero_homology_closedSupport {m : ℤ} (hK : K.IsGE m) (hj : j < m) :
    IsZero ((closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙ closedImage F E U ⋙
      restriction F E V).obj K) :=
  have : ((closedSupport F E U).obj K).IsGE m := isGE_rightDerivedFunctorPlus _ hK
  (closedImage F E U ⋙ restriction F E V).map_isZero (Plus.isZero_homology_of_isGE _ m j hj)

end WebsterWilliamson.Adic
