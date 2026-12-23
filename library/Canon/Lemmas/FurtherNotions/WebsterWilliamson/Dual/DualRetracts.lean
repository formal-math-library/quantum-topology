import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicExt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Summands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LatticeWeights
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The weights of the Verdier dual do not depend on the lattice

Let a complex with coefficients in the algebraic closure be a direct summand of another one. The
Verdier duals of lattices of the two complexes have the same weights.

## Main results

* `WebsterWilliamson.Adic.hasPointwiseWeights_verdierDual_of_retract`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} {hx : IsSmooth x}
  {j : ℤ} {U : Set ℤ}

/-- The weights of the Verdier dual on a chart pass to lattices of direct summands. -/
theorem hasPointwiseWeights_verdierDual_of_retract
    {L X : (constructibleComplex S F E).FullSubcategory}
    (r : Retract ((ofLattice S F E).obj L) ((ofLattice S F E).obj X))
    (h : HasPointwiseWeights ((verdierDual F E hx j).obj (op X.obj)) U) (hU : U.Nonempty) :
    HasPointwiseWeights ((verdierDual F E hx j).obj (op L.obj)) U := by
  let G := (constructibleComplex S F E).ι ⋙ (chartImage F E hx).rightDerivedFunctorPlus ⋙
    ((extSystem (affineStack k B) F E j).flip.obj ((Plus.singleFunctor _ 0).obj
      (constantSheaf (affineStack k B) F E))).rightOp
  have h' : IsSummandUpTo ℓ (G.obj L).unop (G.obj X).unop := fun N hN ↦
    (ScalarExtension.isSummandUpTo_of_retract r).map G (N.comap (unopHom _ _))
      fun f g ↦ hN g.unop f.unop
  exact .of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero h' h hU

end WebsterWilliamson.Adic
