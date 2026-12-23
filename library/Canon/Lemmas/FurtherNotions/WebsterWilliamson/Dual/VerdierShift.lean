import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicExt
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The Verdier dual of a shift

## Main results

* `WebsterWilliamson.Adic.nonempty_shift_verdierDual_iso`
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
  (hx : IsSmooth x)

attribute [local instance] Functor.rightDerivedPlusCommShift

/-- The Verdier dual of a shift. -/
theorem nonempty_shift_verdierDual_iso {a b j : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ verdierDual F E hx j ≅ verdierDual F E hx b) :=
  (nonempty_shift_extSystem_iso h).map (compShiftIso (chartImage F E hx).rightDerivedFunctorPlus _)

end WebsterWilliamson.Adic
