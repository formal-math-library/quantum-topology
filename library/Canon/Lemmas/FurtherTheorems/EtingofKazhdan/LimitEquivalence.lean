/-
The quasiclassical limit over the power series ring is an equivalence.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingClassical
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingConstant
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingRecovery

/-!
# The quasiclassical limit over the power series ring is an equivalence

A quantisation of the universal co-Poisson Hopf monoid assigns a Lie bialgebra over `k⟦ħ⟧` to every
quantized universal enveloping algebra.  Every Lie bialgebra over `k⟦ħ⟧` arises from its enveloping
algebra, so this functor is an equivalence of categories.

## Main results

* `FurtherTheorems.EtingofKazhdan.Quantisation.isEquivalence_limitFunctor`: the equivalence.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped TensorProduct MonObj Polynomial

namespace FurtherTheorems.EtingofKazhdan.Quantisation

variable (Q : Quantisation.{max u v} ℚ) {k : Type u} [Field k] [CharZero k]

/-- Every Lie bialgebra over `k⟦ħ⟧` is the quasiclassical limit of a QUE algebra. -/
theorem essSurj_limitFunctor : (Q.limitFunctor k).EssSurj where
  mem_essImage a := by
    let e : (seriesObj (negFormal a)).carrier ≃ₗ[k] LimitLie a :=
      (ULift.moduleEquiv : ULift.{u} (LimitLie a) ≃ₗ[k] LimitLie a)
    have he : ∀ x y, e ((LieBialgObj.bracket (L := seriesObj (negFormal a))).series 0 (x ⊗ₜ y)) =
        ⁅e x, e y⁆ := fun x y => rfl
    obtain ⟨_, P, -, hpow⟩ := exists_enveloping (V := seriesObj (negFormal a)) e
    exact Q.exists_limitFunctor_iso a P (P.series_incl_zero hpow) (Enveloping.isClassical_maps hpow)
      (P.isEnveloping_maps he hpow)

/-- **The quasiclassical limit over the power series ring is an equivalence.** -/
theorem isEquivalence_limitFunctor : (Q.limitFunctor k).IsEquivalence where
  faithful := inferInstanceAs ((Q.queFunctor k ⋙ primitiveFunctor k).Faithful)
  full := inferInstanceAs ((Q.queFunctor k ⋙ primitiveFunctor k).Full)
  essSurj := Q.essSurj_limitFunctor

end FurtherTheorems.EtingofKazhdan.Quantisation
