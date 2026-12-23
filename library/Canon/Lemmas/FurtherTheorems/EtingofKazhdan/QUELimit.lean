/-
Quasiclassical limits over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Inverse
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveLimit
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEFunctor

/-!
# Quasiclassical limits over the power series ring

A quantisation of the universal co-Poisson Hopf monoid assigns to a QUE algebra over `k` the Lie
bialgebra of primitive elements of its co-Poisson Hopf monoid.  This is a Lie bialgebra over `k⟦ħ⟧`
that reduces to the quasiclassical limit modulo `ħ`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Quantisation.limitFunctor`: the functor.

## Main results

* `FurtherTheorems.EtingofKazhdan.Quantisation.exists_quantization`: if it is an equivalence, its
  inverse quantises all Lie bialgebras over `k⟦ħ⟧`.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped TensorProduct Polynomial

namespace FurtherTheorems.EtingofKazhdan.Quantisation

variable (Q : Quantisation.{max u v} ℚ) (k : Type u) [Field k] [CharZero k]

/-- The functor that assigns to a QUE algebra a Lie bialgebra over `k⟦ħ⟧`. -/
def limitFunctor : QUEAlgCat.{u, v} k ⥤ FormalLieBialgCat.{u, v} k :=
  Q.queFunctor k ⋙ primitiveFunctor k

variable {k}

/-- The co-Poisson bracket of a QUE algebra modulo `ħ`. -/
theorem cobracket_queFunctor (A : QUEAlgCat.{u, v} k) (x : A.lie) :
    (CoPoissonObj.cobracket (B := envObj k ((Q.queFunctor k).obj A).lie)).series 0
      (UniversalEnvelopingAlgebra.ι k x) = A.str.cobracket x := by
  have h := LinearMap.congr_fun (Q.series_zero_classicalMaps A.str .cobracket)
    (UniversalEnvelopingAlgebra.ι k x)
  refine (congrArg Neg.neg h).trans (neg_sub _ _)

/-- **The inverse of the functor quantises all Lie bialgebras over `k⟦ħ⟧`.** -/
theorem exists_quantization [(Q.limitFunctor k).IsEquivalence] :
    ∃ Q : FormalLieBialgCat.{u, v} k ⥤ QUEAlgCat.{u, v} k,
      IsQuantizationFunctor (𝟭 (FormalLieBialgCat.{u, v} k)) Q ∧ Q.IsEquivalence ∧
        ∀ A : QUEAlgCat.{u, v} k, ∃ a : FormalLieBialgCat.{u, v} k, Nonempty (Q.obj a ≅ A) :=
  exists_quantization_of_isEquivalence (Q.limitFunctor k)
    (fun A => ((Q.queFunctor k).obj A).lieEquiv)
    (fun A => ((Q.queFunctor k).obj A).lieEquiv_lie)
    (fun A => LinearMap.ext fun x =>
      ((Q.cobracket_queFunctor A x).symm.trans
        (((Q.queFunctor k).obj A).cobracket_lieEquiv x).symm))
    (fun F x => CoPoissonEnv.map_zero ((Q.queFunctor k).map F) x)

end FurtherTheorems.EtingofKazhdan.Quantisation
