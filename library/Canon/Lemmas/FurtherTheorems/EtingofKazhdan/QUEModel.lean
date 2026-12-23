/-
QUE algebras as deformed Hopf monoids.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Comparison
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEHopf
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesComplete

/-!
# QUE algebras as deformed Hopf monoids

The Hopf monoid of a quantized universal enveloping algebra is cocommutative modulo `ħ` and its
antipode is invertible, so it is a model of the universal deformed Hopf monoid.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.queModel`: the model.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open scoped TensorProduct Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] (A : QUEAlgebra k g)

/-- The antipode of an enveloping algebra is an involution. -/
theorem antipode_involutive : Function.Involutive (HopfAlgebra.antipode k :
    UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) := by
  have hι : ∀ x : g, HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x) =
      -UniversalEnvelopingAlgebra.ι k x := fun x => by
    change UniversalEnvelopingAlgebra.antipode k g _ = _
    simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]
  let T : UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g :=
    AlgHom.ofLinearMap (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)
      (by simp) (fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib])
  have hT : T = AlgHom.id k _ := UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x => by
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x)) =
      UniversalEnvelopingAlgebra.ι k x
    rw [hι, map_neg, hι, neg_neg]
  exact fun a => congr($hT a)

/-- The antipode of a QUE algebra is invertible. -/
theorem isIso_queAntipode : IsIso (queAntipode A) :=
  SeriesModule.isIso_of_bijective _ <| by
    change Function.Bijective (A.antipode 0)
    rw [StandardForms.LieQuantization.antipode_zero]
    exact antipode_involutive.bijective

/-- The difference of the opposite comultiplication of a QUE algebra and its comultiplication,
divided by `ħ`. -/
def queDefect : envObj k g ⟶ envObj k g ⊗ envObj k g :=
  ⟨fun n => (TensorProduct.comm k _ _).toLinearMap ∘ₗ A.comul (n + 1) - A.comul (n + 1)⟩

variable {k₀ : Type} [CommRing k₀] [Algebra k₀ k]

/-- The comultiplication of a QUE algebra is cocommutative modulo `ħ`. -/
theorem smul_queDefect : (Polynomial.X : k₀[X]) • queDefect A =
    queComul A ≫ (β_ (envObj k g) (envObj k g)).hom - queComul A := by
  refine SeriesModule.hom_ext (funext fun n => ?_)
  have h := series_X_pow_smul (k₀ := k₀) 1 n (queDefect A)
  rw [pow_one] at h
  rw [h, SeriesModule.series_sub, SeriesModule.series_comp]
  change _ = FormalHom.comp (FormalHom.const (TensorProduct.comm k _ _).toLinearMap) A.comul n -
    A.comul n
  rw [FormalHom.const_comp]
  cases n with
  | zero =>
    rw [if_neg (by omega)]
    exact LinearMap.ext fun a =>
      (sub_eq_zero.2 (StandardForms.LieQuantization.comm_comul_zero A a)).symm
  | succ n => rfl

variable (k₀) in
/-- The model of the universal deformed Hopf monoid that belongs to a QUE algebra. -/
def queModel : Model.{max u v} (Polynomial.X : k₀[X]) :=
  letI := queHopfObj A
  { C := SeriesModule.{u, v} k
    eq_zero_of_smul := eq_zero_of_polynomial_X_smul
    B := envObj k g
    isIso_antipode := isIso_queAntipode A
    d := queDefect A
    smul_d := smul_queDefect A }

end FurtherTheorems.EtingofKazhdan
