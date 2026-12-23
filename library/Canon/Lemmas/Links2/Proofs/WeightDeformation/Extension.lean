/-
The deformation of a module over the Lie algebra, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.SeriesModule.BaseChange
import Canon.Lemmas.Links2.Proofs.WeightDeformation.Action
import Canon.Other.Proofs.Lemmas.Algebra.Adic.SeriesEnd
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSpace

/-!
# The deformation of a module over the Lie algebra

The proofs extend a module of finite dimension to formal power series before they deform it.

## Main statements

* `Published2.Links.WeightDeformation.conj_classicalAction`: a series over the enveloping algebra
  acts on the extension coefficient by coefficient.
* `Published2.Links.WeightDeformation.formalDeformation_eq`: the deformation of a module in the
  proofs is the official one.
-/

noncomputable section

open CategoryTheory PowerSeries Canon.FormalQuantumGroup
open Canon (WeightRepresentation adicEval)
open Canon.WeightRepresentation (serreAction)
open FormalHom (Series)
open Hadic (FormalSeries TopologicallyFreeModule)
open QuantumGroup (CartanDatum UhB)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.WeightDeformation

attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower FormalUh.isAdicComplete_of_free

variable {I : Type} [DecidableEq I] {C : CartanDatum I}

section Classical

variable (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ))

/-- A series over the enveloping algebra acts on the extension coefficient by coefficient. -/
theorem conj_classicalAction
    (x : FormalSeries (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ))) :
    (SeriesModule.baseChangeEquiv ℂ U.space).conjAlgEquiv ℂ⟦X⟧
        (classicalAction (U.baseChangeOne ℂ⟦X⟧) x) =
      Series.endAlgEquiv
        (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ (serreAction U)) x) := by
  refine Eq.trans ?_ (SeriesModule.conj_seriesEnd _)
  refine congrArg ((SeriesModule.baseChangeEquiv ℂ U.space).conjAlgEquiv ℂ⟦X⟧) ?_
  refine (Canon.adicEval_eq_conj_seriesEnd (U.baseChangeOne ℂ⟦X⟧).envelopingAction
    (UniversalEnvelopingAlgebra.lift ℂ (serreAction U)) (.refl _ _) (fun a => ?_) _).trans ?_
  · refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul f v => exact WeightRepresentation.envelopingAction_baseChangeOne U a f v
    | add y z hy hz =>
      exact ((map_add _ y z).trans (congrArg₂ (· + ·) hy hz)).trans (map_add _ y z).symm
  · rfl

/-- The extension of a representation of the enveloping algebra as an official module. -/
theorem ofAction_classicalAction :
    SeriesModule.ofAction (SeriesModule.baseChangeEquiv ℂ U.space)
        (classicalAction (U.baseChangeOne ℂ⟦X⟧)) =
      ⟨U.space, FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ (serreAction U))⟩ :=
  congrArg (TopologicallyFreeModule.mk U.space) <| AlgHom.ext fun x =>
    Series.endAlgEquiv.symm_apply_eq.2 (conj_classicalAction U x)

end Classical

section Deform

variable {d : I → ℂˣ} {t : ℂ⟦X⟧} (ht : ∀ i, C.d i • t = PowerSeries.C (half d i)) {q' : ℂ⟦X⟧ˣ}
  (hq : ∀ i, q' ^ C.toOther.d i = q d i) (τ : EnvelopingTrivialisation C.toOther d)
  (hD : C.toOther.IsFiniteType)

/-- **The deformation of a module over the Lie algebra** in the proofs
(`Canon.WeightRepresentation.formalDeformation`) is the official one
(`Published2.DrinfeldDeformation.formalDeformation`), for every module of finite dimension. -/
theorem formalDeformation_eq (V : Type) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (C.toOther.lieAlgebra ℂ) V] [LieModule ℂ (C.toOther.lieAlgebra ℂ) V]
    [FiniteDimensional ℂ V] :
    DrinfeldDeformation.formalDeformation (toOfficial ht τ)
        (LieModule.toEnd ℂ (C.toOther.lieAlgebra ℂ) V) =
      SeriesModule.ofAction (M := (WeightRepresentation.formalDeformation V τ hD hq).space)
        (SeriesModule.baseChangeEquiv ℂ V)
        (quantumAction ht hq (WeightRepresentation.formalDeformation V τ hD hq)) := by
  have h := deform_ofAction ht hq τ hD ((WeightRepresentation.ofLieModule V hD).baseChangeOne ℂ⟦X⟧)
    (SeriesModule.baseChangeEquiv ℂ V)
  refine Eq.trans ?_ h
  refine congrArg (DrinfeldDeformation.deform (toOfficial ht τ)) ?_
  refine Eq.trans ?_ (ofAction_classicalAction (WeightRepresentation.ofLieModule V hD)).symm
  rw [WeightRepresentation.serreAction_ofLieModule]
  rfl

end Deform

end Published2.Links.WeightDeformation

end
