/-
The deformation functor on modules over the enveloping algebra, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.WeightDeformation.Extension
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalIso

/-!
# The deformation functor

A representation of the Lie algebra in the proofs is a weight representation at parameter one over
the complex numbers. The official functor takes a module over the enveloping algebra.

## Main definitions

* `Published2.Links.WeightDeformation.moduleFunctor`: weight representations at parameter one as
  modules over the enveloping algebra.
* `Published2.Links.WeightDeformation.formalDeformationFunctorIso`: the deformation functor of the
  proofs is the official one.
-/

noncomputable section

open CategoryTheory PowerSeries Canon.FormalQuantumGroup
open Canon (WeightRepresentation)
open Canon.WeightRepresentation (serreAction)
open FormalHom (Series)
open Hadic (FormalSeries TopologicallyFreeModule)
open QuantumGroup (CartanDatum UhB)
open scoped TensorProduct ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.WeightDeformation

attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower FormalUh.isAdicComplete_of_free

variable {I : Type} [DecidableEq I] {C : CartanDatum I}

/-- A representation at parameter one as a module over the enveloping algebra. -/
abbrev envelopingModule (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ)) :
    Module (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)) U.space :=
  .compHom U.space (UniversalEnvelopingAlgebra.lift ℂ (serreAction U)).toRingHom

attribute [local instance] envelopingModule

/-- The constants act as scalars. -/
theorem algebraMap_enveloping_smul (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ))
    (c : ℂ) (v : U.space) :
    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)) c • v = c • v :=
  LinearMap.congr_fun (AlgHom.commutes (UniversalEnvelopingAlgebra.lift ℂ (serreAction U)) c) v

/-- The elements of the Lie algebra act as in the representation. -/
theorem ι_enveloping_smul (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ))
    (x : C.toOther.lieAlgebra ℂ) (v : U.space) :
    UniversalEnvelopingAlgebra.ι ℂ x • v = serreAction U x v :=
  LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (serreAction U) x) v

/-- A morphism commutes with the enveloping algebra. -/
theorem map_enveloping_smul {U U' : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ)}
    (f : U ⟶ U') (a : UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)) (v : U.space) :
    f.toLinearMap (a • v) = a • f.toLinearMap v := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)) :=
    { carrier := {a | ∀ v : U.space, f.toLinearMap (a • v) = a • f.toLinearMap v}
      mul_mem' := fun {a b} ha hb v => by rw [mul_smul, ha, hb, mul_smul]
      add_mem' := fun {a b} ha hb v => by rw [add_smul, map_add, ha, hb, add_smul]
      algebraMap_mem' := fun c v => by
        rw [algebraMap_enveloping_smul, algebraMap_enveloping_smul, map_smul] }
  have h (x : C.toOther.lieAlgebra ℂ) : UniversalEnvelopingAlgebra.ι ℂ x ∈ S := fun v => by
    rw [ι_enveloping_smul, ι_enveloping_smul]
    exact WeightRepresentation.map_serreAction f x v
  exact (Classical.enveloping_eq_top S (fun i => h _) fun i => h _).ge Algebra.mem_top v

variable (C) in
/-- The representations at parameter one as modules over the enveloping algebra. -/
def moduleFunctor : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ) ⥤
    ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)) where
  obj U := .of _ U.space
  map {U U'} f := ModuleCat.ofHom
    { toFun := f.toLinearMap
      map_add' := map_add _
      map_smul' := map_enveloping_smul f }

/-- The module over the enveloping algebra with its structure over the complex numbers. -/
def constantEquiv (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ)) :
    (moduleFunctor C).obj U ≃ₗ[ℂ] U.space where
  toFun := fun v => v
  invFun := fun v => v
  map_add' := fun _ _ => rfl
  map_smul' := algebraMap_enveloping_smul U
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The module of formal series over the module is the extension of the representation. -/
def extensionEquiv (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ)) :
    Series ((moduleFunctor C).obj U) ≃ₗ[ℂ⟦X⟧] ℂ⟦X⟧ ⊗[ℂ] U.space :=
  (SeriesModule.congr (constantEquiv U)).trans (SeriesModule.baseChangeEquiv ℂ U.space).symm

/-- A series over the enveloping algebra acts on the series as on the extension. -/
theorem extensionEquiv_map_lsmul (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ))
    (x : FormalSeries (UniversalEnvelopingAlgebra ℂ (C.toOther.lieAlgebra ℂ)))
    (v : Series ((moduleFunctor C).obj U)) :
    extensionEquiv U (Series.endAlgEquiv
        (FormalSeries.map (Algebra.lsmul ℂ ℂ ((moduleFunctor C).obj U)) x) v) =
      classicalAction (U.baseChangeOne ℂ⟦X⟧) x (extensionEquiv U v) := by
  refine (SeriesModule.baseChangeEquiv ℂ U.space).symm_apply_eq.2 ?_
  exact (LinearMap.congr_fun (conj_classicalAction U x)
    (SeriesModule.congr (constantEquiv U) v)).symm

/-- A morphism acts on the series as on the extension. -/
theorem extensionEquiv_const {U U' : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ)}
    (f : U ⟶ U') (v : Series ((moduleFunctor C).obj U)) :
    extensionEquiv U' (Series.ofHom
        (FormalHom.const (((moduleFunctor C).map f).hom.restrictScalars ℂ)) v) =
      f.toLinearMap.baseChange ℂ⟦X⟧ (extensionEquiv U v) := by
  refine (SeriesModule.baseChangeEquiv ℂ U'.space).symm_apply_eq.2 ?_
  refine Eq.trans (Series.ext ?_) (SeriesModule.baseChangeEquiv_baseChange f.toLinearMap _).symm
  refine Eq.trans ?_ (congrArg (fun w => (Series.ofHom (FormalHom.const f.toLinearMap) w).coeff)
    ((SeriesModule.baseChangeEquiv ℂ U.space).apply_symm_apply
      (SeriesModule.congr (constantEquiv U) v))).symm
  exact (FormalHom.applySeries_const _ v.coeff).trans
    (FormalHom.applySeries_const f.toLinearMap
      (SeriesModule.congr (constantEquiv U) v).coeff).symm

variable {d : I → ℂˣ} {t : ℂ⟦X⟧} (ht : ∀ i, C.d i • t = PowerSeries.C (half d i)) {q' : ℂ⟦X⟧ˣ}
  (hq : ∀ i, q' ^ C.toOther.d i = q d i) (τ : EnvelopingTrivialisation C.toOther d)
  (hD : C.toOther.IsFiniteType)

/-- The quantum group acts on the official deformation of the module as on the deformed
representation. -/
theorem extensionEquiv_deform (U : WeightRepresentation C.toOther.weightLattice (1 : ℂˣ))
    (a : UhB ℂ C t) (v : Series ((moduleFunctor C).obj U)) :
    extensionEquiv U (Series.endAlgEquiv (((DrinfeldDeformation.formalDeformationFunctor
        (toOfficial ht τ)).obj ((moduleFunctor C).obj U)).ρ a) v) =
      quantumAction ht hq (τ.deform (U.baseChangeOne ℂ⟦X⟧) hD hq) a (extensionEquiv U v) :=
  (extensionEquiv_map_lsmul U (toOfficial ht τ a) v).trans (LinearMap.congr_fun
    (AlgHom.congr_fun (quantumAction_deform ht hq τ hD (U.baseChangeOne ℂ⟦X⟧)) a) _).symm

/-- **The deformation functor** of the proofs
(`Canon.WeightRepresentation.formalDeformationFunctor`) is the official one
(`Published2.DrinfeldDeformation.formalDeformationFunctor`), for every trivialisation of the quantum
group. -/
def formalDeformationFunctorIso :
    moduleFunctor C ⋙ DrinfeldDeformation.formalDeformationFunctor (toOfficial ht τ) ≅
      WeightRepresentation.formalDeformationFunctor τ hD hq ⋙ quantumFunctor ht hq :=
  NatIso.ofComponents
    (fun U => SeriesModule.isoOfAction (SeriesModule.coordinates ℂ (ℂ⟦X⟧ ⊗[ℂ] U.space))
      (extensionEquiv_deform ht hq τ hD U))
    fun {U U'} f => SeriesModule.comp_isoOfAction
      (SeriesModule.coordinates ℂ (ℂ⟦X⟧ ⊗[ℂ] U.space))
      (SeriesModule.coordinates ℂ (ℂ⟦X⟧ ⊗[ℂ] U'.space)) (extensionEquiv_deform ht hq τ hD U)
      (extensionEquiv_deform ht hq τ hD U')
      (quantumAction_natural ht hq ((WeightRepresentation.formalDeformationFunctor τ hD hq).map f))
      (extensionEquiv_const f)

end Published2.Links.WeightDeformation

end
