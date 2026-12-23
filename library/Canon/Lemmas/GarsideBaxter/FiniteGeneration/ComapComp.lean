/-
Pullback of classes along composites.
-/
import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Eval
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap

/-!
# Pullback of classes along composites

* `GarsideBaxter.FiniteGeneration.comapHom_comp` and `GarsideBaxter.FiniteGeneration.comapHom_id`:
  pullback is functorial.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

section Pullback

variable {K Q : Type u} [Ring K] [HopfAlgebra k K] [Ring Q] [HopfAlgebra k Q]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem comapHom_comp (π : H →ₐc[k] Q) (j : K →ₐc[k] H) :
    comapHom (π.comp j) = (comapHom j).comp (comapHom π) := by
  refine ExtAlgebra.algHom_ext k fun n f => ?_
  rw [AlgHom.comp_apply, comapHom, comapHom, comapHom, ExtAlgebra.mapTo_of, ExtAlgebra.mapTo_of,
    ExtAlgebra.mapTo_of]
  congr 1
  let α := (ModuleCat.restrictScalarsComp' (ringHomOf j) (ringHomOf π) (ringHomOf (π.comp j))
    rfl).hom
  have hinv : (comapTrivialIso (π.comp j)).inv ≫ α.app (Bialgebra.trivialModule k Q) =
      (comapTrivialIso j).inv ≫
        (ModuleCat.restrictScalars (ringHomOf j)).map (comapTrivialIso π).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hhom : (comapTrivialIso (π.comp j)).hom = α.app (Bialgebra.trivialModule k Q) ≫
      (ModuleCat.restrictScalars (ringHomOf j)).map (comapTrivialIso π).hom ≫
        (comapTrivialIso j).hom :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have := comp_preservesFiniteLimits (ModuleCat.restrictScalars (ringHomOf π))
    (ModuleCat.restrictScalars (ringHomOf j))
  have := comp_preservesFiniteColimits (ModuleCat.restrictScalars (ringHomOf π))
    (ModuleCat.restrictScalars (ringHomOf j))
  have h := Ext.mapExactFunctor_natTrans α f
  rw [Ext.mapExactFunctor_comp_functor] at h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, hhom, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, h,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, hinv, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

/-- Pullback along the identity is the identity. -/
theorem comapHom_id :
    comapHom (BialgHom.id k H) = AlgHom.id k (Bialgebra.CohomologyAlgebra k H) := by
  refine ExtAlgebra.algHom_ext k fun n f => ?_
  rw [AlgHom.id_apply, comapHom, ExtAlgebra.mapTo_of]
  congr 1
  let α := (ModuleCat.restrictScalarsId' (ringHomOf (BialgHom.id k H)) rfl).hom
  have hα : α.app (Bialgebra.trivialModule k H) = (comapTrivialIso (BialgHom.id k H)).hom :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have h := Ext.mapExactFunctor_natTrans α f
  rw [Ext.mapExactFunctor_id, hα] at h
  exact (congrArg (fun z => (Ext.mk₀ (comapTrivialIso (BialgHom.id k H)).inv).comp z
    (zero_add n)) h).trans (by
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp])

/-- Pullback commutes with polynomials. -/
theorem comapHom_classEval {ι : Type v} (π : H →ₐc[k] Q) (χ : ι → EvenClass k Q)
    (p : MvPolynomial ι k) :
    comapHom π (classEval χ p) = classEval (fun i => (χ i).comap π) p :=
  AlgHom.congr_fun (show (comapHom π).comp (classEval χ) = classEval (fun i => (χ i).comap π) from
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, classEval_X, classEval_X, EvenClass.element_comap]) p

end Pullback

end GarsideBaxter.FiniteGeneration

end
