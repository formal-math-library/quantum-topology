import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Lemmas.Links3.Proofs.Hopf.TwistedForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Dagger
import Canon.Published3.Hopf.FormAdjoint

/-!
# Adjoints of morphisms between modules with forms

The proofs give every morphism between two modules with twisted hermitian forms an adjoint,
`Canon.FinDimModule.FormObject.dagger`, with the linear map `FormObject.adjointMap`. These are the
official adjoints for the forms of the two modules.

## Main results

* `Published3.Links.FormAdjoint.adjointMap_eq`
* `Published3.Links.FormAdjoint.toModule_map_repAdjoint`
-/

open CategoryTheory MonoidalCategory Canon Canon.FinDimModule
open Hopf.FDRep (toModule)

noncomputable section

namespace Published3.Links.FormAdjoint

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}
  [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] {σ τ : H → H} (A B : FormObject P σ)

/-- The form of a form object is not degenerate. -/
theorem nondegenerate_form : LinearMap.Nondegenerate A.form :=
  ⟨fun _ hx => A.form_ext fun y => by rw [hx y, map_zero, LinearMap.zero_apply],
    fun _ hy => A.form_ext_right fun x => by rw [hy x, map_zero]⟩

variable {A B}

/-- **Adjoint maps.** The adjoint linear map of a morphism is the official adjoint for the forms of
the two modules. -/
theorem adjointMap_eq (f : A.obj ⟶ B.obj) :
    FormObject.adjointMap f = formAdjoint (nondegenerate_form A) B.form (lin f) :=
  (Published3.FormAdjoint.existsUnique_adjoint (nondegenerate_form A) B.form
    (lin f)).choose_spec.2 _ (FormObject.form_adjointMap f)

/-- A module as an official representation. -/
def rep (M : FinDimModule ℂ H) : Hopf.FDRep ℂ H where
  V := M.toFGModuleCat
  ρ := M.action

/-- **Adjoint morphisms.** The adjoint of a morphism of modules with forms is the official adjoint
of the homomorphism of representations. -/
theorem toModule_map_repAdjoint (h : Function.LeftInverse σ τ) (h' : Function.RightInverse σ τ)
    (f : A.obj ⟶ B.obj) :
    (toModule ℂ H).map (repAdjoint (X := rep A.obj.obj) (Y := rep B.obj.obj) h'.surjective
        (nondegenerate_form A) ((TwistedForm.isInvariantPairing_iff h h').1 A.invariant)
        ((TwistedForm.isInvariantPairing_iff h h').1 B.invariant)
        ((toModule ℂ H).preimage f.hom)) =
      (FormObject.dagger f).hom := by
  have e : ((toModule ℂ H).preimage (X := rep A.obj.obj) (Y := rep B.obj.obj) f.hom).1 = lin f :=
    congrArg (fun m => m.hom.hom.hom)
      ((toModule ℂ H).map_preimage (X := rep A.obj.obj) (Y := rep B.obj.obj) f.hom)
  exact FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    (congrArg (formAdjoint (nondegenerate_form A) B.form) e).trans (adjointMap_eq f).symm

end Published3.Links.FormAdjoint
