import Canon.Lemmas.SharedLemmasB.OperadFunctors
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra

/-!
# Objects as modules over the trivial algebra

All objects of a symmetric monoidal infinity-category are modules over its trivial algebra.

## Main results

* `FurtherNotions.exists_isEquivalence_modules_trivialAlgebra`
* `FurtherNotions.exists_image_trivialAlgebra`: symmetric monoidal functors keep the trivial algebra.
* `FurtherNotions.nonempty_iso_regularModule`: as a module over itself it is the unit object.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FurtherNotions

/-- **All objects are modules over a trivial algebra**, by a section of forgetting the action. -/
theorem exists_isEquivalence_modules_trivialAlgebra (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ (A : (commutativeAlgebras C.proj) _⦋0⦌)
      (Φ : (underlying C.proj : SSet.{u}) ⟶ underlying (commutativeModulesOver.proj C.proj A)),
      (∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e)) ∧
        Φ ≫ moduleForget C.proj A = 𝟙 _ ∧ IsEquivalence Φ := by
  obtain ⟨A, hA⟩ := exists_trivialAlgebra C
  have hφ := trivialFibrations_moduleForget (hA _)
  have := hφ (Limits.initial.to (underlying C.proj : SSet.{u})) (.infer_property _)
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (moduleForget C.proj A) (𝟙 _) :=
    ⟨Limits.initial.hom_ext _ _⟩
  have : Quasicategory (underlying C.proj : SSet.{u}) :=
    Operators.quasicategory_fibre_proj C (NFin.pt 1)
  have := quasicategory_of_trivialFibrations hφ
  exact ⟨A, sq.lift, hA, sq.fac_right, .of_comp_right
    (isEquivalence_of_trivialFibration _ fun n => hφ _ (.infer_property _))
    (sq.fac_right.symm ▸ isEquivalence_of_isIso _)⟩

/-- A symmetric monoidal functor carries a trivial algebra, over which all objects are modules, to a
trivial algebra. -/
theorem exists_image_trivialAlgebra {C D : SymmetricMonoidalInfinityCategory.{u}}
    {F : C.total ⟶ D.total} (hF : IsSymMonFunctor C.proj D.proj F) :
    IsOperadMap C.proj D.proj F ∧ ∃ (B : (commutativeAlgebras C.proj) _⦋0⦌)
      (A : (commutativeAlgebras D.proj) _⦋0⦌)
      (M : (underlying C.proj : SSet.{u}) ⟶ underlying (commutativeModulesOver.proj C.proj B)),
      (∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj B).app _ e)) ∧
      (∀ e, IsCoCartesianEdge D.proj ((algebraSection D.proj A).app _ e)) ∧
      algebraSection C.proj B ≫ F = algebraSection D.proj A ∧ M ≫ moduleForget C.proj B = 𝟙 _ := by
  obtain ⟨B, M, hB, hM, -⟩ := exists_isEquivalence_modules_trivialAlgebra C
  obtain ⟨A, hA⟩ := exists_algebraSection_eq (q := D.proj) (F := algebraSection C.proj B ≫ F)
    (by rw [Category.assoc, hF.1, (isOperadMap_algebraSection C.proj B).1]) fun e => hF.2 _ (hB e)
  exact ⟨((SharedLemmasB.isSymMonFunctor_iff_isOperadMap _ _ _).1 hF).1, B, A, M, hB,
    fun e => hA ▸ hF.2 _ (hB e), hA.symm, hM⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A : (commutativeAlgebras C.proj) _⦋0⦌}
  (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e))
include hA

/-- The underlying object of a trivial algebra is the unit. -/
theorem isUnitVertex_regularModule :
    IsUnitVertex C.proj ((moduleForget C.proj A).app _ (regularModule C.proj A)).1 := by
  refine ⟨_, ConcreteCategory.congr_hom
    (NatTrans.congr_app (isOperadMap_algebraSection C.proj A).1 _) _, hA _, ?_⟩
  refine (δ_naturality_apply (algebraSection C.proj A) 0 _).symm.trans ?_
  exact congrArg ((algebraSection C.proj A).app _) ((NFin.fold 0).tgt_eq.trans
    (ComposableArrows.ext₀ (congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0)
      (yonedaEquiv_const (NFin.pt.{u} 1)).symm)))

/-- A module over a trivial algebra whose underlying object is the unit is the algebra, as a module
over itself. -/
theorem nonempty_iso_regularModule
    {M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌}
    (hM : IsUnitVertex C.proj ((moduleForget C.proj A).app _ M).1) :
    Nonempty (hoObj M ≅ hoObj (regularModule C.proj A)) := by
  have h₁ := trivialFibrations_moduleForget (hA (NFin.fold 0).edge)
  have : Quasicategory (underlying C.proj : SSet.{u}) :=
    Operators.quasicategory_fibre_proj C (NFin.pt 1)
  have := quasicategory_of_trivialFibrations h₁
  have := isEquivalence_hoFunctor_map
    (isEquivalence_of_trivialFibration (moduleForget C.proj A) fun n => h₁ _ (.infer_property _))
  obtain ⟨i⟩ := hM.nonempty_iso C.isSymmetricMonoidal (isUnitVertex_regularModule hA)
  exact ⟨(hoFunctor.map (moduleForget C.proj A)).toFunctor.preimageIso i⟩

end FurtherNotions
