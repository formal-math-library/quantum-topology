/-
The 2-category of finite semisimple categories inside Cat_C: its objects and its functors.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FSCat
import Canon.Lemmas.HigherFusion.GappedBoundary.TargetUnique
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.VecFusion

/-!
# The objects of `FSCat`

The 2-category `FSCat` is the full sub-2-category of `Cat_ℂ` whose objects are the finite semisimple
abelian categories (Freed–Teleman, Definition 1.10(i)). This file proves that it has this property
and that the property determines it.

## Main results

* `Supplements.exists_isEquivalentObj_fsCatι_iff`: a category belongs to `FSCat` exactly when it
  is finite, abelian and semisimple.
* `Supplements.fsCat_full_and_exists_obj_iff`: `FSCat` is the full sub-2-category of `Cat_ℂ` on
  these categories.
* `Supplements.existsUnique_comp_fsCatι_iff`: a functor to `Cat_ℂ` factors through `FSCat`
  exactly when its values are such categories, and then in one way only.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  TensorCat

open FurtherTheory.FusionLoops.HigherCat (IsEquivalentObj.refl)

noncomputable section

namespace Supplements

/-- An object of `Cat_ℂ` that is equivalent to a finite semisimple one is finite semisimple. -/
theorem isFiniteAbelian_and_isSemisimple_of_equivalence {A B : CatCObj}
    (e : Bicategory.Equivalence A B) [IsFiniteAbelian ℂ A] [IsSemisimple A] :
    IsFiniteAbelian ℂ B ∧ IsSemisimple B := by
  let E : A.carrier ≌ B.carrier := .mk e.hom.functor e.inv.functor
    ⟨e.unit.hom, e.unit.inv, e.unit.hom_inv_id, e.unit.inv_hom_id⟩
    ⟨e.counit.hom, e.counit.inv, e.counit.hom_inv_id, e.counit.inv_hom_id⟩
  have : E.functor.Additive := e.hom.additive
  have : E.functor.Linear ℂ := e.hom.linear
  exact ⟨.of_equivalence ℂ E, .of_isEquivalence E.functor⟩

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- **The objects of `FSCat`** are the finite semisimple abelian categories: a category in `Cat_ℂ`
is equivalent to an object of `FSCat` exactly when it is finite, abelian and semisimple. -/
theorem exists_isEquivalentObj_fsCatι_iff (A : CatCObj) :
    (∃ x, IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) (objMap ((fsCat.ι P).app (1 : ℕ)) x)) ↔
      IsFiniteAbelian ℂ A ∧ IsSemisimple A := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨B, _, _, h⟩ := ObjectSub.objMap_ι_mem K (fsCatObjects P.obj) x
    obtain ⟨i⟩ := P.isEquivalentObj_iff_nonempty_iso.1 h
    obtain ⟨j⟩ := P.isEquivalentObj_iff_nonempty_iso.1 hx
    obtain ⟨e⟩ := P.isCatC.obj_equiv_iff.1 (P.isEquivalentObj_iff_nonempty_iso.2 ⟨i ≪≫ j.symm⟩)
    exact isFiniteAbelian_and_isSemisimple_of_equivalence e
  · rintro ⟨h, h'⟩
    obtain ⟨x, hx⟩ : ∃ x, objMap ((fsCat.ι P).app (1 : ℕ)) x = P.obj A := by
      refine (ObjectSub.mem_range_ι_iff K (fsCatObjects P.obj) (1 : ℕ) (op (zeroIndex 2))
        (P.obj A)).2 fun v g => ?_
      obtain rfl : v = 𝟙 _ := hom_zeroIndex_ext _ _
      rw [op_id, (K.obj (1 : ℕ)).map_id]
      obtain rfl | rfl : g = 𝟙 _ ∨ g = gammaToZero 1 ≫ SegalGamma.unitHom (1 : ℕ) :=
        ((by decide : ∀ a : Fin 2, a = 1 ∨ a = 0) (g.hom.toFun 1)).imp
          (fun h => SegalGamma.hom_ext (Fin.forall_fin_two.2 ⟨g.hom.map_point, h⟩))
          fun h => SegalGamma.hom_ext (Fin.forall_fin_two.2 ⟨g.hom.map_point, h⟩)
      · rw [K.map_id]
        exact ⟨A, h, h', IsEquivalentObj.refl _ _⟩
      · rw [K.map_comp]
        exact ⟨catCVect, FiniteModules.isFiniteAbelian ℂ ℂ, fgModuleCat_isSemisimple,
          P.isUnitObj_iff.1 ⟨P.monoidal.1, _, IsEquivalentObj.refl _ _⟩⟩
    exact ⟨x, hx ▸ IsEquivalentObj.refl _ _⟩

/-- **`FSCat` is the full sub-2-category of `Cat_ℂ` on the finite semisimple abelian categories**:
it has all 1-morphisms and 2-morphisms between its objects, and a category is one of these, up to
equivalence, exactly when it is finite semisimple abelian. -/
theorem fsCat_full_and_exists_obj_iff :
    (∀ x y, IsDwyerKanEquivalence (homSpaceMap ((fsCat.ι P).app (1 : ℕ)) x y)) ∧
      ∀ A : CatCObj, (∃ x, IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A)
        (objMap ((fsCat.ι P).app (1 : ℕ)) x)) ↔ IsFiniteAbelian ℂ A ∧ IsSemisimple A :=
  ⟨isDwyerKanEquivalence_homSpaceMap_fsCatι P, exists_isEquivalentObj_fsCatι_iff P⟩

/-- **Functors to `FSCat`.**  A functor `f` to `Cat_ℂ` factors through `FSCat` exactly when every
value of `f` is equivalent to a finite semisimple abelian category, and then in one way only. -/
theorem existsUnique_comp_fsCatι_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (f : B ⟶ K) :
    (∃! g : B ⟶ fsCat P, g ≫ fsCat.ι P = f) ↔ ∀ x : (B.obj (1 : ℕ)).Obj, ∃ A : CatCObj,
      IsFiniteAbelian ℂ A ∧ IsSemisimple A ∧
        IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) (objMap (f.app (1 : ℕ)) x) := by
  have hι := ObjectSub.isComponentInclusion_ι K _ (mem_fsCatObjects_of_π₀_mk_eq P)
  constructor
  · rintro ⟨g, rfl, -⟩ x
    exact ObjectSub.objMap_ι_mem K (fsCatObjects P.obj) (objMap (g.app (1 : ℕ)) x)
  · intro h
    obtain ⟨g, hg⟩ := CobordismLow.DualLink.exists_hom_lift hι f fun m L b =>
      (ObjectSub.mem_range_ι_iff K _ m L _).2 fun v u => by
        have e : objMap (f.app (1 : ℕ)) (objMap (B.map u) (((B.obj m).map v.op).app _ b)) =
            objMap (K.map u) (((K.obj m).map v.op).app _ (((f.app m).app L).app _ b)) :=
          (congrArg (fun t => objMap t (((B.obj m).map v.op).app _ b)) (f.naturality u)).trans
            (congrArg (objMap (K.map u)) (ConcreteCategory.congr_hom
              (congr_app ((f.app m).naturality v.op) (op ⦋0⦌)) b))
        exact e ▸ h _
    have : Mono (fsCat.ι P) := ⟨fun a b hab => NatTrans.ext (funext fun m =>
      NatTrans.ext (funext fun L => (hι m L).mono.right_cancellation _ _
        (congrArg (fun t => (t.app m).app L) hab)))⟩
    exact ⟨g, hg, fun g' hg' => (cancel_mono (fsCat.ι P)).1 (hg'.trans hg.symm)⟩

end Supplements
