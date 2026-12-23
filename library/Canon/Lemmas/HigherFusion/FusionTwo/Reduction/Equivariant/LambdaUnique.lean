/-
The left triangle of an action is determined by the pentagon and the middle triangle.
-/
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action

/-!
# The left triangle is determined

Acting with the unit is an equivalence of hom-categories, so the unit equation at `(a, I, c, m)`
has exactly one solution in the left triangle cell.

* `HigherFusion.ActionData.prismSide`: the side of the equation with the left triangle.
* `HigherFusion.ActionData.bijective_prismSide`: it is bijective in that cell.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory

/-- Composition with an isomorphism on the right is bijective. -/
theorem bijective_comp_isIso {D : Type u} [Category.{v} D] {x y z : D} (k : y ⟶ z) [IsIso k] :
    Function.Bijective (fun f : x ⟶ y => f ≫ k) :=
  ⟨fun _ _ h => (cancel_mono k).1 h, fun g => ⟨g ≫ inv k, by simp⟩⟩

end CategoryTheory

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {M : Type u}
  [Bicategory.{w, v} M] (A : ActionData MC M)
  (π : ∀ a b c m, A.PentagonCell a b c m) (μ : ∀ c m, A.MuCell c m) (c : C) (m : M)

/-- The side of the unit equation at `(a, I, c, m)` that holds the left triangle, as a function
of that cell. -/
def prismSide
    (ψ : A.actHom (MC.tensorUnit.lApp c) (𝟙 m) ⟶
      A.assocApp MC.tensorUnit.unit c m ≫ A.unitApp (A.actObj c m)) :=
  let a := MC.tensorUnit.unit
  (A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 m) ≫
      A.assocApp a (MC.tensorObj MC.tensorUnit.unit c) m) ◁
      (A.act.map₂ (f := 𝟙 a ×ₘ A.actHom (MC.tensorUnit.lApp c) (𝟙 m))
          (g := (𝟙 a ≫ 𝟙 a) ×ₘ (A.assocApp a c m ≫ A.unitApp (A.actObj c m)))
          ((λ_ (𝟙 a)).inv ×ₘ ψ) ≫
        (A.actComp (𝟙 a) (𝟙 a) (A.assocApp a c m) (A.unitApp (A.actObj c m))).inv) ⊗≫
    (π a MC.tensorUnit.unit c m).hom ▷ A.actHom (𝟙 a) (A.unitApp (A.actObj c m)) ⊗≫
    A.assocApp (MC.tensorObj a MC.tensorUnit.unit) c m ◁ (μ a (A.actObj c m)).inv

open TensorAssociator TensorUnit TwoUnitors in
/-- The side of the unit equation at `(a, I, c, m)` without the left triangle. -/
def prismTarget :=
  let a := MC.tensorUnit.unit
  𝟙 ((A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 m) ≫
      A.assocApp a (MC.tensorObj MC.tensorUnit.unit c) m) ≫
        A.actHom (𝟙 a) (A.actHom (MC.tensorUnit.lApp c) (𝟙 m))) ⊗≫
    A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 m) ◁
      (A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 m)).inv ⊗≫
    (A.actComp (MC.assocApp a MC.tensorUnit.unit c)
          (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 m) (𝟙 m) ≪≫
        A.actHomIso (MC.twoUnitors.middleApp a c) (λ_ (𝟙 m))).hom ▷
      A.assocApp a c m ⊗≫
    (A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 m)).hom ⊗≫
    A.assocApp (MC.tensorObj a MC.tensorUnit.unit) c m ◁
      (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (A.actIdIso c m)).hom ⊗≫
    𝟙 (A.assocApp (MC.tensorObj a MC.tensorUnit.unit) c m ≫
      A.actHom (MC.tensorUnit.rApp a) (𝟙 (A.actObj c m)))

/-- Acting with the unit is an equivalence of hom-categories. -/
theorem isEquivalence_mapFunctor_unit (x y : M) :
    (((Prod.sectR MC.tensorUnit.unit M).toPseudofunctor.comp A.act).mapFunctor x y).IsEquivalence :=
  Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
    (θ := A.unit.hom) (fun z => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (Reduction.modAppIso A.unit.unit z) (Reduction.modAppIso A.unit.counit z), rfl⟩) x y

/-- The 1-morphism before the cell of the unit equation is an equivalence. -/
theorem isEquivalence_prismPath (a b d : C) :
    Bicategory.IsEquivalence (A.actHom (MC.assocApp a b d) (𝟙 m) ≫
      A.assocApp a (MC.tensorObj b d) m) := by
  refine Bicategory.IsEquivalence.comp ?_ ?_
  · refine SymBicatGeneral.isEquivalence_pseudofunctor_map A.act (f := MC.assocApp a b d ×ₘ 𝟙 m) ?_
    exact ⟨MC.associator.inv.app ((a, b), d) ×ₘ 𝟙 m,
      ⟨Iso.prod (Reduction.modAppIso MC.associator.unit ((a, b), d)) (λ_ (𝟙 m)).symm⟩,
      ⟨Iso.prod (Reduction.modAppIso MC.associator.counit ((a, b), d)) (λ_ (𝟙 m))⟩⟩
  · exact ⟨A.assoc.inv.app ((a, MC.tensorObj b d), m),
      ⟨Reduction.modAppIso A.assoc.unit ((a, MC.tensorObj b d), m)⟩,
      ⟨Reduction.modAppIso A.assoc.counit ((a, MC.tensorObj b d), m)⟩⟩

/-- The side with the left triangle is bijective in it. -/
theorem bijective_prismSide : Function.Bijective (A.prismSide π μ c m) := by
  let a := MC.tensorUnit.unit
  let σ : (𝟙 a ×ₘ A.actHom (MC.tensorUnit.lApp c) (𝟙 m) :
        (a, A.actObj (MC.tensorObj a c) m) ⟶ (a, A.actObj c m)) ⟶
      (𝟙 a ≫ 𝟙 a) ×ₘ A.actHom (MC.tensorUnit.lApp c) (𝟙 m) :=
    (λ_ (𝟙 a)).inv ×ₘ 𝟙 _
  have := A.isEquivalence_mapFunctor_unit (A.actObj (MC.tensorObj a c) m) (A.actObj c m)
  have h₁ : Function.Bijective
      (fun ψ : A.actHom (MC.tensorUnit.lApp c) (𝟙 m) ⟶
          A.assocApp a c m ≫ A.unitApp (A.actObj c m) =>
        A.act.map₂ (f := 𝟙 a ×ₘ A.actHom (MC.tensorUnit.lApp c) (𝟙 m))
          (g := 𝟙 a ×ₘ (A.assocApp a c m ≫ A.unitApp (A.actObj c m))) (𝟙 (𝟙 a) ×ₘ ψ)) :=
    ((((Prod.sectR MC.tensorUnit.unit M).toPseudofunctor.comp A.act).mapFunctor
      (A.actObj (MC.tensorObj a c) m) (A.actObj c m)).asEquivalence.fullyFaithfulFunctor).map_bijective
      _ _
  let τ : (𝟙 a ×ₘ (A.assocApp a c m ≫ A.unitApp (A.actObj c m)) :
        (a, A.actObj (MC.tensorObj a c) m) ⟶ (a, A.actObj c m)) ≅
      (𝟙 a ≫ 𝟙 a) ×ₘ (A.assocApp a c m ≫ A.unitApp (A.actObj c m)) :=
    Iso.prod (λ_ (𝟙 a)).symm (Iso.refl _)
  have h₂ : Function.Bijective
      (fun ψ : A.actHom (MC.tensorUnit.lApp c) (𝟙 m) ⟶
          A.assocApp a c m ≫ A.unitApp (A.actObj c m) =>
        A.act.map₂ (f := 𝟙 a ×ₘ A.actHom (MC.tensorUnit.lApp c) (𝟙 m))
          (g := (𝟙 a ≫ 𝟙 a) ×ₘ (A.assocApp a c m ≫ A.unitApp (A.actObj c m)))
          ((λ_ (𝟙 a)).inv ×ₘ ψ) ≫
        (A.actComp (𝟙 a) (𝟙 a) (A.assocApp a c m) (A.unitApp (A.actObj c m))).inv) := by
    refine (bijective_comp_isIso _).comp ?_
    convert (bijective_comp_isIso (A.act.map₂Iso τ).hom).comp h₁ using 1
    funext ψ
    simp only [Function.comp_apply, PrelaxFunctor.map₂Iso_hom, ← A.act.map₂_comp]
    exact congrArg A.act.map₂ (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := A.isEquivalence_prismPath m a a c
  have h₃ := (((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
    _).fullyFaithfulFunctor.map_bijective _ _).comp h₂
  refine Function.Bijective.comp (g := fun f => f ≫ _) ?_ h₃
  refine @bijective_comp_isIso _ _ _ _ _ _ ?_
  unfold bicategoricalComp
  infer_instance

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {M : Type u}
  [Bicategory.{w, v} M] (A : ModuleTwoCategory MC M) (c : C) (m : M)

/-- The left triangle of a module 2-category solves the unit equation. -/
theorem prismSide_lambda :
    A.toActionData.prismSide A.pentagonator A.mu c m (A.lambda c m).hom =
      A.toActionData.prismTarget c m := by
  have h := A.unitPrism₂ MC.tensorUnit.unit c m
  simp only [Iso.trans_inv, ActionData.actHomIso, PrelaxFunctor.map₂Iso_inv] at h
  exact h

end HigherFusion.ModuleTwoCategory
