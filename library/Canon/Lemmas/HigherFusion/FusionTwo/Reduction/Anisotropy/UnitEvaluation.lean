/-
Algebras among the endotransformations of the identity of a module 2-category, at one object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.EndBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.EvaluationCentre
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra

/-!
# Evaluating endotransformations of the identity of a module 2-category

Forgetting the compatibility with the action and evaluating at `J` is a monoidal functor from the
endotransformations of the identity module 2-functor to the Drinfeld centre of the endomorphisms
of `J`.  It sends an algebra that is commutative for the interchange to a commutative algebra.

* `HigherFusion.Reduction.evalUnit`: the functor.
* `HigherFusion.Reduction.isCommMonObj_evalUnit`: it preserves commutative algebras.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans CategoryTheory.MonObj
open scoped CategoryTheory.Obj

noncomputable section

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Forgetting the comparisons with the action. -/
def forgetUnitEnd : EndMonoidal (LinearModuleEnd.tensorUnit k A).unit ⥤ EndMonoidal (Pseudofunctor.id M) where
  obj f := f.hom.trans
  map Γ := Γ.hom.1

/-- Forgetting is strictly monoidal. -/
instance forgetUnitEndMonoidal : (forgetUnitEnd k A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun f g h => by
        change 𝟙 (f.hom.trans ≫ g.hom.trans) ▷ h.hom.trans ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ f.hom.trans ◁ 𝟙 (g.hom.trans ≫ h.hom.trans) ≫ 𝟙 _
        simp
      left_unitality := fun f => by
        change (λ_ f.hom.trans).hom = 𝟙 (𝟙 _) ▷ f.hom.trans ≫ 𝟙 _ ≫ (λ_ f.hom.trans).hom
        simp
      right_unitality := fun f => by
        change (ρ_ f.hom.trans).hom = f.hom.trans ◁ 𝟙 (𝟙 _) ≫ 𝟙 _ ≫ (ρ_ f.hom.trans).hom
        simp }

variable (J : M)

/-- **Evaluation at `J` of the endotransformations of the identity.** -/
def evalUnit : EndMonoidal (LinearModuleEnd.tensorUnit k A).unit ⥤
    TensorCat.DrinfeldCenter (EndMonoidal J) :=
  forgetUnitEnd k A ⋙ evalCentre J

instance evalUnitMonoidal : (evalUnit k A J).Monoidal :=
  inferInstanceAs (forgetUnitEnd k A ⋙ evalCentre J).Monoidal

/-- Evaluation preserves commutative algebras. -/
theorem isCommMonObj_evalUnit
    (θ : (LinearModuleEnd.tensorUnit k A).lApp (LinearModuleEnd.tensorUnit k A).unit ≅
      (LinearModuleEnd.tensorUnit k A).rApp (LinearModuleEnd.tensorUnit k A).unit)
    (D : EndMonoidal (LinearModuleEnd.tensorUnit k A).unit) [MonObj D]
    (hD : letI := UnitBraiding.endSwapBraided (LinearModuleEnd.tensorUnit k A) θ; IsCommMonObj D) :
    IsCommMonObj ((evalUnit k A J).obj D) := by
  let _ := UnitBraiding.endSwapBraided (LinearModuleEnd.tensorUnit k A) θ
  refine ⟨?_⟩
  refine TensorCat.DrinfeldCenter.forget _ |>.map_injective ?_
  let _ : IsCommMonObj D := hD
  have h := congrArg (component J) (IsCommMonObj.mul_comm (X := D))
  let d : J ⟶ J := D.hom.trans.app J
  let q : d ≫ d ⟶ d := component J (MonObj.mul (X := D))
  let τ : d ≫ d ≅ d ≫ d := D.hom.trans.naturality d
  have h' : τ.hom ≫ q = q := by
    refine Eq.trans ?_ h
    exact congrArg (· ≫ q) (endSwap_app k A θ D D J).symm
  change τ.inv ≫ (𝟙 (d ≫ d) ≫ 𝟙 (d ≫ d)) ≫ q = (𝟙 (d ≫ d) ≫ 𝟙 (d ≫ d)) ≫ q
  rw [Category.id_comp, Category.id_comp]
  exact (Iso.inv_comp_eq τ).2 h'.symm

end HigherFusion.Reduction

end
