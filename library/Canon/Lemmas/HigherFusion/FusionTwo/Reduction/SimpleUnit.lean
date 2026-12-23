import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Grouplike

/-!
# The unit of the dual of a generated module 2-category

A module endotransformation of the identity that is zero at a generator is zero, so the
identity of the unit of the dual is simple as soon as its category of endomorphisms is semisimple:
evaluation at a generator with simple identity takes it to a simple object.

* `HigherFusion.Reduction.isZero_of_isZero_app`: detection at a generator.
* `HigherFusion.Reduction.simple_id_end_unit`: the unit of the dual has simple identity.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}
  (hM : IsFiniteSemisimpleTwoCategory M k) [A.IsLinear k] {J : M}
  (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)

include hM hgen in
/-- An endotransformation of the identity that is zero at a generator is zero everywhere. -/
theorem isZero_of_isZero_app
    (θ : ModuleTwoFunctor.Transformation (ModuleTwoFunctor.id A) (ModuleTwoFunctor.id A))
    (h : IsZero (θ.trans.app J)) (m : M) : IsZero (θ.trans.app m) := by
  have hact (c : C) : IsZero (θ.trans.app (A.actObj c J)) := by
    have h0 : IsZero (A.actHom (𝟙 c) (θ.trans.app J)) := (IsZero.iff_id_eq_zero _).2 <| by
      rw [← ModuleTwoFunctor.actHom₂_zero k A (𝟙 (𝟙 c)), ← h.eq_of_src (𝟙 _) 0]
      exact (A.act.map₂_id (𝟙 c ×ₘ θ.trans.app J)).symm
    exact (isZero_comp_left (B := M) k h0 _).of_iso ((λ_ _).symm ≪≫ θ.comparison c J)
  obtain ⟨D⟩ := exists_simpleSummands hM m
  refine D.isZero_of_ι (k := k) fun i => by_contra fun hi => ?_
  have := D.simple i
  obtain ⟨c, f, hf⟩ := hgen (D.obj i) (Simple.not_isZero _)
  exact not_isZero_comp hM hf hi <|
    (isZero_comp_left (B := M) k (hact c) _).of_iso
      ((α_ _ _ _).symm ≪≫ θ.trans.naturality (f ≫ D.ι i))

variable (k A) in
/-- Evaluation of the endotransformations of the unit of the dual at an object. -/
noncomputable def evalUnitEnd (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorUnit.unit ⟶
      (LinearModuleEnd.monoidal k A).tensorUnit.unit) ⥤ (m ⟶ m) where
  obj θ := θ.hom.trans.app m
  map Γ := Γ.hom.1.as.app m

include hM hgen in
/-- **The unit of the dual of a generated module 2-category has simple identity.** -/
theorem simple_id_end_unit [Simple (𝟙 J)]
    [IsPresemisimple ((LinearModuleEnd.monoidal k A).tensorUnit.unit ⟶
      (LinearModuleEnd.monoidal k A).tensorUnit.unit)] :
    Simple (𝟙 (LinearModuleEnd.monoidal k A).tensorUnit.unit) := by
  have : (evalUnitEnd k A J).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : Simple ((evalUnitEnd k A J).obj (𝟙 _)) := inferInstanceAs (Simple (𝟙 J))
  refine simple_of_detecting (evalUnitEnd k A J) fun θ hθ => (IsZero.iff_id_eq_zero _).2 ?_
  exact InducedBicategory.hom₂_ext <| ModuleTwoFunctor.modification_ext fun m =>
    (isZero_of_isZero_app hM hgen θ.hom hθ m).eq_of_src _ _

end HigherFusion.Reduction
