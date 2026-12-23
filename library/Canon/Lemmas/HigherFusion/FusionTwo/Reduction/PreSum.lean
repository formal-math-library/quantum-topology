/-
Restrictions of direct sums of linear module 2-functors along module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionCells
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategoryAdditive

/-!
# Restrictions of direct sums along module 2-functors

The module 2-functors into a linear module 2-category with biproducts of 1-morphisms, their
module transformations and module modifications form a locally additive bicategory, and
restriction along a module 2-functor carries direct sums of linear module endofunctors to direct
sums there.

* `HigherFusion.Reduction.isLocallyAdditive_moduleTwoFunctor`: local additivity.
* `HigherFusion.Reduction.preSum`: the restriction of a direct sum.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  {MC : MonoidalBicategory C} {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]
  {N : Type u₃} [Bicategory.{w₃, v₃} N] (B : ModuleTwoCategory MC N)

variable (k A) in
/-- Module 2-functors into a linear module 2-category form a locally additive bicategory. -/
theorem isLocallyAdditive_moduleTwoFunctor [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] :
    letI := fun F G : ModuleTwoFunctor B A => homPreadditive k B A F G
    IsLocallyAdditive (ModuleTwoFunctor B A) := by
  let := fun F G : ModuleTwoFunctor B A => homPreadditive k B A F G
  exact
    { homBiproducts := fun F G => hasFiniteBiproducts_hom k F G
      whiskerLeft_add := fun _ _ _ _ _ => modification_ext fun _ =>
        LocallyLinear.whiskerLeft_add (k := k) _ _ _
      add_whiskerRight := fun _ _ _ => modification_ext fun _ =>
        LocallyLinear.add_whiskerRight (k := k) _ _ _ }

variable [IsLocallyAdditive (LinearModuleEnd k A)] {B}
  {J : Type} [Fintype J] {x : J → LinearModuleEnd k A}

/-- **The restriction of a direct sum of linear module endofunctors along a module 2-functor.** -/
def preSum (E : ModuleTwoFunctor B A) (S : FamilyDirectSum x) :
    letI := fun F G : ModuleTwoFunctor B A => homPreadditive k B A F G
    FamilyDirectSum fun j => E.comp (x j).1 :=
  letI := fun F G : ModuleTwoFunctor B A => homPreadditive k B A F G
  { pt := E.comp S.pt.1
    π := fun j => preTransformation E (S.π j).hom
    incl := fun j => preTransformation E (S.incl j).hom
    unit := fun j => (preWhiskerCompIso E _ _).symm ≪≫
      { hom := preModification E (homIso (S.unit j)).hom
        inv := preModification E (homIso (S.unit j)).inv
        hom_inv_id := modification_ext fun m =>
          congrArg (fun Γ => Γ.1.as.app (E.obj m)) (homIso (S.unit j)).hom_inv_id
        inv_hom_id := modification_ext fun m =>
          congrArg (fun Γ => Γ.1.as.app (E.obj m)) (homIso (S.unit j)).inv_hom_id } ≪≫
      preWhiskerIdIso E _
    orth := fun h => (IsZero.iff_id_eq_zero _).2 <| modification_ext fun m =>
      (isZero_app (S.orth h) (E.obj m)).eq_of_src _ _
    split := fun j => (preWhiskerIdIso E _).inv ≫ preModification E (S.split j).hom ≫
      (preWhiskerCompIso E _ _).hom
    merge := fun j => (preWhiskerCompIso E _ _).inv ≫ preModification E (S.merge j).hom ≫
      (preWhiskerIdIso E _).hom
    merge_split := fun j => modification_ext fun m => by
      change (𝟙 _ ≫ (S.merge j).hom.1.as.app (E.obj m) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (S.split j).hom.1.as.app (E.obj m) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
      exact congrArg (fun Γ => Γ.hom.1.as.app (E.obj m)) (S.merge_split j)
    total := modification_ext fun m => by
      refine (map_sum (AddMonoidHom.mk'
        (fun Γ : 𝟙 (E.comp S.pt.1) ⟶ 𝟙 (E.comp S.pt.1) => Γ.1.as.app m) fun _ _ => rfl) _ _).trans
        (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((appSum S (E.obj m)).total))
      change (𝟙 _ ≫ (S.split j).hom.1.as.app (E.obj m) ≫ 𝟙 _) ≫
        𝟙 _ ≫ (S.merge j).hom.1.as.app (E.obj m) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
      rfl }

end HigherFusion.Reduction
