/-
The two bracketings of the action of pairs on a bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Published3.ModuleCategory.Flip

/-!
# The flip of a bimodule category, in both bracketings

A pair of an object `c` of `C` and an object `d` of `D` acts on a bimodule category by
`m ↦ (c ⊙ₗ m) ⊙ᵣ d` (`Published3.flipToLeft`) or by `m ↦ c ⊙ₗ (m ⊙ᵣ d)`
(`TensorCat.BimoduleCategory.prodAction`). The middle associator identifies the two module
categories over `C × Dᴹᵒᵖ`.

* `Published3.flipToLeftLinearOver`: this identification.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v₁ u₁ v₂ u₂

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

variable {C D M} in
/-- The middle associator takes the associator of one action of pairs to that of the other. -/
theorem middleAssocIso_comp_prodAssocIso (a a' : C) (b b' : D) (m : M) :
    (middleAssocIso (a ⊗ a') m (b' ⊗ b)).hom ≫ (prodAssocIso a a' m b b').hom =
      ((αᵣ ((a ⊗ a') ⊙ₗ m) b' b).hom ≫
        ((αₗ a a' m).hom ⊵ᵣ b' ≫ (middleAssocIso a (a' ⊙ₗ m) b').hom) ⊵ᵣ b) ≫
          (middleAssocIso a ((a' ⊙ₗ m) ⊙ᵣ b') b).hom ≫
            a ⊴ₗ (middleAssocIso a' m b').hom ⊵ᵣ b := by
  have h : (middleAssocIso a' m (b' ⊗ b)).hom ≫ a' ⊴ₗ (αᵣ m b' b).hom ≫
      (middleAssocIso a' (m ⊙ᵣ b') b).inv =
        (αᵣ (a' ⊙ₗ m) b' b).hom ≫ (middleAssocIso a' m b').hom ⊵ᵣ b := by
    rw [← Category.assoc, pentagon_right, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [prodAssocIso_hom, ← Category.assoc, ← pentagon_left, Category.assoc, Category.assoc,
    ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, h,
    MonoidalLeftAction.actionHomRight_comp, ← Category.assoc (middleAssocIso a _ _).hom,
    pentagon_right, MonoidalRightAction.actionHomLeft_tensor,
    MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The identity functor takes the action `(c ⊙ₗ m) ⊙ᵣ d` of pairs on a bimodule category to the
action `c ⊙ₗ (m ⊙ᵣ d)`, through the middle associator. -/
def flipToLeftLinearOver :
    @LeftLinearOver (C × Dᴹᵒᵖ) _ _ (C × Dᴹᵒᵖ) _ _ M _ M _ (flipToLeft C D M) (prodAction C D M)
      (𝟭 _) _ (𝟭 M) :=
  @LeftLinearOver.mk (C × Dᴹᵒᵖ) _ _ (C × Dᴹᵒᵖ) _ _ M _ M _ (flipToLeft C D M) (prodAction C D M)
    (𝟭 _) _ (𝟭 M)
    (fun x m => middleAssocIso x.1 m x.2.unmop)
    (fun {x x'} f m => by
      change ((f.1 ⊵ₗ m) ⊙ᵣₘ f.2.unmop) ≫ (middleAssocIso x'.1 m x'.2.unmop).hom =
        (middleAssocIso x.1 m x.2.unmop).hom ≫
          f.1 ⊵ₗ (m ⊙ᵣ x.2.unmop) ≫ x'.1 ⊴ₗ m ⊴ᵣ f.2.unmop
      have h := middleAssocIso_hom_naturality f.1 (𝟙 m) f.2.unmop
      rwa [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom,
        MonoidalLeftAction.actionHom_def] at h)
    (fun x _ _ g => middle_natural x.1 g x.2.unmop)
    (fun x y m => by
      exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
        ((prodAction C D M).id_actionHomLeft (x ⊗ y) m)).trans (Category.id_comp _))).trans
          (middleAssocIso_comp_prodAssocIso x.1 y.1 x.2.unmop y.2.unmop m))
    (fun m => by
      refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
        ((prodAction C D M).id_actionHomLeft _ m)).trans (Category.id_comp _))).trans ?_
      change (middleAssocIso (𝟙_ C) m (𝟙_ D)).hom ≫ (λₗ (m ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ m).hom =
        (ρᵣ (𝟙_ C ⊙ₗ m)).hom ≫ (λₗ m).hom
      rw [← Category.assoc, triangle_left, ← MonoidalRightAction.actionUnitIso_hom_naturality])

variable {C D M} {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {N : Type u₂}
  [Category.{v₂} N] [MonoidalLeftAction P N]

/-- A functor out of a bimodule category that takes the action `c ⊙ₗ (m ⊙ᵣ d)` of pairs to an action
of `P` also takes the action `(c ⊙ₗ m) ⊙ᵣ d` to it. -/
def leftLinearOverOfProdAction {T : C × Dᴹᵒᵖ ⥤ P} [T.Monoidal] {E : M ⥤ N}
    (l : @LeftLinearOver (C × Dᴹᵒᵖ) _ _ P _ _ M _ N _ (prodAction C D M) _ T _ E) :
    @LeftLinearOver (C × Dᴹᵒᵖ) _ _ P _ _ M _ N _ (flipToLeft C D M) _ T _ E :=
  letI := flipToLeft C D M
  have : NatTrans.IsMonoidal (Functor.leftUnitor T).hom :=
    { unit := by simp
      tensor := by simp }
  (@LeftLinearOver.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (flipToLeft C D M)
    (prodAction C D M) _ (flipToLeftLinearOver C D M) l).ofIso (Functor.leftUnitor T)

end Published3
