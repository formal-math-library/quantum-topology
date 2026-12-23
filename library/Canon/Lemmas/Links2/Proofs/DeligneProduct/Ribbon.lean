import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links2.Proofs.DeligneProduct.Split
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
import Canon.TensorCat.ModularDeligneProduct

/-!
# Deligne products of modular categories

`Canon.IsRibbonDeligneProduct` asks a monoidal functor on pairs of objects of two ribbon tensor
categories to have the universal property of Deligne's tensor product and to carry pairs of
braidings and of twists to those of its target. `TensorCat.IsModularDeligneProduct` asks for the
completion under finite direct sums in place of the universal property, and for two modular
categories. Over an algebraically closed field the two agree for modular factors.

## Main results

* `Published2.Links.RibbonDeligneProduct.isModularDeligneProduct_iff`
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.RibbonDeligneProduct

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type u₁} [Category.{v} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁]
  {C₂ : Type u₂} [Category.{v} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂]
  {P : Type u₃} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P]
  {F : C₁ × C₂ ⥤ P} [F.Monoidal]

/-- The Deligne product of two fusion categories, in the sense of a completion under finite direct
sums, is a tensor category. -/
theorem isTensorCategory_target [Canon.IsFusionCategory k C₁] [Canon.IsFusionCategory k C₂]
    (h : TensorCat.IsDeligneProduct k F) : Canon.IsTensorCategory k P := by
  obtain ⟨m, s, i, hs, ⟨ei⟩⟩ := Canon.IsFusionCategory.exists_fin_splittingFamily k C₁
  obtain ⟨n, t, j, ht, ⟨ej⟩⟩ := Canon.IsFusionCategory.exists_fin_splittingFamily k C₂
  have hu := (DeligneProduct.isRightExactBilinear_and_isSplittingFamily hs ht h).2
  have : Canon.IsFusionCategory k P :=
    { isSemisimpleObject := hu.isSemisimpleCategory.isSemisimpleObject
      finiteDimensional_hom := hu.finite_hom_all
      finite_simpleClass := hu.finite_simpleClass
      finrank_end_unit := by
        let e : 𝟙_ P ≅ F.obj (s i, t j) :=
          Functor.Monoidal.εIso F ≪≫ F.mapIso (Iso.prod ei.symm ej.symm)
        rw [Canon.HomFinrank.finrank_hom_congr e e]
        exact hu.finrank_end_eq_one (i, j) }
  exact Canon.IsFusionCategory.isTensorCategory k P

variable [BraidedCategory C₁] [Canon.RibbonCategory C₁] [BraidedCategory C₂]
  [Canon.RibbonCategory C₂] [BraidedCategory P] [Canon.RibbonCategory P]

/-- Over an algebraically closed field, a monoidal functor from the pairs of objects of two ribbon
categories to a ribbon category exhibits it as the Deligne product of two modular categories, in
the sense of `TensorCat.IsModularDeligneProduct` with the twists of the three categories, exactly
when the two categories are modular and the functor is a Deligne product of ribbon categories in
the sense of `Canon.IsRibbonDeligneProduct`. -/
theorem isModularDeligneProduct_iff :
    IsModularDeligneProduct k F (otherTwist C₁) (otherTwist C₂) (otherTwist P) ↔
      IsModular k (otherTwist C₁) ∧ IsModular k (otherTwist C₂) ∧
        Canon.IsRibbonDeligneProduct k F := by
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  have := h₁.1.1
  have := h₂.1.1
  have := IsFusion.toOtherFusionCategory k C₁
  have := IsFusion.toOtherFusionCategory k C₂
  obtain ⟨m, s, i, hs, -⟩ := Canon.IsFusionCategory.exists_fin_splittingFamily k C₁
  obtain ⟨n, t, j, ht, -⟩ := Canon.IsFusionCategory.exists_fin_splittingFamily k C₂
  refine ⟨fun ⟨h, hb, ht'⟩ => ?_, fun h => ?_⟩
  · exact
      { isDeligneProduct := (DeligneProduct.isDeligneProduct_iff hs ht).1 h
        map_braiding := fun X Y => hb X.1 Y.1 X.2 Y.2
        map_twist := fun X => (ht' X.1 X.2).symm
        isTensorCategory_left := Canon.IsFusionCategory.isTensorCategory k C₁
        isTensorCategory_right := Canon.IsFusionCategory.isTensorCategory k C₂
        isTensorCategory_target := isTensorCategory_target h }
  · exact ⟨(DeligneProduct.isDeligneProduct_iff hs ht).2 h.isDeligneProduct,
      fun X X' Y Y' => h.map_braiding (X, Y) (X', Y'), fun X Y => (h.map_twist (X, Y)).symm⟩

end Published2.Links.RibbonDeligneProduct
