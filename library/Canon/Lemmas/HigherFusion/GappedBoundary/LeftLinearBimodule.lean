/-
A module functor between 1-morphisms out of the unit object of Alg₁(Cat_k) is a 2-morphism.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Module functors between 1-morphisms out of the unit object

The right action of vector spaces on a 1-morphism `M : vect k → A` carries no information: a
right exact linear functor that commutes with the left actions of `A` underlies a 2-morphism.

* `HigherFusion.BimodCatC.exists_hom_of_leftLinear`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat TensorCat.CommModules

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

/-- The inverse of the middle associator of a bimodule category is natural in the object that
acts from the right. -/
theorem middleAssocIso_inv_naturality_actionHomRight {C D M : Type (w + 1)} [Category.{w} C]
    [MonoidalCategory C] [Category.{w} D] [MonoidalCategory D] [Category.{w} M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] (c : C) (m : M)
    {d d' : D} (g : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ g) ≫ (BimoduleCategory.middleAssocIso c m d').inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ g := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using (BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) g).symm

namespace BimodCatC

variable {k : Type w} [Field k] {A : TensorCatC k}

/-- A right exact linear functor between 1-morphisms `vect k → A` that commutes with the left
actions of `A` underlies a 2-morphism. -/
theorem exists_hom_of_leftLinear {M N : BimodCatC k (TensorCatC.vect k) A}
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear A.carrier] (hF : IsRightExactLinear k F) :
    ∃ f : M ⟶ N, f.toFunctor = F := by
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  let _ : BimoduleCategory A.carrier (FGModuleCat.{w} k) M.carrier := M.bimodule
  let _ : BimoduleCategory A.carrier (FGModuleCat.{w} k) N.carrier := N.bimodule
  have hT := FiniteModules.map_rightScalar_of_isRightExactLinear M.rightAction_bilinear
    N.rightAction_bilinear hF
  let _ : F.RightLinear (FGModuleCat.{w} k) := rightLinearOfScalar M.rightAction_bilinear
    N.rightAction_bilinear hF hT (isRightExactBilinear_curriedTensor_fgModuleCat k)
  let _ : F.RightLinear (TensorCatC.vect k).carrier := ‹F.RightLinear (FGModuleCat.{w} k)›
  refine ⟨{ toFunctor := F, isRightExactLinear := hF,
            middle := FiniteModules.middle_of_lax F fun c m d => ?_ }, rfl⟩
  refine eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj (F.obj m) ⋙
      (MonoidalLeftAction.curriedAction A.carrier N.carrier).obj c)
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj (c ⊙ₗ m) ⋙ F)
    ((N.rightAction_bilinear.2 (F.obj m)).comp (N.leftAction_bilinear.1 c))
    (fun d => (c ⊴ₗ μᵣ F m d) ≫ μₗ F c (m ⊙ᵣ d) ≫
      F.map (BimoduleCategory.middleAssocIso c m d).inv)
    (fun d => (BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) ≫
      μᵣ F (c ⊙ₗ m) d) ?_ ?_ ?_ d
  · intro X X' g
    change c ⊴ₗ (F.obj m ⊴ᵣ g) ≫ (c ⊴ₗ μᵣ F m X') ≫ μₗ F c (m ⊙ᵣ X') ≫
        F.map (BimoduleCategory.middleAssocIso c m X').inv =
      ((c ⊴ₗ μᵣ F m X) ≫ μₗ F c (m ⊙ᵣ X) ≫
        F.map (BimoduleCategory.middleAssocIso c m X).inv) ≫ F.map ((c ⊙ₗ m) ⊴ᵣ g)
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc, μᵣ_naturality_right,
      MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right_assoc, ← F.map_comp,
      middleAssocIso_inv_naturality_actionHomRight, F.map_comp]
    simp only [Category.assoc]
  · intro X X' g
    change c ⊴ₗ (F.obj m ⊴ᵣ g) ≫ (BimoduleCategory.middleAssocIso c (F.obj m) X').inv ≫
        (μₗ F c m ⊵ᵣ X') ≫
        μᵣ F (c ⊙ₗ m) X' =
      ((BimoduleCategory.middleAssocIso c (F.obj m) X).inv ≫ (μₗ F c m ⊵ᵣ X) ≫
        μᵣ F (c ⊙ₗ m) X) ≫ F.map ((c ⊙ₗ m) ⊴ᵣ g)
    rw [reassoc_of% middleAssocIso_inv_naturality_actionHomRight c (F.obj m) g,
      MonoidalRightAction.action_exchange_assoc, μᵣ_naturality_right]
    simp only [Category.assoc]
  · have hμ : ∀ n : M.carrier, μᵣ F n (𝟙_ (FGModuleCat.{w} k)) =
        (ρᵣ (F.obj n)).hom ≫ F.map (ρᵣ n).inv := fun n => rightLineatorIso_unit _ _ hF hT n
    have h1 : c ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv ≫
        (BimoduleCategory.middleAssocIso c m (𝟙_ (FGModuleCat.{w} k))).inv =
          (ρᵣ (c ⊙ₗ m)).inv := by
      rw [Iso.comp_inv_eq, Iso.eq_inv_comp,
        ← BimoduleCategory.triangle_right (D := FGModuleCat.{w} k) c m, Category.assoc,
        MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
    have h2 : (BimoduleCategory.middleAssocIso c (F.obj m) (𝟙_ (FGModuleCat.{w} k))).inv ≫
        (ρᵣ (c ⊙ₗ F.obj m)).hom = c ⊴ₗ (ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
    change c ⊴ₗ μᵣ F m (𝟙_ (FGModuleCat.{w} k)) ≫
        μₗ F c (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) ≫
          F.map (BimoduleCategory.middleAssocIso c m (𝟙_ (FGModuleCat.{w} k))).inv =
      (BimoduleCategory.middleAssocIso c (F.obj m) (𝟙_ (FGModuleCat.{w} k))).inv ≫
        μₗ F c m ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫ μᵣ F (c ⊙ₗ m) (𝟙_ (FGModuleCat.{w} k))
    rw [hμ, hμ, MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right_assoc,
      ← F.map_comp, h1, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      reassoc_of% h2]

/-- Two regular left modules of a tensor category are related by a 2-morphism that is an
equivalence of categories. -/
theorem IsLeftRegular.exists_hom_isEquivalence {M N : BimodCatC k (TensorCatC.vect k) A}
    (hM : M.IsLeftRegular) (hN : N.IsLeftRegular) :
    ∃ f : M ⟶ N, f.toFunctor.IsEquivalence := by
  obtain ⟨e, _, he⟩ := hM
  obtain ⟨e', _, he'⟩ := hN
  let _ := inverseLeftLinear (C := A.carrier) e'
  let _ := leftLinearComp (C := A.carrier) e.functor e'.inverse
  obtain ⟨f, hf⟩ := exists_hom_of_leftLinear (e.functor ⋙ e'.inverse)
    (he.comp (he'.inverse e'))
  exact ⟨f, hf ▸ inferInstance⟩

end BimodCatC

end HigherFusion
