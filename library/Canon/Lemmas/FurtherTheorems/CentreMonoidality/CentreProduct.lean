/-
The centre of a Deligne product of indecomposable multifusion categories.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreProduct

/-!
# The centre of `C ⊠ D`

Let a monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two indecomposable
multifusion categories over an algebraically closed field of characteristic zero. A pair of
central objects of `C` and `D` gives a central object of `E` (`DrinfeldCenter.pairFunctor`).

* `FurtherTheorems.CentreMonoidality.isFusion_center`: the centre of `E` is a fusion category.
* `FurtherTheorems.CentreMonoidality.isDeligneProduct_pairFunctor`: it is the Deligne product of the
  centres of `C` and `D`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u₁ u₂ u₃

namespace FurtherTheorems.CentreMonoidality

open DrinfeldCenter (pairFunctor forget)

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]
  {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The functor between the centres is linear in the first variable. -/
theorem pairFunctor_map_smul_left {X X' : DrinfeldCenter C} {Y Y' : DrinfeldCenter D} (r : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (pairFunctor hT).map (Prod.mkHom (r • f) g) = r • (pairFunctor hT).map (Prod.mkHom f g) :=
  DrinfeldCenter.hom_ext (by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((forget C).obj X) ((forget C).obj X')
      ((forget D).obj Y) ((forget D).obj Y')
    exact ((he _ _).symm.trans ((congrArg e (TensorProduct.smul_tmul' r
      ((forget C).map f) ((forget D).map g)).symm).trans (e.map_smul r _))).trans
        (congrArg (r • ·) (he _ _)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The functor between the centres is linear in the second variable. -/
theorem pairFunctor_map_smul_right {X X' : DrinfeldCenter C} {Y Y' : DrinfeldCenter D} (r : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (pairFunctor hT).map (Prod.mkHom f (r • g)) = r • (pairFunctor hT).map (Prod.mkHom f g) :=
  DrinfeldCenter.hom_ext (by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((forget C).obj X) ((forget C).obj X')
      ((forget D).obj Y) ((forget D).obj Y')
    exact ((he _ _).symm.trans ((congrArg e ((TensorProduct.mk k _ _ ((forget C).map f)).map_smul r
      ((forget D).map g))).trans (e.map_smul r _))).trans (congrArg (r • ·) (he _ _)))

variable [IsAlgClosed k] [IsMultifusion k C] [IsMultifusion k D]

include hT in
/-- The centre of a Deligne product of two indecomposable multifusion categories is a fusion
category. -/
theorem isFusion_center (hC : MonoidalCategory.IsIndecomposable C)
    (hD : MonoidalCategory.IsIndecomposable D) [CharZero k] : IsFusion k (DrinfeldCenter E) := by
  have := hT.isMultifusion
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
  obtain ⟨V, S, hV⟩ := exists_simple_retract_unit k hD.1
  have : Simple (T.obj (U, V)) := hT.simple_obj_multifusion
  exact Column.isFusion_center k (prodRetract T R S)
    (hT.exists_mem_prodRetract R S (Column.exists_mem_of_isIndecomposable k R hC)
      (Column.exists_mem_of_isIndecomposable k S hD))

/-- **The centre of a product is the product of the centres.** For two indecomposable multifusion
categories the pairs of central objects exhibit the centre of their Deligne product as the Deligne
product of the two centres. -/
theorem isDeligneProduct_pairFunctor [CharZero k] (hC : MonoidalCategory.IsIndecomposable C)
    (hD : MonoidalCategory.IsIndecomposable D) : IsDeligneProduct k (pairFunctor hT) := by
  have := hT.isMultifusion
  have hC1 := isFusion_center_of_isIndecomposable k hC
  have hD1 := isFusion_center_of_isIndecomposable k hD
  have hE1 := isFusion_center hT hC hD
  have hdim := hT.FPdimCat_center_eq_mul_of_isIndecomposable hC hD
  have hC2 := hasTrivialMugerCenter_center_of_isIndecomposable k hC
  have hD2 := hasTrivialMugerCenter_center_of_isIndecomposable k hD
  let F := pairFunctor hT
  have hF : IsProdBraided F := DrinfeldCenter.isProdBraided_pairFunctor hT
  have : Fact (IsProdBraided F) := ⟨hF⟩
  have : (fstFunctor F).Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.pairFunctor_map_add_left hT f g (𝟙 _)⟩
  have : (fstFunctor F).Linear k := ⟨fun f r => pairFunctor_map_smul_left hT r f (𝟙 _)⟩
  have : (sndFunctor F).Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.pairFunctor_map_add_right hT (𝟙 _) f g⟩
  have : (sndFunctor F).Linear k := ⟨fun f r => pairFunctor_map_smul_right hT r (𝟙 _) f⟩
  refine ((isDeligneProduct_of_FPdimCat_eq_mul k (fstFunctor F) (sndFunctor F) hC2 hD2
    (fun X Y => PrTensorLemmas.centralize_sectL_sectR hF X Y) hdim).1).of_natIso ?_
  refine NatIso.ofComponents (fun x => Functor.Monoidal.μIso F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≪≫
    F.mapIso (Iso.prod (ρ_ x.1) (λ_ x.2))) fun {x y} f => ?_
  change (F.map (Prod.mkHom f.1 (𝟙 _)) ⊗ₘ F.map (Prod.mkHom (𝟙 _) f.2)) ≫
      μ F (y.1, 𝟙_ _) (𝟙_ _, y.2) ≫ F.map (Prod.mkHom (ρ_ y.1).hom (λ_ y.2).hom) =
    (μ F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≫ F.map (Prod.mkHom (ρ_ x.1).hom (λ_ x.2).hom)) ≫ F.map f
  rw [μ_natural_assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2
  exact Prod.hom_ext (by simp) (by simp)

end FurtherTheorems.CentreMonoidality
