import Canon.Lemmas.InfinityCat.ProductAdjunction
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# Exterior products of adjunctions

Let `j : U × U' ⟶ T'` and `P : A × B ⟶ T` be tensor products of presentable stable
infinity-categories, `F ⊣ G` and `F' ⊣ G'` adjunctions between their factors in colimit-preserving
functors, and `f : T' ⟶ T` a colimit-preserving functor with a square `j ≫ f ≅ (F × F') ≫ P`.
Then `f` has a colimit-preserving right adjoint, and at an exterior product `P (x, y)` its counit
is the square at `(G x, G' y)` followed by the exterior product of the two counits.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2.

## Main results

* `InfinityCat.IsStableTensorProduct.exists_pairAdjunction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

open TwoCells (timesQCat tensorMap app)
open LocalizationExistence (pairEdge)

/-- Composing with a product of two colimit-preserving functors keeps the preservation of
colimits in each variable. -/
theorem PreservesColimitsInEachVariable.tensorHom_comp_of_quasicategory {X X' Y Y' Z : SSet.{u}} [Quasicategory Z]
    {G : X' ⊗ Y' ⟶ Z} (hG : PreservesColimitsInEachVariable.{w} G) {φ : X ⟶ X'}
    (hφ : SSet.PreservesSmallColimits.{w} φ) {ψ : Y ⟶ Y'}
    (hψ : SSet.PreservesSmallColimits.{w} ψ) :
    PreservesColimitsInEachVariable.{w} ((φ ⊗ₘ ψ) ≫ G) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact (hG.whiskerLeft_comp hψ).whiskerRight_comp hφ

/-- **Exterior products of adjunctions.** -/
theorem IsStableTensorProduct.exists_pairAdjunction {U U' A B T' T : SSet.QCat.{u}}
    {j : timesQCat U U' ⟶ T'} {P : timesQCat A B ⟶ T}
    (hj : IsStableTensorProduct.{w} (C := U.obj) (D := U'.obj) j.hom)
    (hP : IsStableTensorProduct.{w} (C := A.obj) (D := B.obj) P.hom) {F : U ⟶ A} {G : A ⟶ U}
    {F' : U' ⟶ B} {G' : B ⟶ U'} (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (hG : SSet.PreservesSmallColimits.{w} G.hom)
    (hG' : SSet.PreservesSmallColimits.{w} G'.hom) {f : T' ⟶ T}
    (hf : SSet.PreservesSmallColimits.{w} f.hom) (α : j ≫ f ≅ tensorMap F F' ≫ P) :
    ∃ (g : T ⟶ T') (a : Bicategory.Adjunction f g) (β : P ≫ g ≅ tensorMap G G' ≫ j),
      SSet.PreservesSmallColimits.{w} g.hom ∧ ∀ (x : A.obj _⦋0⦌) (y : B.obj _⦋0⦌),
        app a.counit (P.hom.app _ (x, y)) =
          (HoCat.functor f).map (app β.hom (x, y)) ≫ app α.hom (G.hom.app _ x, G'.hom.app _ y) ≫
            (HoCat.functor P).map (Truncated.HomotopyCategory.homMk (pairEdge
              (TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 A) adj.counit adj.ι₀_counit adj.ι₁_counit x)
              (TwoCells.componentEdge (f := G' ≫ F') (g := 𝟙 B) adj'.counit adj'.ι₀_counit
                adj'.ι₁_counit y)).toTruncated) := by
  obtain ⟨a₀, ha₀⟩ := TwoCells.exists_tensorAdjunction adj adj'
  obtain ⟨⟨_, hTp'⟩, hTs', hjc, -⟩ := id hj
  obtain ⟨⟨_, hTp⟩, hTs, -, -⟩ := id hP
  obtain ⟨g, hg, eg⟩ := exists_extension hP hTp' hTs' (hjc.tensorHom_comp_of_quasicategory hG hG')
  obtain ⟨β⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent
    (f := P ≫ g) (g := tensorMap G G' ≫ j) eg
  obtain ⟨a, -, hε⟩ := a₀.exists_extension_counit α β
    (bijective_whiskerLeft hj hTp' hTs' (PresentableObj.preservesSmallColimits_id _)
      (PresentableObj.preservesSmallColimits_comp hf hg)).2
    (bijective_whiskerLeft hP hTp hTs (PresentableObj.preservesSmallColimits_comp hg hf)
      (PresentableObj.preservesSmallColimits_id _)).2
    (bijective_whiskerLeft hj hTp hTs hf hf).1 (bijective_whiskerLeft hP hTp' hTs' hg hg).1
  refine ⟨g, a, β, hg, fun x y => ?_⟩
  let v : (timesQCat A B).obj _⦋0⦌ := (x, y)
  refine ((TwoCells.app_whiskerLeft P a.counit v).symm.trans (congrArg (app · v)
    (hε.trans (Bicategory.Adjunction.extensionCounit_eq a₀ α β)))).trans ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.app_associator_inv P g f v) rfl).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine congrArg₂ (· ≫ ·) (TwoCells.app_whiskerRight β.hom f v) ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.app_associator_hom (tensorMap G G') j f v) rfl).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine congrArg₂ (· ≫ ·) (TwoCells.app_whiskerLeft (tensorMap G G') α.hom v) ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.app_associator_inv (tensorMap G G') (tensorMap F F') P v)
    rfl).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.app_whiskerRight a₀.counit P v) rfl).trans ?_
  refine (congrArg₂ (· ≫ ·) (congrArg (HoCat.functor P).map (ha₀ x y)) ?_).trans (Category.comp_id _)
  refine (TwoCells.app_comp _ _ v).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.app_leftUnitor_hom P v)
    (TwoCells.app_rightUnitor_inv P v)).trans ?_
  exact Category.comp_id _

end InfinityCat
