/-
Products of bimodule functors between external products of bimodule categories.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseBimoduleHom
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.LinearPrecomp
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.ProductAssociativeEquivalence
import Canon.TensorCat.TC.Subcategory

/-!
# Products of bimodule functors

* `FurtherTheorems.CentreMonoidality.exists_isProductFunctor`: two bimodule functors `F` and `G` have a
  product `F ⊠ G` between external products of their sources and of their targets.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' : FinBimodCat k A B}

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory prodLeftLinear
  prodRightLinear

/-- Two bimodule functors have a product between external products of their sources and of their
targets. -/
theorem exists_isProductFunctor (hA : IsRexDense k TA.functor) (hB : IsRexDense k TB.functor)
    (E : FinBimodCat.ExternalProduct M N TA TB P)
    (hE : IsRexDense k (Functor.uncurry.obj E.functor))
    (E' : FinBimodCat.ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : P ⟶ P', SubThreeCat.IsProductFunctor E E' F G H := by
  obtain ⟨Φ, hΦ, ⟨θ⟩⟩ := E.isDeligneTensorProduct.exists_comp_iso P'.isFiniteAbelian.abelian
    (E'.isDeligneTensorProduct.isRightExactBilinear.precomp F.isRightExactLinear
      G.isRightExactLinear)
  let ι : Functor.uncurry.obj E.functor ⋙ Φ ≅
      F.toFunctor.prod G.toFunctor ⋙ Functor.uncurry.obj E'.functor :=
    NatIso.ofComponents (fun x => (θ.app x.1).app x.2) fun {x y} f => by
      have h₁ := congrArg (fun t => t.app x.2) (θ.hom.naturality f.1)
      have h₂ := (θ.hom.app y.1).naturality f.2
      change Φ.map ((E.functor.map f.1).app x.2) ≫ (θ.hom.app y.1).app x.2 =
        (θ.hom.app x.1).app x.2 ≫ (E'.functor.map (F.toFunctor.map f.1)).app
          (G.toFunctor.obj x.2) at h₁
      change Φ.map ((E.functor.obj y.1).map f.2) ≫ (θ.hom.app y.1).app y.2 =
        (θ.hom.app y.1).app x.2 ≫ (E'.functor.obj (F.toFunctor.obj y.1)).map
          (G.toFunctor.map f.2) at h₂
      change Φ.map ((E.functor.map f.1).app x.2 ≫ (E.functor.obj y.1).map f.2) ≫
          (θ.hom.app y.1).app y.2 =
        (θ.hom.app x.1).app x.2 ≫ (E'.functor.map (F.toFunctor.map f.1)).app
          (G.toFunctor.obj x.2) ≫ (E'.functor.obj (F.toFunctor.obj y.1)).map (G.toFunctor.map f.2)
      rw [Φ.map_comp, Category.assoc, h₂, reassoc_of% h₁]
  have hK : IsBilinearOver (leftLinearPrecomp (F.toFunctor.prod G.toFunctor) E'.leftLinearOver)
      (rightLinearPrecomp (F.toFunctor.prod G.toFunctor) E'.rightLinearOver) :=
    isBilinearOver_precomp _ (fun x y z => Prod.ext (F.middle x.1 y.1 z.1) (G.middle x.2 y.2 z.2))
      E'.isBilinearOver
  obtain ⟨_, _, hmid, hl, hr⟩ := exists_bimodule_structure hA hB hE hΦ E.isBilinearOver
    (isBilinearOver_ofNatIso hK ι)
  let H : P ⟶ P' := { toFunctor := Φ, isRightExactLinear := hΦ, middle := hmid }
  refine ⟨H, fun m n => ι.app (m, n), fun f g => ι.hom.naturality (Prod.mkHom f g),
    fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · have h : Φ.map (E.leftIso a₁ a₂ m n).hom ≫
          δₗ Φ (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) =
        ι.hom.app (a₁ ⊙ₗ m, a₂ ⊙ₗ n) ≫
          (((E'.functor.map (δₗ F.toFunctor a₁ m)).app (G.toFunctor.obj (a₂ ⊙ₗ n)) ≫
            (E'.functor.obj (a₁ ⊙ₗ F.toFunctor.obj m)).map (δₗ G.toFunctor a₂ n)) ≫
            (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ ι.inv.app (m, n) := hl (a₁, a₂) (m, n)
    have h' : (TA.functor.obj (a₁, a₂) ⊴ₗ ι.inv.app (m, n)) ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ ι.hom.app (m, n) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_app,
        MonoidalLeftAction.actionHomRight_id]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    simp only [Category.assoc]
    erw [h', Category.comp_id]
    rfl
  · have h : Φ.map (E.rightIso m n b₁ b₂).hom ≫
          δᵣ Φ ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) =
        ι.hom.app (m ⊙ᵣ b₁, n ⊙ᵣ b₂) ≫
          (((E'.functor.map (δᵣ F.toFunctor m b₁)).app (G.toFunctor.obj (n ⊙ᵣ b₂)) ≫
            (E'.functor.obj (F.toFunctor.obj m ⊙ᵣ b₁)).map (δᵣ G.toFunctor n b₂)) ≫
            (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom) ≫
          ι.inv.app (m, n) ⊵ᵣ TB.functor.obj (b₁, b₂) := hr (m, n) (b₁, b₂)
    have h' : (ι.inv.app (m, n) ⊵ᵣ TB.functor.obj (b₁, b₂)) ≫
        ι.hom.app (m, n) ⊵ᵣ TB.functor.obj (b₁, b₂) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id_app,
        MonoidalRightAction.id_actionHomLeft]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    simp only [Category.assoc]
    erw [h', Category.comp_id]
    rfl

end FurtherTheorems.CentreMonoidality
