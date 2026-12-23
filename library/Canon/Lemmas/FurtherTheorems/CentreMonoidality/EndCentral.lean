/-
The product of endofunctor categories is compatible with the functors to the centres.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentralPair
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.EndProduct

/-!
# Products of endofunctors and central objects

Let `E` present `P` as the product of the bimodule categories `M` and `N`, and let every pair of
bimodule endofunctors of `M` and `N` have a product. The monoidal functor
`Fun(M, M) × Fun(N, N) ⥤ Fun(P, P)` takes the endofunctors of central objects `x₁`, `y₁` and `x₂`,
`y₂` to the endofunctor of `x₁ ⊠ x₂`, `y₁ ⊠ y₂`, compatibly with the morphisms, the monoidal
structures and the half-braidings.

* `FurtherTheorems.CentreMonoidality.centralPairIso`: the isomorphism;
* `.centralPairIso_naturality`, `.μ_comp_centralPairIso`, `.ε_comp_centralPairIso`,
  `.centralPairIso_comp_halfBraiding`: its compatibilities.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TensorCat SubThreeCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (E : FinBimodCat.ExternalProduct M N TA TB P)
  (h : ∀ (F : M ⟶ M) (G : N ⟶ N), ∃ H : P ⟶ P, IsProductFunctor E E F G H)
  (hTA : IsDeligneProduct k TA.functor) (hTB : IsDeligneProduct k TB.functor)

/-- The endofunctor of a pair of central objects on each side is the product of the endofunctors of
their components. -/
def centralPairIso (x₁ : DrinfeldCenter A₁.carrier) (x₂ : DrinfeldCenter A₂.carrier)
    (y₁ : DrinfeldCenter B₁.carrier) (y₂ : DrinfeldCenter B₂.carrier) :
    (endProduct h).obj ((DrinfeldCenter.forget M.endCat).obj (M.endCentreFunctor.obj (x₁, y₁)),
        (DrinfeldCenter.forget N.endCat).obj (N.endCentreFunctor.obj (x₂, y₂))) ≅
      (DrinfeldCenter.forget P.endCat).obj (P.endCentreFunctor.obj
        ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂),
          (DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))) :=
  (productIso (isProductVia_endProd h (centralEnd M x₁ y₁) (centralEnd N x₂ y₂))
    (isProductVia_central E hTA hTB x₁ x₂ y₁ y₂) (Iso.refl _) (Iso.refl _)).mop

section Naturality

variable {x₁ x₁' : DrinfeldCenter A₁.carrier} {x₂ x₂' : DrinfeldCenter A₂.carrier}
  {y₁ y₁' : DrinfeldCenter B₁.carrier} {y₂ y₂' : DrinfeldCenter B₂.carrier}

/-- The isomorphism is natural in the central objects. -/
theorem centralPairIso_naturality (f₁ : x₁ ⟶ x₁') (f₂ : x₂ ⟶ x₂') (g₁ : y₁ ⟶ y₁')
    (g₂ : y₂ ⟶ y₂') :
    (endProduct h).map (Prod.mkHom
        ((DrinfeldCenter.forget M.endCat).map (M.endCentreFunctor.map (Prod.mkHom f₁ g₁)))
        ((DrinfeldCenter.forget N.endCat).map (N.endCentreFunctor.map (Prod.mkHom f₂ g₂)))) ≫
          (centralPairIso E h hTA hTB x₁' x₂' y₁' y₂').hom =
      (centralPairIso E h hTA hTB x₁ x₂ y₁ y₂).hom ≫
        (DrinfeldCenter.forget P.endCat).map (P.endCentreFunctor.map (Prod.mkHom
          ((DrinfeldCenter.pairFunctor hTA).map (Prod.mkHom f₁ f₂))
          ((DrinfeldCenter.pairFunctor hTB).map (Prod.mkHom g₁ g₂)))) := by
  have h₁ : productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _)
        (centralMap M f₁ g₁) (centralMap N f₂ g₂) ≫
          productMap (isProductVia_endProd h _ _) (isProductVia_central E hTA hTB x₁' x₂' y₁' y₂')
            (𝟙 _) (𝟙 _) =
      productMap (isProductVia_endProd h _ _) (isProductVia_central E hTA hTB x₁ x₂ y₁ y₂)
          (𝟙 _) (𝟙 _) ≫
        centralMap P ((DrinfeldCenter.pairFunctor hTA).map (Prod.mkHom f₁ f₂))
          ((DrinfeldCenter.pairFunctor hTB).map (Prod.mkHom g₁ g₂)) := by
    rw [eq_productMap (isProductTransformation_centralMap E hTA hTB f₁ f₂ g₁ g₂), productMap_comp,
      productMap_comp]
    simp
  exact congrArg Quiver.Hom.mop h₁

end Naturality

section Tensor

variable (x₁ x₁' : DrinfeldCenter A₁.carrier) (x₂ x₂' : DrinfeldCenter A₂.carrier)
  (y₁ y₁' : DrinfeldCenter B₁.carrier) (y₂ y₂' : DrinfeldCenter B₂.carrier)

attribute [local instance] endProductMonoidal

/-- The isomorphism is compatible with the tensorators. -/
theorem μ_comp_centralPairIso :
    μ (endProduct h)
        ((DrinfeldCenter.forget M.endCat).obj (M.endCentreFunctor.obj (x₁, y₁)),
          (DrinfeldCenter.forget N.endCat).obj (N.endCentreFunctor.obj (x₂, y₂)))
        ((DrinfeldCenter.forget M.endCat).obj (M.endCentreFunctor.obj (x₁', y₁')),
          (DrinfeldCenter.forget N.endCat).obj (N.endCentreFunctor.obj (x₂', y₂'))) ≫
      (endProduct h).map (Prod.mkHom
        ((DrinfeldCenter.forget M.endCat).map (μ M.endCentreFunctor (x₁, y₁) (x₁', y₁')))
        ((DrinfeldCenter.forget N.endCat).map (μ N.endCentreFunctor (x₂, y₂) (x₂', y₂')))) ≫
          (centralPairIso E h hTA hTB (x₁ ⊗ x₁') (x₂ ⊗ x₂') (y₁ ⊗ y₁') (y₂ ⊗ y₂')).hom =
      ((centralPairIso E h hTA hTB x₁ x₂ y₁ y₂).hom ⊗ₘ
          (centralPairIso E h hTA hTB x₁' x₂' y₁' y₂').hom) ≫
        (DrinfeldCenter.forget P.endCat).map (μ P.endCentreFunctor
            ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂),
              (DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
            ((DrinfeldCenter.pairFunctor hTA).obj (x₁', x₂'),
              (DrinfeldCenter.pairFunctor hTB).obj (y₁', y₂')) ≫
          P.endCentreFunctor.map (Prod.mkHom
            (μ (DrinfeldCenter.pairFunctor hTA) (x₁, x₂) (x₁', x₂'))
            (μ (DrinfeldCenter.pairFunctor hTB) (y₁, y₂) (y₁', y₂')))) := by
  have h₁ : (endProdTensor h (centralEnd M x₁' y₁') (centralEnd M x₁ y₁) (centralEnd N x₂' y₂')
          (centralEnd N x₂ y₂)).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _)
          (centralTensor M x₁ x₁' y₁ y₁') (centralTensor N x₂ x₂' y₂ y₂') ≫
          productMap (isProductVia_endProd h _ _)
            (isProductVia_central E hTA hTB (x₁ ⊗ x₁') (x₂ ⊗ x₂') (y₁ ⊗ y₁') (y₂ ⊗ y₂'))
            (𝟙 _) (𝟙 _) =
      (Bicategory.whiskerRight (productMap (isProductVia_endProd h _ _)
            (isProductVia_central E hTA hTB x₁' x₂' y₁' y₂') (𝟙 _) (𝟙 _))
          (endProd h (centralEnd M x₁ y₁) (centralEnd N x₂ y₂)) ≫
        Bicategory.whiskerLeft (centralEnd P ((DrinfeldCenter.pairFunctor hTA).obj (x₁', x₂'))
              ((DrinfeldCenter.pairFunctor hTB).obj (y₁', y₂')))
          (productMap (isProductVia_endProd h _ _) (isProductVia_central E hTA hTB x₁ x₂ y₁ y₂)
            (𝟙 _) (𝟙 _))) ≫
        centralTensor P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
            ((DrinfeldCenter.pairFunctor hTA).obj (x₁', x₂'))
            ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
            ((DrinfeldCenter.pairFunctor hTB).obj (y₁', y₂')) ≫
          centralMap P (μ (DrinfeldCenter.pairFunctor hTA) (x₁, x₂) (x₁', x₂'))
            (μ (DrinfeldCenter.pairFunctor hTB) (y₁, y₂) (y₁', y₂')) := by
    rw [eq_productMap (isProductTransformation_centralTensor E hTA hTB x₁ x₁' x₂ x₂' y₁ y₁' y₂ y₂'),
      whiskerLeft_productMap (isProductVia_central E hTA hTB x₁' x₂' y₁' y₂'),
      whiskerRight_productMap _ _ (isProductVia_endProd h _ _),
      productMap_comp, productMap_comp, endProdTensor, productIso_hom, productMap_comp,
      productMap_comp]
    simp
  exact congrArg Quiver.Hom.mop h₁

/-- The isomorphism is compatible with the unit constraints. -/
theorem ε_comp_centralPairIso :
    ε (endProduct h) ≫ (endProduct h).map (Prod.mkHom
        ((DrinfeldCenter.forget M.endCat).map (ε M.endCentreFunctor))
        ((DrinfeldCenter.forget N.endCat).map (ε N.endCentreFunctor))) ≫
          (centralPairIso E h hTA hTB (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _)).hom =
      (DrinfeldCenter.forget P.endCat).map (ε P.endCentreFunctor ≫
        P.endCentreFunctor.map (Prod.mkHom (ε (DrinfeldCenter.pairFunctor hTA))
          (ε (DrinfeldCenter.pairFunctor hTB)))) := by
  have h₁ : (endProdUnit h).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _)
          (centralUnit M) (centralUnit N) ≫
          productMap (isProductVia_endProd h _ _)
            (isProductVia_central E hTA hTB (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _)) (𝟙 _) (𝟙 _) =
      centralUnit P ≫ centralMap P (ε (DrinfeldCenter.pairFunctor hTA))
        (ε (DrinfeldCenter.pairFunctor hTB)) := by
    rw [eq_productMap (isProductTransformation_centralUnit E hTA hTB), endProdUnit, productIso_hom,
      productMap_comp, productMap_comp]
    simp
  exact congrArg Quiver.Hom.mop h₁

/-- Under the isomorphism the half-braiding at a product of endofunctors is the pair of the
half-braidings. -/
theorem centralPairIso_comp_halfBraiding (F : M.endCat) (G : N.endCat) :
    (centralPairIso E h hTA hTB x₁ x₂ y₁ y₂).hom ▷ (endProduct h).obj (F, G) ≫
        (DrinfeldCenter.halfBraiding (P.endCentreFunctor.obj
          ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂),
            (DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))) ((endProduct h).obj (F, G))).hom =
      μ (endProduct h)
          ((DrinfeldCenter.forget M.endCat).obj (M.endCentreFunctor.obj (x₁, y₁)),
            (DrinfeldCenter.forget N.endCat).obj (N.endCentreFunctor.obj (x₂, y₂))) (F, G) ≫
        (endProduct h).map (Prod.mkHom
          (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (x₁, y₁)) F).hom
          (DrinfeldCenter.halfBraiding (N.endCentreFunctor.obj (x₂, y₂)) G).hom) ≫
          δ (endProduct h) (F, G)
            ((DrinfeldCenter.forget M.endCat).obj (M.endCentreFunctor.obj (x₁, y₁)),
              (DrinfeldCenter.forget N.endCat).obj (N.endCentreFunctor.obj (x₂, y₂))) ≫
            (endProduct h).obj (F, G) ◁ (centralPairIso E h hTA hTB x₁ x₂ y₁ y₂).hom := by
  let F' := (FinBimodCat.endCat.toHom M).obj F
  let G' := (FinBimodCat.endCat.toHom N).obj G
  have h₁ : Bicategory.whiskerLeft (endProd h F' G')
          (productMap (isProductVia_endProd h _ _) (isProductVia_central E hTA hTB x₁ x₂ y₁ y₂)
            (𝟙 _) (𝟙 _)) ≫
        centralExchange P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
          ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂)) (endProd h F' G') =
      (endProdTensor h F' (centralEnd M x₁ y₁) G' (centralEnd N x₂ y₂)).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _)
          (centralExchange M x₁ y₁ F') (centralExchange N x₂ y₂ G') ≫
          (endProdTensor h (centralEnd M x₁ y₁) F' (centralEnd N x₂ y₂) G').inv ≫
            Bicategory.whiskerRight (productMap (isProductVia_endProd h _ _)
              (isProductVia_central E hTA hTB x₁ x₂ y₁ y₂) (𝟙 _) (𝟙 _))
              (endProd h F' G') := by
    rw [eq_productMap (isProductTransformation_centralExchange E hTA hTB x₁ x₂ y₁ y₂
        (isProductVia_endProd h F' G')),
      whiskerLeft_productMap (isProductVia_endProd h _ _),
      whiskerRight_productMap _ _ (isProductVia_endProd h _ _), productMap_comp, endProdTensor,
      endProdTensor, productIso_hom, productIso_inv, productMap_comp, productMap_comp,
      productMap_comp]
    simp
  exact congrArg Quiver.Hom.mop h₁

end Tensor

end FurtherTheorems.CentreMonoidality
