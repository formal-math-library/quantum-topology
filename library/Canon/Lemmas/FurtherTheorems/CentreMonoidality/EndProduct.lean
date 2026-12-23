/-
The product of two categories of bimodule endofunctors is monoidal.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductMap
import Canon.TensorCat.FinBimodEnd

/-!
# The product of endofunctor categories

Let `E` present `P` as the external product of `M` and `N`, and let every pair of bimodule
endofunctors of `M` and `N` have a product `F ⊠ G`. Then `(F, G) ↦ F ⊠ G` is a monoidal functor
`Fun(M, M) × Fun(N, N) ⥤ Fun(P, P)`, bilinear on morphisms.

* `FurtherTheorems.CentreMonoidality.endProduct`: the functor;
* `FurtherTheorems.CentreMonoidality.endProductMonoidal`: its monoidal structure.
-/

noncomputable section

open CategoryTheory Bicategory TensorCat SubThreeCat

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} {E : FinBimodCat.ExternalProduct M N TA TB P}
  (h : ∀ (F : M ⟶ M) (G : N ⟶ N), ∃ H : P ⟶ P, IsProductFunctor E E F G H)

/-- A product of two bimodule endofunctors. -/
def endProd (F : M ⟶ M) (G : N ⟶ N) : P ⟶ P :=
  (h F G).choose

/-- The isomorphisms `(F ⊠ G) (m ⊠ n) ≅ F m ⊠ G n`. -/
def endProdComparison (F : M ⟶ M) (G : N ⟶ N) : ProductComparison E E F G (endProd h F G) :=
  (h F G).choose_spec.choose

/-- The isomorphisms `(F ⊠ G) (m ⊠ n) ≅ F m ⊠ G n` present `F ⊠ G` as a product. -/
theorem isProductVia_endProd (F : M ⟶ M) (G : N ⟶ N) :
    IsProductVia E E F G (endProd h F G) (endProdComparison h F G) :=
  (h F G).choose_spec.choose_spec

/-- The functor `(F, G) ↦ F ⊠ G` on pairs of bimodule endofunctors. -/
def endProduct : M.endCat × N.endCat ⥤ P.endCat where
  obj x := MonoidalOpposite.mop (endProd h x.1.unmop x.2.unmop)
  map {x y} f := Quiver.Hom.mop (productMap (isProductVia_endProd h x.1.unmop x.2.unmop)
    (isProductVia_endProd h y.1.unmop y.2.unmop) f.1.unmop f.2.unmop)
  map_id _ := congrArg Quiver.Hom.mop (productMap_id _)
  map_comp {_ y _} _ _ := congrArg Quiver.Hom.mop
    (productMap_comp _ (isProductVia_endProd h y.1.unmop y.2.unmop) _ _ _ _ _).symm

/-- The composite of two products is the product of the composites. -/
def endProdTensor (F F' : M ⟶ M) (G G' : N ⟶ N) :
    endProd h F G ≫ endProd h F' G' ≅ endProd h (F ≫ F') (G ≫ G') :=
  productIso (isProductVia_comp (isProductVia_endProd h F G) (isProductVia_endProd h F' G'))
    (isProductVia_endProd h _ _) (Iso.refl _) (Iso.refl _)

/-- The identity is the product of the identities. -/
def endProdUnit : 𝟙 P ≅ endProd h (𝟙 M) (𝟙 N) :=
  productIso (isProductVia_id E) (isProductVia_endProd h _ _) (Iso.refl _) (Iso.refl _)

section Laws

variable {F F' F₁ : M ⟶ M} {G G' G₁ : N ⟶ N}

/-- The comparison of composites is natural in the functors applied last. -/
theorem whiskerLeft_endProdTensor (α : F ⟶ F') (β : G ⟶ G') :
    endProd h F₁ G₁ ◁ productMap (isProductVia_endProd h F G) (isProductVia_endProd h F' G') α β ≫
        (endProdTensor h F₁ F' G₁ G').hom =
      (endProdTensor h F₁ F G₁ G).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _) (F₁ ◁ α) (G₁ ◁ β) := by
  rw [whiskerLeft_productMap (isProductVia_endProd h F₁ G₁), endProdTensor, endProdTensor,
    productIso_hom, productIso_hom, productMap_comp, productMap_comp]
  simp

/-- The comparison of composites is natural in the functors applied first. -/
theorem whiskerRight_endProdTensor (α : F ⟶ F') (β : G ⟶ G') :
    productMap (isProductVia_endProd h F G) (isProductVia_endProd h F' G') α β ▷ endProd h F₁ G₁ ≫
        (endProdTensor h F' F₁ G' G₁).hom =
      (endProdTensor h F F₁ G G₁).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _) (α ▷ F₁) (β ▷ G₁) := by
  rw [whiskerRight_productMap _ _ (isProductVia_endProd h F₁ G₁), endProdTensor, endProdTensor,
    productIso_hom, productIso_hom, productMap_comp, productMap_comp]
  simp

/-- The comparison of composites is associative. -/
theorem endProdTensor_associator :
    endProd h F G ◁ (endProdTensor h F' F₁ G' G₁).hom ≫
        (endProdTensor h F (F' ≫ F₁) G (G' ≫ G₁)).hom ≫
          productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _) (α_ F F' F₁).inv
            (α_ G G' G₁).inv =
      (α_ (endProd h F G) (endProd h F' G') (endProd h F₁ G₁)).inv ≫
        (endProdTensor h F F' G G').hom ▷ endProd h F₁ G₁ ≫
          (endProdTensor h (F ≫ F') F₁ (G ≫ G') G₁).hom := by
  rw [associator_eq_productIso (isProductVia_endProd h F G) (isProductVia_endProd h F' G')
    (isProductVia_endProd h F₁ G₁)]
  simp only [endProdTensor, productIso_hom, productIso_inv]
  rw [whiskerLeft_productMap (isProductVia_endProd h F G),
    whiskerRight_productMap _ _ (isProductVia_endProd h F₁ G₁), productMap_comp, productMap_comp,
    productMap_comp, productMap_comp]
  simp

/-- The comparison of composites is compatible with the right unitors. -/
theorem endProdTensor_rightUnitor :
    endProd h F G ◁ (endProdUnit h).hom ≫ (endProdTensor h F (𝟙 M) G (𝟙 N)).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _) (ρ_ F).hom (ρ_ G).hom =
      (ρ_ (endProd h F G)).hom := by
  rw [rightUnitor_eq_productIso (isProductVia_endProd h F G)]
  simp only [endProdTensor, endProdUnit, productIso_hom]
  rw [whiskerLeft_productMap (isProductVia_endProd h F G), productMap_comp, productMap_comp]
  simp

/-- The comparison of composites is compatible with the left unitors. -/
theorem endProdTensor_leftUnitor :
    (endProdUnit h).hom ▷ endProd h F G ≫ (endProdTensor h (𝟙 M) F (𝟙 N) G).hom ≫
        productMap (isProductVia_endProd h _ _) (isProductVia_endProd h _ _) (λ_ F).hom (λ_ G).hom =
      (λ_ (endProd h F G)).hom := by
  rw [leftUnitor_eq_productIso (isProductVia_endProd h F G)]
  simp only [endProdTensor, endProdUnit, productIso_hom]
  rw [whiskerRight_productMap _ _ (isProductVia_endProd h F G), productMap_comp, productMap_comp]
  simp

end Laws

/-- The functor `(F, G) ↦ F ⊠ G` is monoidal for the componentwise tensor product. -/
@[instance_reducible]
def endProductMonoidal : (endProduct h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (endProdUnit h).mop
      μIso := fun x y => (endProdTensor h y.1.unmop x.1.unmop y.2.unmop x.2.unmop).mop
      μIso_hom_natural_left := fun _ _ => congrArg Quiver.Hom.mop (whiskerLeft_endProdTensor h _ _)
      μIso_hom_natural_right := fun _ _ =>
        congrArg Quiver.Hom.mop (whiskerRight_endProdTensor h _ _)
      associativity := fun _ _ _ => congrArg Quiver.Hom.mop (endProdTensor_associator h)
      left_unitality := fun _ => congrArg Quiver.Hom.mop (endProdTensor_rightUnitor h).symm
      right_unitality := fun _ => congrArg Quiver.Hom.mop (endProdTensor_leftUnitor h).symm }

end FurtherTheorems.CentreMonoidality
