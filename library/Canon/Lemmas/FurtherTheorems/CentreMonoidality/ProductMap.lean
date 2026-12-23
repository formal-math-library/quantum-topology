/-
The product of two bimodule transformations as an operation.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductCalculus

/-!
# The product of two bimodule transformations

* `FurtherTheorems.CentreMonoidality.productMap`: the transformation `α ⊠ β` between given products of
  functors, with its components `productMap_app_comp`;
* `FurtherTheorems.CentreMonoidality.productMap_comp`, `.productMap_id`, `.whiskerLeft_productMap`,
  `.whiskerRight_productMap`, `.associator_eq_productIso`, `.rightUnitor_eq_productIso`,
  `.leftUnitor_eq_productIso`: products are compatible with composition of transformations and of
  functors.
-/

noncomputable section

open CategoryTheory Bicategory TensorCat SubThreeCat

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' M'' M₃ : FinBimodCat k A₁ B₁} {N N' N'' N₃ : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' P'' P₃ : FinBimodCat k A B}
  {E : FinBimodCat.ExternalProduct M N TA TB P} {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}
  {E'' : FinBimodCat.ExternalProduct M'' N'' TA TB P''}
  {E₃ : FinBimodCat.ExternalProduct M₃ N₃ TA TB P₃}

section Map

variable {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'} {H H' H'' : P ⟶ P'}
  {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
  {e'' : ProductComparison E E' F'' G'' H''}

/-- The product of two transformations between given products of functors. -/
def productMap (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F')
    (β : G ⟶ G') : H ⟶ H' :=
  (exists_isProductTransformation he he' α β).choose

/-- The product of two transformations is a product of them. -/
theorem isProductTransformation_productMap (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    IsProductTransformation E E' e e' α β (productMap he he' α β) :=
  (exists_isProductTransformation he he' α β).choose_spec

/-- A product of two transformations is `productMap`. -/
theorem eq_productMap {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsProductTransformation E E' e e' α β γ) : γ = productMap h.1 h.2.1 α β :=
  eq_of_isProductTransformation h (isProductTransformation_productMap _ _ _ _)

/-- The components of the product of two transformations. -/
@[reassoc]
theorem productMap_app_comp (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (α : F ⟶ F') (β : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (productMap he he' α β).1.app ((E.functor.obj m).obj n) ≫ (e' m n).hom =
      (e m n).hom ≫ (E'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) :=
  (isProductTransformation_productMap he he' α β).2.2 m n

/-- Products of transformations compose. -/
@[reassoc]
theorem productMap_comp (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (he'' : IsProductVia E E' F'' G'' H'' e'') (α : F ⟶ F') (β : G ⟶ G') (α' : F' ⟶ F'')
    (β' : G' ⟶ G'') :
    productMap he he' α β ≫ productMap he' he'' α' β' = productMap he he'' (α ≫ α') (β ≫ β') :=
  eq_productMap (isProductTransformation_comp (isProductTransformation_productMap he he' α β)
    (isProductTransformation_productMap he' he'' α' β'))

/-- The product of two identities is the identity. -/
theorem productMap_id (he : IsProductVia E E' F G H e) : productMap he he (𝟙 F) (𝟙 G) = 𝟙 H :=
  (eq_productMap (isProductTransformation_id he)).symm

/-- The product of two isomorphisms. -/
@[simps]
def productIso (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e') (α : F ≅ F')
    (β : G ≅ G') : H ≅ H' where
  hom := productMap he he' α.hom β.hom
  inv := productMap he' he α.inv β.inv
  hom_inv_id := by rw [productMap_comp, Iso.hom_inv_id, Iso.hom_inv_id, productMap_id]
  inv_hom_id := by rw [productMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, productMap_id]

end Map

section Whisker

variable {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
  {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
  {K K' : M' ⟶ M''} {L L' : N' ⟶ N''} {R R' : P' ⟶ P''}
  {d : ProductComparison E' E'' K L R} {d' : ProductComparison E' E'' K' L' R'}

/-- A product of transformations preceded by a product of functors. -/
theorem whiskerLeft_productMap (he : IsProductVia E E' F G H e) (hd : IsProductVia E' E'' K L R d)
    (hd' : IsProductVia E' E'' K' L' R' d') (α : K ⟶ K') (β : L ⟶ L') :
    H ◁ productMap hd hd' α β =
      productMap (isProductVia_comp he hd) (isProductVia_comp he hd') (F ◁ α) (G ◁ β) :=
  eq_productMap (isProductTransformation_whiskerLeft he
    (isProductTransformation_productMap hd hd' α β))

/-- A product of transformations followed by a product of functors. -/
theorem whiskerRight_productMap (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (hd : IsProductVia E' E'' K L R d) (α : F ⟶ F')
    (β : G ⟶ G') :
    productMap he he' α β ▷ R =
      productMap (isProductVia_comp he hd) (isProductVia_comp he' hd) (α ▷ K) (β ▷ L) :=
  eq_productMap (isProductTransformation_whiskerRight
    (isProductTransformation_productMap he he' α β) hd)

/-- The associator of three products of functors is the product of the associators. -/
theorem associator_eq_productIso {S : M'' ⟶ M₃} {T : N'' ⟶ N₃} {U : P'' ⟶ P₃}
    {f : ProductComparison E'' E₃ S T U} (he : IsProductVia E E' F G H e)
    (hd : IsProductVia E' E'' K L R d) (hf : IsProductVia E'' E₃ S T U f) :
    α_ H R U = productIso (isProductVia_comp (isProductVia_comp he hd) hf)
      (isProductVia_comp he (isProductVia_comp hd hf)) (α_ F K S) (α_ G L T) :=
  Iso.ext (eq_productMap (isProductTransformation_associator he hd hf))

/-- The right unitor of a product of functors is the product of the right unitors. -/
theorem rightUnitor_eq_productIso (he : IsProductVia E E' F G H e) :
    ρ_ H = productIso (isProductVia_comp he (isProductVia_id E')) he (ρ_ F) (ρ_ G) :=
  Iso.ext (eq_productMap (isProductTransformation_rightUnitor he))

/-- The left unitor of a product of functors is the product of the left unitors. -/
theorem leftUnitor_eq_productIso (he : IsProductVia E E' F G H e) :
    λ_ H = productIso (isProductVia_comp (isProductVia_id E) he) he (λ_ F) (λ_ G) :=
  Iso.ext (eq_productMap (isProductTransformation_leftUnitor he))

end Whisker

end FurtherTheorems.CentreMonoidality
