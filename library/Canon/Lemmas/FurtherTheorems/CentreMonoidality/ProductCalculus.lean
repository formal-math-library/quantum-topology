/-
Composition of products of bimodule functors and of bimodule transformations.
-/
import Canon.Lemmas.TensorCat.ExternalProductTransport
import Canon.Lemmas.TensorCat.TCSep.ProductTransformation

/-!
# Composition of products

The product `F ⊠ G` of bimodule functors and the product `α ⊠ β` of bimodule transformations are
compatible with the composition of bimodule functors, with whiskering and with the associators and
unitors.

* `FurtherTheorems.CentreMonoidality.compComparison`, `.isProductVia_comp`: the composite of a product
  of `F`, `G` with a product of `F'`, `G'` is a product of the composites.
* `FurtherTheorems.CentreMonoidality.isProductTransformation_whiskerLeft`, `.…_whiskerRight`,
  `.…_associator`, `.…_leftUnitor`, `.…_rightUnitor`: products of whiskered transformations, of
  associators and of unitors.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TensorCat SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' M'' : FinBimodCat k A₁ B₁} {N N' N'' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' P'' : FinBimodCat k A B}
  {E : FinBimodCat.ExternalProduct M N TA TB P} {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}
  {E'' : FinBimodCat.ExternalProduct M'' N'' TA TB P''}

/-- The comparison of a composite of two products with the composites of the factors. -/
def compComparison {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''} {G' : N' ⟶ N''}
    {H' : P' ⟶ P''} (e : ProductComparison E E' F G H) (e' : ProductComparison E' E'' F' G' H') :
    ProductComparison E E'' (F ≫ F') (G ≫ G') (H ≫ H') := fun m n =>
  H'.toFunctor.mapIso (e m n) ≪≫ e' (F.toFunctor.obj m) (G.toFunctor.obj n)

/-- The composite of a product of `F` and `G` with a product of `F'` and `G'` is a product of
`F ≫ F'` and `G ≫ G'`. -/
theorem isProductVia_comp {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''} {G' : N' ⟶ N''}
    {H' : P' ⟶ P''} {e : ProductComparison E E' F G H} {e' : ProductComparison E' E'' F' G' H'}
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E' E'' F' G' H' e') :
    IsProductVia E E'' (F ≫ F') (G ≫ G') (H ≫ H') (compComparison e e') := by
  have hn : ∀ {m₁ m₂ : M'.carrier} {n₁ n₂ : N'.carrier} (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂),
      H'.toFunctor.map (bimap E'.functor f g) ≫ (e' m₂ n₂).hom =
        (e' m₁ n₁).hom ≫ bimap E''.functor (F'.toFunctor.map f) (G'.toFunctor.map g) :=
    fun f g => he'.1 f g
  refine ⟨fun {m m' n n'} f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · have h : H.toFunctor.map (bimap E.functor f g) ≫ (e m' n').hom =
        (e m n).hom ≫ bimap E'.functor (F.toFunctor.map f) (G.toFunctor.map g) := he.1 f g
    change H'.toFunctor.map (H.toFunctor.map (bimap E.functor f g)) ≫
        H'.toFunctor.map (e m' n').hom ≫ (e' _ _).hom =
      (H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫ bimap E''.functor _ _
    rw [← H'.toFunctor.map_comp_assoc, h, H'.toFunctor.map_comp_assoc, hn, Category.assoc]
    rfl
  · have h : H.toFunctor.map (E.leftIso a₁ a₂ m n).hom ≫
          δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (e m n).hom) =
        (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom ≫
          bimap E'.functor (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) ≫
            (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom :=
      (he.2.1 a₁ a₂ m n).trans (by rw [bimap_def_assoc])
    have h' : H'.toFunctor.map (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom ≫
          δₗ H'.toFunctor (TA.functor.obj (a₁, a₂)) _ ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ (e' _ _).hom) =
        (e' _ _).hom ≫ bimap E''.functor (δₗ F'.toFunctor a₁ (F.toFunctor.obj m))
          (δₗ G'.toFunctor a₂ (G.toFunctor.obj n)) ≫ (E''.leftIso a₁ a₂ _ _).hom :=
      (he'.2.1 a₁ a₂ _ _).trans (by rw [bimap_def_assoc])
    change H'.toFunctor.map (H.toFunctor.map (E.leftIso a₁ a₂ m n).hom) ≫
        (H'.toFunctor.map (δₗ H.toFunctor _ _) ≫ δₗ H'.toFunctor _ _) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ (H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom)) =
      (H'.toFunctor.map (e _ _).hom ≫ (e' _ _).hom) ≫
        (E''.functor.map (F'.toFunctor.map (δₗ F.toFunctor a₁ m) ≫ δₗ F'.toFunctor a₁ _)).app _ ≫
          (E''.functor.obj _).map (G'.toFunctor.map (δₗ G.toFunctor a₂ n) ≫ δₗ G'.toFunctor a₂ _) ≫
            (E''.leftIso a₁ a₂ _ _).hom
    rw [bimap_def_assoc, bimap_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← δₗ_naturality_right_assoc, ← H'.toFunctor.map_comp_assoc, ← H'.toFunctor.map_comp_assoc,
      Category.assoc, h, H'.toFunctor.map_comp_assoc, H'.toFunctor.map_comp_assoc, h',
      reassoc_of% (hn (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n))]
    simp only [Category.assoc]
  · have h : H.toFunctor.map (E.rightIso m n b₁ b₂).hom ≫
          δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
            ((e m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
          bimap E'.functor (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫
            (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom :=
      (he.2.2 m n b₁ b₂).trans (by rw [bimap_def_assoc])
    have h' : H'.toFunctor.map (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom ≫
          δᵣ H'.toFunctor _ (TB.functor.obj (b₁, b₂)) ≫
            ((e' _ _).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        (e' _ _).hom ≫ bimap E''.functor (δᵣ F'.toFunctor (F.toFunctor.obj m) b₁)
          (δᵣ G'.toFunctor (G.toFunctor.obj n) b₂) ≫ (E''.rightIso _ _ b₁ b₂).hom :=
      (he'.2.2 _ _ b₁ b₂).trans (by rw [bimap_def_assoc])
    change H'.toFunctor.map (H.toFunctor.map (E.rightIso m n b₁ b₂).hom) ≫
        (H'.toFunctor.map (δᵣ H.toFunctor _ _) ≫ δᵣ H'.toFunctor _ _) ≫
          ((H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
      (H'.toFunctor.map (e _ _).hom ≫ (e' _ _).hom) ≫
        (E''.functor.map (F'.toFunctor.map (δᵣ F.toFunctor m b₁) ≫ δᵣ F'.toFunctor _ b₁)).app _ ≫
          (E''.functor.obj _).map (G'.toFunctor.map (δᵣ G.toFunctor n b₂) ≫ δᵣ G'.toFunctor _ b₂) ≫
            (E''.rightIso _ _ b₁ b₂).hom
    rw [bimap_def_assoc, bimap_comp, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← δᵣ_naturality_left_assoc, ← H'.toFunctor.map_comp_assoc, ← H'.toFunctor.map_comp_assoc,
      Category.assoc, h, H'.toFunctor.map_comp_assoc, H'.toFunctor.map_comp_assoc, h',
      reassoc_of% (hn (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂))]
    simp only [Category.assoc]

/-- The comparison of the identity with the identities of the factors. -/
def idComparison (E : FinBimodCat.ExternalProduct M N TA TB P) :
    ProductComparison E E (𝟙 M) (𝟙 N) (𝟙 P) := fun _ _ => Iso.refl _

/-- The identity is a product of the identities. -/
theorem isProductVia_id (E : FinBimodCat.ExternalProduct M N TA TB P) :
    IsProductVia E E (𝟙 M) (𝟙 N) (𝟙 P) (idComparison E) := by
  refine ⟨fun f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (E.leftIso a₁ a₂ m n).hom ≫ 𝟙 _ ≫ (TA.functor.obj (a₁, a₂) ⊴ₗ 𝟙 _) =
      𝟙 _ ≫ (E.functor.map (𝟙 (a₁ ⊙ₗ m))).app (a₂ ⊙ₗ n) ≫ (E.functor.obj _).map (𝟙 _) ≫
        (E.leftIso a₁ a₂ m n).hom
    simp
  · change (E.rightIso m n b₁ b₂).hom ≫ 𝟙 _ ≫ (𝟙 _ ⊵ᵣ TB.functor.obj (b₁, b₂)) =
      𝟙 _ ≫ (E.functor.map (𝟙 (m ⊙ᵣ b₁))).app (n ⊙ᵣ b₂) ≫ (E.functor.obj _).map (𝟙 _) ≫
        (E.rightIso m n b₁ b₂).hom
    simp

/-- The identity of a product is the product of the identities. -/
theorem isProductTransformation_id {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {e : ProductComparison E E' F G H} (he : IsProductVia E E' F G H e) :
    IsProductTransformation E E' e e (𝟙 F) (𝟙 G) (𝟙 H) :=
  ⟨he, he, fun m n => by simp⟩

/-- A product of transformations preceded by a product of functors is a product of the
transformations preceded by the factors. -/
theorem isProductTransformation_whiskerLeft {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {F' F₁ : M' ⟶ M''} {G' G₁ : N' ⟶ N''} {H' H₁ : P' ⟶ P''} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E' E'' F' G' H'} {e₁ : ProductComparison E' E'' F₁ G₁ H₁}
    (he : IsProductVia E E' F G H e) {α : F' ⟶ F₁} {β : G' ⟶ G₁} {γ : H' ⟶ H₁}
    (h : IsProductTransformation E' E'' e' e₁ α β γ) :
    IsProductTransformation E E'' (compComparison e e') (compComparison e e₁) (F ◁ α) (G ◁ β)
      (H ◁ γ) := by
  refine ⟨isProductVia_comp he h.1, isProductVia_comp he h.2.1, fun m n => ?_⟩
  change γ.1.app (H.toFunctor.obj _) ≫ H₁.toFunctor.map (e m n).hom ≫ (e₁ _ _).hom =
    (H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫ _
  rw [← γ.1.naturality_assoc, h.2.2]
  exact (Category.assoc _ _ _).symm

/-- A product of transformations followed by a product of functors is a product of the
transformations followed by the factors. -/
theorem isProductTransformation_whiskerRight {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'}
    {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : P' ⟶ P''} {e : ProductComparison E E' F G H}
    {e₁ : ProductComparison E E' F₁ G₁ H₁} {e' : ProductComparison E' E'' F' G' H'}
    {α : F ⟶ F₁} {β : G ⟶ G₁} {γ : H ⟶ H₁} (h : IsProductTransformation E E' e e₁ α β γ)
    (he' : IsProductVia E' E'' F' G' H' e') :
    IsProductTransformation E E'' (compComparison e e') (compComparison e₁ e') (α ▷ F') (β ▷ G')
      (γ ▷ H') := by
  refine ⟨isProductVia_comp h.1 he', isProductVia_comp h.2.1 he', fun m n => ?_⟩
  change H'.toFunctor.map (γ.1.app _) ≫ H'.toFunctor.map (e₁ m n).hom ≫ (e' _ _).hom =
    (H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫ _
  rw [← H'.toFunctor.map_comp_assoc, h.2.2, H'.toFunctor.map_comp_assoc, he'.1]
  exact (Category.assoc _ _ _).symm

section Associator

variable {M₃ : FinBimodCat k A₁ B₁} {N₃ : FinBimodCat k A₂ B₂} {P₃ : FinBimodCat k A B}
  {E₃ : FinBimodCat.ExternalProduct M₃ N₃ TA TB P₃}

/-- The associator of three products is the product of the associators. -/
theorem isProductTransformation_associator {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''}
    {G' : N' ⟶ N''} {H' : P' ⟶ P''} {F'' : M'' ⟶ M₃} {G'' : N'' ⟶ N₃} {H'' : P'' ⟶ P₃}
    {e : ProductComparison E E' F G H} {e' : ProductComparison E' E'' F' G' H'}
    {e'' : ProductComparison E'' E₃ F'' G'' H''} (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E' E'' F' G' H' e') (he'' : IsProductVia E'' E₃ F'' G'' H'' e'') :
    IsProductTransformation E E₃ (compComparison (compComparison e e') e'')
      (compComparison e (compComparison e' e'')) (α_ F F' F'').hom (α_ G G' G'').hom
      (α_ H H' H'').hom := by
  refine ⟨isProductVia_comp (isProductVia_comp he he') he'',
    isProductVia_comp he (isProductVia_comp he' he''), fun m n => ?_⟩
  change 𝟙 _ ≫ H''.toFunctor.map (H'.toFunctor.map (e m n).hom) ≫
      H''.toFunctor.map (e' _ _).hom ≫ (e'' _ _).hom =
    (H''.toFunctor.map (H'.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫ (e'' _ _).hom) ≫
      (E₃.functor.map (𝟙 _)).app _ ≫ (E₃.functor.obj _).map (𝟙 _)
  simp

end Associator

/-- The right unitor of a product is the product of the right unitors. -/
theorem isProductTransformation_rightUnitor {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {e : ProductComparison E E' F G H} (he : IsProductVia E E' F G H e) :
    IsProductTransformation E E' (compComparison e (idComparison E')) e
      (Bicategory.rightUnitor F).hom (Bicategory.rightUnitor G).hom
      (Bicategory.rightUnitor H).hom := by
  refine ⟨isProductVia_comp he (isProductVia_id E'), he, fun m n => ?_⟩
  change 𝟙 _ ≫ (e m n).hom = ((e m n).hom ≫ 𝟙 _) ≫
    (E'.functor.map (𝟙 _)).app _ ≫ (E'.functor.obj _).map (𝟙 _)
  simp

/-- The left unitor of a product is the product of the left unitors. -/
theorem isProductTransformation_leftUnitor {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {e : ProductComparison E E' F G H} (he : IsProductVia E E' F G H e) :
    IsProductTransformation E E' (compComparison (idComparison E) e) e
      (Bicategory.leftUnitor F).hom (Bicategory.leftUnitor G).hom
      (Bicategory.leftUnitor H).hom := by
  refine ⟨isProductVia_comp (isProductVia_id E) he, he, fun m n => ?_⟩
  change 𝟙 _ ≫ (e m n).hom = (H.toFunctor.map (𝟙 _) ≫ (e m n).hom) ≫
    (E'.functor.map (𝟙 _)).app _ ≫ (E'.functor.obj _).map (𝟙 _)
  simp

end FurtherTheorems.CentreMonoidality
