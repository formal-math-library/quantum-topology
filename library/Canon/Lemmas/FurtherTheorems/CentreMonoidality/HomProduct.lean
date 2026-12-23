/-
Transformations between products of bimodule functors are tensors of transformations.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductMap
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.TransformationFamily
import Canon.TensorCat.Deligne

/-!
# Transformations between products of bimodule functors

* `FurtherTheorems.CentreMonoidality.bijective_productMapLinear`: for a presentation of `P'` as the
  product of `M'` and `N'` that is a completion by direct sums, the transformations
  `F ⊠ G ⟶ F' ⊠ G'` are the tensors of transformations `F ⟶ F'` and `G ⟶ G'`.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TensorCat TensorProduct Module SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u u₁ u₂ u₃

namespace FurtherTheorems.CentreMonoidality

section PureHom

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v} X] [Preadditive X] [Linear k X]
  {Y : Type u₂} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] {T : X ⥤ Y ⥤ Z}
  (hT : IsDeligneProduct k (Functor.uncurry.obj T))

/-- The isomorphism of `Hom(x, x') ⊗ Hom(y, y')` with the morphisms `T(x, y) ⟶ T(x', y')`. -/
def pureHom (x x' : X) (y y' : Y) :
    ((x ⟶ x') ⊗[k] (y ⟶ y')) ≃ₗ[k] ((T.obj x).obj y ⟶ (T.obj x').obj y') :=
  (hT.exists_homEquiv x x' y y').choose

@[simp]
theorem pureHom_tmul {x x' : X} {y y' : Y} (f : x ⟶ x') (g : y ⟶ y') :
    pureHom hT x x' y y' (f ⊗ₜ[k] g) = (T.map f).app y ≫ (T.obj x').map g :=
  (hT.exists_homEquiv x x' y y').choose_spec f g

/-- Composition with a pure morphism on the left. -/
theorem pureHom_map_leftComp {x₀ x x' : X} {y₀ y y' : Y} (a : x₀ ⟶ x) (b : y₀ ⟶ y)
    (t : (x ⟶ x') ⊗[k] (y ⟶ y')) :
    pureHom hT x₀ x' y₀ y' (TensorProduct.map (Linear.leftComp k _ a) (Linear.leftComp k _ b) t) =
      (T.map a).app y₀ ≫ (T.obj x).map b ≫ pureHom hT x x' y y' t := by
  induction t with
  | zero => simp
  | tmul f g => simp
  | add s t hs ht => simp only [map_add, hs, ht, Preadditive.comp_add]

/-- Composition with a pure morphism on the right. -/
theorem pureHom_map_rightComp {x x' x₁ : X} {y y' y₁ : Y} (a : x' ⟶ x₁) (b : y' ⟶ y₁)
    (t : (x ⟶ x') ⊗[k] (y ⟶ y')) :
    pureHom hT x x₁ y y₁ (TensorProduct.map (Linear.rightComp k _ a) (Linear.rightComp k _ b) t) =
      pureHom hT x x' y y' t ≫ (T.map a).app y' ≫ (T.obj x₁).map b := by
  induction t with
  | zero => simp
  | tmul f g => simp
  | add s t hs ht => simp only [map_add, hs, ht, Preadditive.add_comp]

end PureHom

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' : FinBimodCat k A B}
  {E : FinBimodCat.ExternalProduct M N TA TB P} {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}
  (hE' : IsDeligneProduct k (Functor.uncurry.obj E'.functor))

/-- The left action by a pure object on pure morphisms. -/
theorem pureHom_map_lineateLeft {F : M ⟶ M'} {G : N ⟶ N'} (a₁ : A₁.carrier) (a₂ : A₂.carrier)
    (m : M.carrier) (n : N.carrier) {x : M'.carrier} {y : N'.carrier}
    (t : (F.toFunctor.obj m ⟶ x) ⊗[k] (G.toFunctor.obj n ⟶ y)) :
    pureHom hE' _ _ _ _ (TensorProduct.map (lineateLeft F a₁ m x) (lineateLeft G a₂ n y) t) ≫
        (E'.leftIso a₁ a₂ x y).hom =
      (E'.functor.map (δₗ F.toFunctor a₁ m)).app _ ≫
        (E'.functor.obj _).map (δₗ G.toFunctor a₂ n) ≫ (E'.leftIso a₁ a₂ _ _).hom ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ pureHom hE' _ _ _ _ t) := by
  induction t with
  | zero =>
    have := (P'.leftAction_bilinear.1 (TA.functor.obj (a₁, a₂))).1
    have h : TA.functor.obj (a₁, a₂) ⊴ₗ (0 : (E'.functor.obj (F.toFunctor.obj m)).obj
        (G.toFunctor.obj n) ⟶ (E'.functor.obj x).obj y) = 0 :=
      (MonoidalLeftAction.actionLeft P'.carrier (TA.functor.obj (a₁, a₂))).map_zero _ _
    simp [h]
  | tmul f g =>
    have h := E'.leftIso_naturality (𝟙 a₁) (𝟙 a₂) f g
    rw [show TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 (TA.functor.obj (a₁, a₂)) from
      TA.functor.map_id (a₁, a₂), MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h
    rw [TensorProduct.map_tmul, pureHom_tmul, pureHom_tmul, ← h, lineateLeft_apply,
      lineateLeft_apply]
    simp
  | add s t hs ht =>
    have h : ∀ u v : (E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⟶
        (E'.functor.obj x).obj y, TA.functor.obj (a₁, a₂) ⊴ₗ (u + v) =
          (TA.functor.obj (a₁, a₂) ⊴ₗ u) + (TA.functor.obj (a₁, a₂) ⊴ₗ v) := fun u v =>
      (MonoidalLeftAction.actionLeft P'.carrier (TA.functor.obj (a₁, a₂))).map_add
    simp only [map_add, Preadditive.add_comp, hs, ht, h, Preadditive.comp_add]

/-- The right action by a pure object on pure morphisms. -/
theorem pureHom_map_lineateRight {F : M ⟶ M'} {G : N ⟶ N'} (m : M.carrier) (n : N.carrier)
    (b₁ : B₁.carrier) (b₂ : B₂.carrier) {x : M'.carrier} {y : N'.carrier}
    (t : (F.toFunctor.obj m ⟶ x) ⊗[k] (G.toFunctor.obj n ⟶ y)) :
    pureHom hE' _ _ _ _ (TensorProduct.map (lineateRight F m b₁ x) (lineateRight G n b₂ y) t) ≫
        (E'.rightIso x y b₁ b₂).hom =
      (E'.functor.map (δᵣ F.toFunctor m b₁)).app _ ≫
        (E'.functor.obj _).map (δᵣ G.toFunctor n b₂) ≫ (E'.rightIso _ _ b₁ b₂).hom ≫
          (pureHom hE' _ _ _ _ t ⊵ᵣ TB.functor.obj (b₁, b₂)) := by
  induction t with
  | zero =>
    have h : (0 : (E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⟶
        (E'.functor.obj x).obj y) ⊵ᵣ TB.functor.obj (b₁, b₂) = 0 :=
      (MonoidalRightAction.actionRight P'.carrier (TB.functor.obj (b₁, b₂))).map_zero _ _
    simp [h]
  | tmul f g =>
    have h := E'.rightIso_naturality f g (𝟙 b₁) (𝟙 b₂)
    rw [show TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 (TB.functor.obj (b₁, b₂)) from
      TB.functor.map_id (b₁, b₂), MonoidalRightAction.actionHom_id,
      MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id] at h
    rw [TensorProduct.map_tmul, pureHom_tmul, pureHom_tmul, ← h, lineateRight_apply,
      lineateRight_apply]
    simp
  | add s t hs ht =>
    have h : ∀ u v : (E'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⟶
        (E'.functor.obj x).obj y, (u + v) ⊵ᵣ TB.functor.obj (b₁, b₂) =
          (u ⊵ᵣ TB.functor.obj (b₁, b₂)) + (v ⊵ᵣ TB.functor.obj (b₁, b₂)) := fun u v =>
      (MonoidalRightAction.actionRight P'.carrier (TB.functor.obj (b₁, b₂))).map_add
    simp only [map_add, Preadditive.add_comp, hs, ht, h, Preadditive.comp_add]

variable {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'} {e : ProductComparison E E' F G H}
  {e' : ProductComparison E E' F' G' H'}

/-- The tensors of the components of a transformation between products of bimodule functors. -/
def componentTensor (e : ProductComparison E E' F G H) (e' : ProductComparison E E' F' G' H')
    (γ : H ⟶ H') (m : M.carrier) (n : N.carrier) :
    (F.toFunctor.obj m ⟶ F'.toFunctor.obj m) ⊗[k] (G.toFunctor.obj n ⟶ G'.toFunctor.obj n) :=
  (pureHom hE' _ _ _ _).symm ((e m n).inv ≫ γ.1.app ((E.functor.obj m).obj n) ≫ (e' m n).hom)

@[simp]
theorem pureHom_componentTensor (e : ProductComparison E E' F G H)
    (e' : ProductComparison E E' F' G' H') (γ : H ⟶ H') (m : M.carrier) (n : N.carrier) :
    pureHom hE' _ _ _ _ (componentTensor hE' e e' γ m n) =
      (e m n).inv ≫ γ.1.app ((E.functor.obj m).obj n) ≫ (e' m n).hom :=
  LinearEquiv.apply_symm_apply _ _

/-- The components of a transformation between products satisfy the equations of a tensor product
of transformations. -/
theorem isTransformationFamily_componentTensor (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (γ : H ⟶ H') :
    IsTransformationFamily F F' G G' (componentTensor hE' e e' γ) where
  natural {m m' n n'} f g := by
    apply (pureHom hE' _ _ _ _).injective
    rw [pureHom_map_leftComp, pureHom_map_rightComp, pureHom_componentTensor,
      pureHom_componentTensor]
    have h₁ := he.1 f g
    have h₂ := he'.1 f g
    have h₃ := γ.1.naturality ((E.functor.map f).app n ≫ (E.functor.obj m').map g)
    rw [← cancel_epi (e m n).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← h₂, ← reassoc_of% h₃, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]
  left a₁ a₂ m n := by
    apply (pureHom hE' _ _ _ _).injective
    rw [← cancel_mono (E'.leftIso a₁ a₂ _ _).hom, pureHom_map_lineateLeft, pureHom_map_rightComp,
      pureHom_componentTensor, pureHom_componentTensor]
    have h₁ := he.2.1 a₁ a₂ m n
    have h₂ := he'.2.1 a₁ a₂ m n
    have h₃ := γ.1.naturality (E.leftIso a₁ a₂ m n).hom
    have h₄ : δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
        (TA.functor.obj (a₁, a₂) ⊴ₗ γ.1.app ((E.functor.obj m).obj n)) =
      γ.1.app _ ≫ δₗ H'.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) :=
      γ.2.1 (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
    rw [← Iso.inv_comp_eq] at h₁
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← h₂, ← reassoc_of% h₃, ← reassoc_of% h₄]
    rw [← reassoc_of% h₁, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  right m n b₁ b₂ := by
    apply (pureHom hE' _ _ _ _).injective
    rw [← cancel_mono (E'.rightIso _ _ b₁ b₂).hom, pureHom_map_lineateRight, pureHom_map_rightComp,
      pureHom_componentTensor, pureHom_componentTensor]
    have h₁ := he.2.2 m n b₁ b₂
    have h₂ := he'.2.2 m n b₁ b₂
    have h₃ := γ.1.naturality (E.rightIso m n b₁ b₂).hom
    have h₄ : δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
        (γ.1.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
      γ.1.app _ ≫ δᵣ H'.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) :=
      γ.2.2 ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
    rw [← Iso.inv_comp_eq] at h₁
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← h₂, ← reassoc_of% h₃, ← reassoc_of% h₄]
    rw [← reassoc_of% h₁, ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]

/-- The product of transformations is additive in the first one. -/
theorem productMap_add_left (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (α α' : F ⟶ F') (β : G ⟶ G') :
    productMap he he' (α + α') β = productMap he he' α β + productMap he he' α' β :=
  E.hom_ext fun m n => by
    have := fun n => (E'.isDeligneTensorProduct.1.2 n).1
    rw [← cancel_mono (e' m n).hom, FinBimodCat.add₂_val_app, Preadditive.add_comp,
      productMap_app_comp, productMap_app_comp, productMap_app_comp, FinBimodCat.add₂_val_app,
      show (E'.functor.map (α.1.app m + α'.1.app m)).app (G.toFunctor.obj n) = _ from
        (E'.functor.flip.obj (G.toFunctor.obj n)).map_add]
    simp

/-- The product of transformations is additive in the second one. -/
theorem productMap_add_right (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (α : F ⟶ F') (β β' : G ⟶ G') :
    productMap he he' α (β + β') = productMap he he' α β + productMap he he' α β' :=
  E.hom_ext fun m n => by
    have := fun m => (E'.isDeligneTensorProduct.1.1 m).1
    rw [← cancel_mono (e' m n).hom, FinBimodCat.add₂_val_app, Preadditive.add_comp,
      productMap_app_comp, productMap_app_comp, productMap_app_comp, FinBimodCat.add₂_val_app,
      Functor.map_add]
    simp

/-- The product of transformations is linear in the first one. -/
theorem productMap_smul_left (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (r : k) (α : F ⟶ F') (β : G ⟶ G') :
    productMap he he' (r • α) β = r • productMap he he' α β :=
  E.hom_ext fun m n => by
    have := fun n => (E'.isDeligneTensorProduct.1.2 n).2.1
    rw [← cancel_mono (e' m n).hom, FinBimodCat.smul₂_val_app, Linear.smul_comp,
      productMap_app_comp, productMap_app_comp, FinBimodCat.smul₂_val_app,
      show (E'.functor.map (r • α.1.app m)).app (G.toFunctor.obj n) = _ from
        (E'.functor.flip.obj (G.toFunctor.obj n)).map_smul r (α.1.app m)]
    simp

/-- The product of transformations is linear in the second one. -/
theorem productMap_smul_right (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e')
    (r : k) (α : F ⟶ F') (β : G ⟶ G') :
    productMap he he' α (r • β) = r • productMap he he' α β :=
  E.hom_ext fun m n => by
    have := fun m => (E'.isDeligneTensorProduct.1.1 m).2.1
    rw [← cancel_mono (e' m n).hom, FinBimodCat.smul₂_val_app, Linear.smul_comp,
      productMap_app_comp, productMap_app_comp, FinBimodCat.smul₂_val_app, Functor.map_smul]
    simp

/-- The product of transformations, as a linear map on tensors. -/
def productMapLinear (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e') :
    (F ⟶ F') ⊗[k] (G ⟶ G') →ₗ[k] (H ⟶ H') :=
  TensorProduct.lift (LinearMap.mk₂ k (productMap he he') (productMap_add_left he he')
    (productMap_smul_left he he') (productMap_add_right he he') (productMap_smul_right he he'))

@[simp]
theorem productMapLinear_tmul (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    productMapLinear he he' (α ⊗ₜ β) = productMap he he' α β :=
  rfl

/-- The component of a transformation, as a linear map. -/
def componentLinear (F F' : M ⟶ M') (m : M.carrier) :
    (F ⟶ F') →ₗ[k] (F.toFunctor.obj m ⟶ F'.toFunctor.obj m) where
  toFun α := α.1.app m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The components of the product of transformations. -/
theorem pureHom_map_componentLinear (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (s : (F ⟶ F') ⊗[k] (G ⟶ G')) (m : M.carrier)
    (n : N.carrier) :
    pureHom hE' _ _ _ _
        (TensorProduct.map (componentLinear F F' m) (componentLinear G G' n) s) =
      (e m n).inv ≫ (productMapLinear he he' s).1.app ((E.functor.obj m).obj n) ≫
        (e' m n).hom := by
  induction s with
  | zero => simp
  | tmul α β =>
    rw [productMapLinear_tmul, productMap_app_comp, Iso.inv_hom_id_assoc]
    exact pureHom_tmul hE' _ _
  | add s t hs ht =>
    simp only [map_add, hs, ht, FinBimodCat.add₂_val_app, Preadditive.add_comp,
      Preadditive.comp_add]

include hE' in
/-- **Transformations between products.** The transformations between products of bimodule functors
are the tensors of the transformations between the factors. -/
theorem bijective_productMapLinear [Module.Finite k (F ⟶ F')]
    [∀ n, Module.Finite k (G.toFunctor.obj n ⟶ G'.toFunctor.obj n)]
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F' G' H' e') :
    Function.Bijective (productMapLinear he he') := by
  have hF : ∀ α : F ⟶ F', (∀ m, componentLinear F F' m α = 0) → α = 0 := fun α h =>
    Subtype.ext (NatTrans.ext (funext h))
  have hG : ∀ β : G ⟶ G', (∀ n, componentLinear G G' n β = 0) → β = 0 := fun β h =>
    Subtype.ext (NatTrans.ext (funext h))
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    refine eq_zero_of_map_eq_zero hF hG s fun m n => (pureHom hE' _ _ _ _).injective ?_
    rw [pureHom_map_componentLinear hE' he he', hs, map_zero]
    simp
  · intro γ
    have ht := isTransformationFamily_componentTensor hE' he he' γ
    obtain ⟨s, hs⟩ := exists_forall_map_eq (q := componentLinear G G') hF
      (componentTensor hE' e e' γ)
      (fun n f => ht.exists_sliceLeft n f) (fun m f => ht.exists_sliceRight m f)
    refine ⟨s, E.hom_ext fun m n => ?_⟩
    have h := pureHom_map_componentLinear hE' he he' s m n
    rw [hs, pureHom_componentTensor] at h
    simpa using h.symm

end FurtherTheorems.CentreMonoidality
