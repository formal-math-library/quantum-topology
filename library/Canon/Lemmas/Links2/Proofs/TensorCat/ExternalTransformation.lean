import Canon.Bridge.Proofs.TensorCat.TC.BimoduleProduct
import Canon.Lemmas.SharedLemmasB.Proofs.DeligneProduct

/-!
# Deligne products of bimodule transformations in two versions

The Deligne product of two transformations of bimodule functors has the components `α m ⊠ β n`.
`Canon.BimoduleFunctor.ExternalProduct.IsExternalTransformation` states this over universal functors
`M × N ⥤ P` of pairs, `TensorCat.SubThreeCat.IsProductTransformation` over universal functors
`M ⥤ N ⥤ P` of two variables. Currying turns the first kind of Deligne product into the second, and
the two notions agree.

## Main definitions

* `Published2.Links.ExternalTransformation.product`, `externalProduct`: Deligne products of finite
  tensor categories and of finite bimodule categories, curried.
* `Published2.Links.ExternalTransformation.comparison`: the isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` of
  a Deligne product of bimodule functors.

## Main result

* `Published2.Links.ExternalTransformation.isExternalTransformation_iff`: products of
  transformations agree.
-/

universe w

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace Published2.Links.ExternalTransformation

section Category

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A functor on a product of categories, one variable at a time. -/
@[reassoc]
theorem map_prodMk (F : C × D ⥤ E) {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    ((Functor.curry.obj F).map f).app d ≫ ((Functor.curry.obj F).obj c').map g =
      F.map (Prod.mkHom f g) := by
  simp [← Functor.map_comp]

/-- A functor on a product of categories keeps retractions. -/
theorem map_mkHom_comp_map_mkHom (F : C × D ⥤ E) {c c' : C} {d d' : D} {f : c ⟶ c'} {f' : c' ⟶ c}
    {g : d ⟶ d'} {g' : d' ⟶ d} (hf : f ≫ f' = 𝟙 c) (hg : g ≫ g' = 𝟙 d) :
    F.map (Prod.mkHom f g) ≫ F.map (Prod.mkHom f' g') = 𝟙 (F.obj (c, d)) := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (Prod.ext hf hg)

/-- A commuting triangle with two of its sides inverted. -/
theorem inv_comp_comp_eq {S T U X : C} {f : S ⟶ T} {f' : T ⟶ S} (hf : f' ≫ f = 𝟙 T)
    {i : T ≅ U} {x : U ⟶ X} {a : S ⟶ X} (h : f ≫ i.hom ≫ x = a) : i.inv ≫ f' ≫ a = x := by
  rw [← h, reassoc_of% hf, Iso.inv_hom_id_assoc]

/-- A commuting hexagon with four of its sides inverted. -/
theorem comp_comp_eq_inv_comp {S T U V W X : C} {f : S ⟶ T} {f' : T ⟶ S} (hf : f' ≫ f = 𝟙 T)
    {i : T ≅ U} {x : U ⟶ X} {a : S ⟶ V} {g : V ⟶ W} {g' : W ⟶ V} (hg : g ≫ g' = 𝟙 V)
    {j : W ⟶ X} {j' : X ⟶ W} (hj : j ≫ j' = 𝟙 W) (h : f ≫ i.hom ≫ x = a ≫ g ≫ j) :
    x ≫ j' ≫ g' = i.inv ≫ f' ≫ a := by
  simp [← inv_comp_comp_eq hf h, reassoc_of% hj, hg]

end Category

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}

/-- A Deligne product of finite tensor categories in the sense of
`Canon.FiniteTensorCat.ExternalProduct` as one of `TensorCat.FinTensorCat.Product`. -/
def product (T : Canon.FiniteTensorCat.ExternalProduct A₁.toOther A₂.toOther A.toOther) :
    FinTensorCat.Product A₁ A₂ A where
  functor := T.box
  monoidal := T.monoidal
  isDeligneTensorProduct := SharedLemmasB.isDeligneTensorProduct_iff.2 T.isDeligneProduct

variable {TA : Canon.FiniteTensorCat.ExternalProduct A₁.toOther A₂.toOther A.toOther}
  {TB : Canon.FiniteTensorCat.ExternalProduct B₁.toOther B₂.toOther B.toOther}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂} {P P' : FinBimodCat k A B}

/-- A Deligne product of finite bimodule categories in the sense of
`Canon.FiniteBimoduleCat.ExternalProduct` as one of `TensorCat.FinBimodCat.ExternalProduct`. -/
def externalProduct
    (E : Canon.FiniteBimoduleCat.ExternalProduct TA TB M.toOther N.toOther P.toOther) :
    FinBimodCat.ExternalProduct M N (product TA) (product TB) P where
  functor := Functor.curry.obj E.box
  isDeligneTensorProduct := SharedLemmasB.isDeligneTensorProduct_iff.2 E.isDeligneProduct
  leftIso a₁ a₂ m n := (E.leftIso (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (E.rightIso (m, n) (b₁, b₂)).symm
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g h := by
    have key : (TA.box.map (Prod.mkHom f₁ f₂) ⊙ₗₘ E.box.map (Prod.mkHom g h)) ≫
          (E.leftIso (a₁', a₂') (m', n')).hom =
        (E.leftIso (a₁, a₂) (m, n)).hom ≫ E.box.map (Prod.mkHom (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h)) :=
      E.leftIso_naturality (Prod.mkHom f₁ f₂) (Prod.mkHom g h)
    rw [← Category.assoc, map_prodMk, map_prodMk]
    exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 key.symm).trans (Category.assoc _ _ _).symm)
  rightIso_naturality {m m' n n' b₁ b₁' b₂ b₂'} g h f₁ f₂ := by
    have key : (E.box.map (Prod.mkHom g h) ⊙ᵣₘ TB.box.map (Prod.mkHom f₁ f₂)) ≫
          (E.rightIso (m', n') (b₁', b₂')).hom =
        (E.rightIso (m, n) (b₁, b₂)).hom ≫ E.box.map (Prod.mkHom (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂)) :=
      E.rightIso_naturality (Prod.mkHom g h) (Prod.mkHom f₁ f₂)
    rw [← Category.assoc, map_prodMk, map_prodMk]
    exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 key.symm).trans (Category.assoc _ _ _).symm)
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    rw [← Category.assoc, map_prodMk]
    exact comp_comp_eq_inv_comp
      (MonoidalLeftAction.inv_hom_actionHomLeft
        (Functor.Monoidal.μIso (product TA).functor (a₁, a₂) (a₁', a₂')) _)
      (MonoidalLeftAction.actionHomRight_hom_inv _ _) (Iso.hom_inv_id _)
      (E.leftIso_assoc (a₁, a₂) (a₁', a₂') (m, n))
  leftIso_unitality m n := by
    rw [map_prodMk]
    exact inv_comp_comp_eq
      (MonoidalLeftAction.inv_hom_actionHomLeft
        (Functor.Monoidal.εIso (product TA).functor) _) (E.leftIso_unit (m, n))
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    rw [← Category.assoc, map_prodMk]
    exact comp_comp_eq_inv_comp
      (MonoidalRightAction.actionHomRight_inv_hom _
        (Functor.Monoidal.μIso (product TB).functor (b₁, b₂) (b₁', b₂')))
      (MonoidalRightAction.hom_inv_actionHomLeft _ _) (Iso.hom_inv_id _)
      (E.rightIso_assoc (m, n) (b₁, b₂) (b₁', b₂'))
  rightIso_unitality m n := by
    rw [map_prodMk]
    exact inv_comp_comp_eq
      (MonoidalRightAction.actionHomRight_inv_hom _
        (Functor.Monoidal.εIso (product TB).functor)) (E.rightIso_unit (m, n))
  middle a₁ a₂ m n b₁ b₂ := by
    rw [← Category.assoc, map_prodMk]
    exact comp_comp_eq_inv_comp (MonoidalRightAction.inv_hom_actionHomLeft _ _)
      (MonoidalLeftAction.actionHomRight_hom_inv _ _) (Iso.hom_inv_id _)
      (E.middle (a₁, a₂) (m, n) (b₁, b₂))

variable {E : Canon.FiniteBimoduleCat.ExternalProduct TA TB M.toOther N.toOther P.toOther}
  {E' : Canon.FiniteBimoduleCat.ExternalProduct TA TB M'.toOther N'.toOther P'.toOther}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}

/-- The comparison of a Deligne product of two bimodule functors with the componentwise functor. -/
def comparison (h : Canon.BimoduleFunctor.ExternalProduct E E' (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) :
    ProductComparison (externalProduct E) (externalProduct E') F G H :=
  fun m n => h.iso.app (m, n)

/-- The comparison isomorphisms present the functor as a Deligne product in the sense of
`TensorCat.SubThreeCat.IsProductVia`. -/
theorem isProductVia_comparison (h : Canon.BimoduleFunctor.ExternalProduct E E' (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) :
    IsProductVia (externalProduct E) (externalProduct E') F G H (comparison h) := by
  refine ⟨fun {m m' n n'} f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · change H.toFunctor.map (((Functor.curry.obj E.box).map f).app n ≫
        ((Functor.curry.obj E.box).obj m').map g) ≫ _ =
      _ ≫ ((Functor.curry.obj E'.box).map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
        ((Functor.curry.obj E'.box).obj (F.toFunctor.obj m')).map (G.toFunctor.map g)
    rw [map_prodMk, map_prodMk]
    exact h.iso.hom.naturality (Prod.mkHom f g)
  · refine (comp_comp_eq_inv_comp (i := H.toFunctor.mapIso (E.leftIso (a₁, a₂) (m, n)))
      (Functor.LeftLinear.δₗ_comp_μₗ H.toFunctor _ _) (Iso.hom_inv_id _)
      (map_mkHom_comp_map_mkHom E'.box (Functor.LeftLinear.μₗ_comp_δₗ F.toFunctor a₁ m)
        (Functor.LeftLinear.μₗ_comp_δₗ G.toFunctor a₂ n))
      (h.leftAction (a₁, a₂) (m, n))).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (map_prodMk_assoc E'.box (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) _).symm
  · refine (comp_comp_eq_inv_comp (i := H.toFunctor.mapIso (E.rightIso (m, n) (b₁, b₂)))
      (Functor.RightLinear.δᵣ_comp_μᵣ H.toFunctor _ _) (Iso.hom_inv_id _)
      (map_mkHom_comp_map_mkHom E'.box (Functor.RightLinear.μᵣ_comp_δᵣ F.toFunctor m b₁)
        (Functor.RightLinear.μᵣ_comp_δᵣ G.toFunctor n b₂))
      (h.rightAction (m, n) (b₁, b₂))).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (map_prodMk_assoc E'.box (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) _).symm

/-- **Deligne products of bimodule transformations agree.** Let `h` and `h'` exhibit bimodule
functors `H` and `H'` between Deligne products of finite bimodule categories as the products of `F`,
`G` and of `F'`, `G'`. A transformation `γ : H ⟶ H'` is the product of `α : F ⟶ F'` and `β : G ⟶ G'`
in the sense of `Canon.BimoduleFunctor.ExternalProduct.IsExternalTransformation` exactly if it is
their product in the sense of `TensorCat.SubThreeCat.IsProductTransformation`. -/
theorem isExternalTransformation_iff
    (h : Canon.BimoduleFunctor.ExternalProduct E E' (toOtherFunctor F) (toOtherFunctor G)
      (toOtherFunctor H))
    (h' : Canon.BimoduleFunctor.ExternalProduct E E' (toOtherFunctor F') (toOtherFunctor G')
      (toOtherFunctor H')) (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') :
    h.IsExternalTransformation h' (toOtherTransformation α) (toOtherTransformation β)
        (toOtherTransformation γ) ↔
      IsProductTransformation (externalProduct E) (externalProduct E')
        (comparison h) (comparison h') α β γ := by
  refine Iff.trans ?_ (and_iff_right (isProductVia_comparison h)).symm
  refine Iff.trans ?_ (and_iff_right (isProductVia_comparison h')).symm
  refine Prod.forall.trans (forall₂_congr fun m n => ?_)
  exact Eq.congr_right (congrArg ((h.iso.hom.app (m, n)) ≫ ·)
    (map_prodMk E'.box (α.1.app m) (β.1.app n)).symm)

end Published2.Links.ExternalTransformation

end
