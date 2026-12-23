/-
The functor to the centre of the endofunctors of a product, on pairs of central objects.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ActCenterPair
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ActPair
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductMap
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentreComponents

/-!
# Pairs of central objects and endofunctors of a product

Let `E` present `P` as the product of the bimodule categories `M` and `N`. The endofunctor of `P`
given by the central objects `x₁ ⊠ x₂` on the left and `y₁ ⊠ y₂` on the right is the product of the
endofunctors of `M` and of `N` given by `x₁`, `y₁` and by `x₂`, `y₂`. Under this identification the
structure of the functor to the centre of `Fun(P, P)` is the pair of those for `M` and `N`.

* `FurtherTheorems.CentreMonoidality.isProductVia_central`: the endofunctors;
* `.isProductTransformation_centralMap`, `.isProductTransformation_centralTensor`,
  `.isProductTransformation_centralUnit`, `.isProductTransformation_centralExchange`: morphisms,
  tensorators, unit constraints and half-braidings.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TensorCat SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (E : FinBimodCat.ExternalProduct M N TA TB P)
  (hTA : IsDeligneProduct k TA.functor) (hTB : IsDeligneProduct k TB.functor)

/-- The bimodule endofunctor `m ↦ (x ⊙ₗ m) ⊙ᵣ y` of a pair of central objects. -/
def centralEnd (M : FinBimodCat k A₁ B₁) (x : DrinfeldCenter A₁.carrier)
    (y : DrinfeldCenter B₁.carrier) : M ⟶ M :=
  (FinBimodCat.endCat.toHom M).obj ((DrinfeldCenter.forget M.endCat).obj
    (M.endCentreFunctor.obj (x, y)))

/-- The comparison of the endofunctor of `x₁ ⊠ x₂` and `y₁ ⊠ y₂` with those of the factors. -/
def centralComparison (x₁ : DrinfeldCenter A₁.carrier) (x₂ : DrinfeldCenter A₂.carrier)
    (y₁ : DrinfeldCenter B₁.carrier) (y₂ : DrinfeldCenter B₂.carrier) :
    ProductComparison E E (centralEnd M x₁ y₁) (centralEnd N x₂ y₂)
      (centralEnd P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
        ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))) :=
  compComparison (actCenterPairComparison E hTA x₁ x₂) (actCenterRightPairComparison E hTB y₁ y₂)

/-- The endofunctor of `x₁ ⊠ x₂` and `y₁ ⊠ y₂` is the product of those of the factors. -/
theorem isProductVia_central (x₁ : DrinfeldCenter A₁.carrier) (x₂ : DrinfeldCenter A₂.carrier)
    (y₁ : DrinfeldCenter B₁.carrier) (y₂ : DrinfeldCenter B₂.carrier) :
    IsProductVia E E (centralEnd M x₁ y₁) (centralEnd N x₂ y₂)
      (centralEnd P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
        ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂)))
      (centralComparison E hTA hTB x₁ x₂ y₁ y₂) :=
  isProductVia_comp (isProductVia_actCenter E hTA x₁ x₂) (isProductVia_actCenterRight E hTB y₁ y₂)

/-- The comparison after the image of a morphism to a pair. -/
theorem map_comp_centralComparison (x₁ : DrinfeldCenter A₁.carrier)
    (x₂ : DrinfeldCenter A₂.carrier) (y₁ : DrinfeldCenter B₁.carrier)
    (y₂ : DrinfeldCenter B₂.carrier) {p : P.carrier} {m : M.carrier} {n : N.carrier}
    (u : p ⟶ (E.functor.obj m).obj n) :
    (centralEnd P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
        ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))).toFunctor.map u ≫
          (centralComparison E hTA hTB x₁ x₂ y₁ y₂ m n).hom =
      pairRight E (pairLeft E ((DrinfeldCenter.forget A₁.carrier).obj x₁)
        ((DrinfeldCenter.forget A₂.carrier).obj x₂) u) ((DrinfeldCenter.forget B₁.carrier).obj y₁)
          ((DrinfeldCenter.forget B₂.carrier).obj y₂) := by
  change (TA.functor.obj ((DrinfeldCenter.forget A₁.carrier).obj x₁,
        (DrinfeldCenter.forget A₂.carrier).obj x₂) ⊴ₗ u) ⊵ᵣ TB.functor.obj
          ((DrinfeldCenter.forget B₁.carrier).obj y₁, (DrinfeldCenter.forget B₂.carrier).obj y₂) ≫
      (E.leftIso _ _ m n).inv ⊵ᵣ TB.functor.obj _ ≫ (E.rightIso _ _ _ _).inv = _
  rw [pairRight, pairLeft, MonoidalRightAction.comp_actionHomLeft, Category.assoc]

/-- The comparison, through pairs. -/
theorem centralComparison_hom (x₁ : DrinfeldCenter A₁.carrier)
    (x₂ : DrinfeldCenter A₂.carrier) (y₁ : DrinfeldCenter B₁.carrier)
    (y₂ : DrinfeldCenter B₂.carrier) (m : M.carrier) (n : N.carrier) :
    (centralComparison E hTA hTB x₁ x₂ y₁ y₂ m n).hom =
      pairRight E (pairLeft E ((DrinfeldCenter.forget A₁.carrier).obj x₁)
        ((DrinfeldCenter.forget A₂.carrier).obj x₂) (𝟙 ((E.functor.obj m).obj n)))
          ((DrinfeldCenter.forget B₁.carrier).obj y₁)
            ((DrinfeldCenter.forget B₂.carrier).obj y₂) := by
  rw [← map_comp_centralComparison E hTA hTB, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm

section Map

variable {x₁ x₁' : DrinfeldCenter A₁.carrier} {x₂ x₂' : DrinfeldCenter A₂.carrier}
  {y₁ y₁' : DrinfeldCenter B₁.carrier} {y₂ y₂' : DrinfeldCenter B₂.carrier}

/-- The transformation of the endofunctors of two pairs of central objects given by two
morphisms. -/
def centralMap (M : FinBimodCat k A₁ B₁) (f : x₁ ⟶ x₁') (g : y₁ ⟶ y₁') :
    centralEnd M x₁ y₁ ⟶ centralEnd M x₁' y₁' :=
  (FinBimodCat.endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
    (M.endCentreFunctor.map (Prod.mkHom f g)))

/-- The transformation given by pairs of morphisms is the product of those of the factors. -/
theorem isProductTransformation_centralMap (f₁ : x₁ ⟶ x₁') (f₂ : x₂ ⟶ x₂') (g₁ : y₁ ⟶ y₁')
    (g₂ : y₂ ⟶ y₂') :
    IsProductTransformation E E (centralComparison E hTA hTB x₁ x₂ y₁ y₂)
      (centralComparison E hTA hTB x₁' x₂' y₁' y₂') (centralMap M f₁ g₁) (centralMap N f₂ g₂)
      (centralMap P ((DrinfeldCenter.pairFunctor hTA).map (Prod.mkHom f₁ f₂))
        ((DrinfeldCenter.pairFunctor hTB).map (Prod.mkHom g₁ g₂))) := by
  refine ⟨isProductVia_central E hTA hTB _ _ _ _, isProductVia_central E hTA hTB _ _ _ _,
    fun m n => ?_⟩
  rw [centralComparison_hom, centralComparison_hom]
  exact comp_pair (actionHomLeft_pairRight (actionHomLeft_pairLeft
      ((DrinfeldCenter.forget A₁.carrier).map f₁) ((DrinfeldCenter.forget A₂.carrier).map f₂)
        (𝟙 ((E.functor.obj m).obj n))) ((DrinfeldCenter.forget B₁.carrier).obj y₁)
          ((DrinfeldCenter.forget B₂.carrier).obj y₂))
    (actionHomRight_pairRight (pairLeft E _ _ (𝟙 ((E.functor.obj m).obj n)))
      ((DrinfeldCenter.forget B₁.carrier).map g₁) ((DrinfeldCenter.forget B₂.carrier).map g₂))

end Map

/-- The two comparisons of a monoidal functor cancel after a composite. -/
theorem comp_comp_δ_comp_μ {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (T : C ⥤ D) [T.Monoidal] {Z W : D} {X Y : C} (f : Z ⟶ W)
    (g : W ⟶ T.obj (X ⊗ Y)) : (f ≫ g ≫ δ T X Y) ≫ μ T X Y = f ≫ g := by
  simp

section Tensor

/-- The composite of the tensorator with morphisms of the acting objects, in the order in which it
is read through pairs. -/
theorem tensorator_comp_act {a a' a'' : A.carrier} {b b' b'' d : B.carrier} (p : P.carrier)
    (q : a ⊗ a' ⟶ a'') {c : b' ⊗ b ⟶ b ⊗ b'} {r : b ⊗ b' ⟶ b''} {r' : b' ⊗ b ⟶ d} {s : d ⟶ b''}
    (h : c ≫ r = r' ≫ s) :
    ((BimoduleCategory.middleAssocIso a (a' ⊙ₗ p) b').inv ⊵ᵣ b ≫
        ((αₗ a a' p).inv ⊵ᵣ b') ⊵ᵣ b ≫ (αᵣ ((a ⊗ a') ⊙ₗ p) b' b).inv ≫
          ((a ⊗ a') ⊙ₗ p) ⊴ᵣ c) ≫ (q ⊵ₗ p) ⊵ᵣ (b ⊗ b') ≫ (a'' ⊙ₗ p) ⊴ᵣ r =
      (((BimoduleCategory.middleAssocIso a (a' ⊙ₗ p) b').inv ⊵ᵣ b ≫
        (((αₗ a a' p).inv ≫ q ⊵ₗ p) ⊵ᵣ b') ⊵ᵣ b) ≫
          (αᵣ (a'' ⊙ₗ p) b' b).inv ≫ (a'' ⊙ₗ p) ⊴ᵣ r') ≫ (a'' ⊙ₗ p) ⊴ᵣ s := by
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [← MonoidalRightAction.actionHomRight_comp, ← h, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The tensorator of the functor to the centre of the endofunctors. -/
def centralTensor (M : FinBimodCat k A₁ B₁) (x x' : DrinfeldCenter A₁.carrier)
    (y y' : DrinfeldCenter B₁.carrier) :
    centralEnd M x' y' ≫ centralEnd M x y ⟶ centralEnd M (x ⊗ x') (y ⊗ y') :=
  (FinBimodCat.endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
    (μ M.endCentreFunctor (x, y) (x', y')))

variable (x₁ x₁' : DrinfeldCenter A₁.carrier) (x₂ x₂' : DrinfeldCenter A₂.carrier)
  (y₁ y₁' : DrinfeldCenter B₁.carrier) (y₂ y₂' : DrinfeldCenter B₂.carrier)

/-- The tensorator for pairs of central objects is the product of those of the factors. -/
theorem isProductTransformation_centralTensor :
    IsProductTransformation E E
      (compComparison (centralComparison E hTA hTB x₁' x₂' y₁' y₂')
        (centralComparison E hTA hTB x₁ x₂ y₁ y₂))
      (centralComparison E hTA hTB (x₁ ⊗ x₁') (x₂ ⊗ x₂') (y₁ ⊗ y₁') (y₂ ⊗ y₂'))
      (centralTensor M x₁ x₁' y₁ y₁') (centralTensor N x₂ x₂' y₂ y₂')
      (centralTensor P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
          ((DrinfeldCenter.pairFunctor hTA).obj (x₁', x₂'))
          ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
          ((DrinfeldCenter.pairFunctor hTB).obj (y₁', y₂')) ≫
        centralMap P (μ (DrinfeldCenter.pairFunctor hTA) (x₁, x₂) (x₁', x₂'))
          (μ (DrinfeldCenter.pairFunctor hTB) (y₁, y₂) (y₁', y₂'))) := by
  refine ⟨isProductVia_comp (isProductVia_central E hTA hTB _ _ _ _)
    (isProductVia_central E hTA hTB _ _ _ _), isProductVia_central E hTA hTB _ _ _ _,
    fun m n => ?_⟩
  let a₁ := (DrinfeldCenter.forget A₁.carrier).obj x₁
  let a₁' := (DrinfeldCenter.forget A₁.carrier).obj x₁'
  let a₂ := (DrinfeldCenter.forget A₂.carrier).obj x₂
  let a₂' := (DrinfeldCenter.forget A₂.carrier).obj x₂'
  let b₁ := (DrinfeldCenter.forget B₁.carrier).obj y₁
  let b₁' := (DrinfeldCenter.forget B₁.carrier).obj y₁'
  let b₂ := (DrinfeldCenter.forget B₂.carrier).obj y₂
  let b₂' := (DrinfeldCenter.forget B₂.carrier).obj y₂'
  let p := (E.functor.obj m).obj n
  have h₁ := actionHomLeft_pairRight (middle_pairRight_pairLeft a₁ a₂ (pairLeft E a₁' a₂' (𝟙 p))
    b₁' b₂') b₁ b₂
  have h₂ := actionHomLeft_pairRight (actionHomLeft_pairRight ((Category.assoc _ _ _).trans
    (associator_pairLeft a₁ a₁' a₂ a₂' (𝟙 p))) b₁' b₂') b₁ b₂
  have h₃ := (Category.assoc _ _ _).trans
    (associator_pairRight (pairLeft E (a₁ ⊗ a₁') (a₂ ⊗ a₂') (𝟙 p)) b₁' b₁ b₂' b₂)
  have h₄ := actionHomRight_pairRight (pairLeft E (a₁ ⊗ a₁') (a₂ ⊗ a₂') (𝟙 p))
    (DrinfeldCenter.halfBraiding y₁ b₁').inv (DrinfeldCenter.halfBraiding y₂ b₂').inv
  have hβ : (DrinfeldCenter.halfBraiding ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
      (TB.functor.obj (b₁', b₂'))).inv ≫ μ TB.functor (b₁, b₂) (b₁', b₂') =
      μ TB.functor (b₁', b₂') (b₁, b₂) ≫
        TB.functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding y₁ b₁').inv
          (DrinfeldCenter.halfBraiding y₂ b₂').inv) :=
    (congrArg (· ≫ μ TB.functor (b₁, b₂) (b₁', b₂'))
      (halfBraiding_pair_inv hTB y₁ y₂ b₁' b₂')).trans
        (comp_comp_δ_comp_μ TB.functor (X := (b₁, b₂)) (Y := (b₁', b₂'))
          (μ TB.functor (b₁', b₂') (b₁, b₂)) (TB.functor.map
            (Prod.mkHom (DrinfeldCenter.halfBraiding y₁ b₁').inv
              (DrinfeldCenter.halfBraiding y₂ b₂').inv)))
  have hP := (congrArg (· ≫ (centralMap P (μ (DrinfeldCenter.pairFunctor hTA) (x₁, x₂) (x₁', x₂'))
      (μ (DrinfeldCenter.pairFunctor hTB) (y₁, y₂) (y₁', y₂'))).1.app p)
    (P.μ_endCentreFunctor_app ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
      ((DrinfeldCenter.pairFunctor hTA).obj (x₁', x₂'))
      ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
      ((DrinfeldCenter.pairFunctor hTB).obj (y₁', y₂')) p)).trans
    (tensorator_comp_act p (μ TA.functor (a₁, a₂) (a₁', a₂')) hβ)
  have hs : (compComparison (centralComparison E hTA hTB x₁' x₂' y₁' y₂')
      (centralComparison E hTA hTB x₁ x₂ y₁ y₂) m n).hom =
      pairRight E (pairLeft E a₁ a₂ (pairRight E (pairLeft E a₁' a₂' (𝟙 p)) b₁' b₂')) b₁ b₂ :=
    (map_comp_centralComparison E hTA hTB x₁ x₂ y₁ y₂ _).trans
      (congrArg (fun u => pairRight E (pairLeft E a₁ a₂ u) b₁ b₂)
        (centralComparison_hom E hTA hTB x₁' x₂' y₁' y₂' m n))
  refine (congrArg (· ≫ _) hP).trans ?_
  rw [hs, centralComparison_hom]
  refine (comp_pair (comp_pair (comp_pair h₁ h₂) h₃) h₄).trans
    (congrArg (_ ≫ ·) (congrArg₂ (TensorCat.bimap E.functor) ?_ ?_))
  · refine Eq.trans ?_ (M.μ_endCentreFunctor_app x₁ x₁' y₁ y₁' m).symm
    simp only [Category.assoc]
    rfl
  · refine Eq.trans ?_ (N.μ_endCentreFunctor_app x₂ x₂' y₂ y₂' n).symm
    simp only [Category.assoc]
    rfl

end Tensor

section Unit

/-- The composite of the unit constraints with morphisms of the acting objects, in the order in
which it is read through pairs. -/
theorem unit_comp_act {a : A.carrier} {b : B.carrier} (p : P.carrier) (q : 𝟙_ A.carrier ⟶ a)
    (r : 𝟙_ B.carrier ⟶ b) :
    ((λₗ p).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ p)).inv) ≫
        (q ⊵ₗ p) ⊵ᵣ 𝟙_ B.carrier ≫ (a ⊙ₗ p) ⊴ᵣ r =
      ((λₗ p).inv ≫ q ⊵ₗ p) ≫ (ρᵣ (a ⊙ₗ p)).inv ≫ (a ⊙ₗ p) ⊴ᵣ r := by
  simp only [Category.assoc]
  rw [MonoidalRightAction.actionUnitIso_inv_naturality_assoc]

/-- The unit constraint of the functor to the centre of the endofunctors. -/
def centralUnit (M : FinBimodCat k A₁ B₁) :
    𝟙 M ⟶ centralEnd M (𝟙_ (DrinfeldCenter A₁.carrier)) (𝟙_ (DrinfeldCenter B₁.carrier)) :=
  (FinBimodCat.endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map (ε M.endCentreFunctor))

/-- The unit constraint for pairs of central objects is the product of those of the factors. -/
theorem isProductTransformation_centralUnit :
    IsProductTransformation E E (idComparison E) (centralComparison E hTA hTB (𝟙_ _) (𝟙_ _)
      (𝟙_ _) (𝟙_ _)) (centralUnit M) (centralUnit N)
      (centralUnit P ≫ centralMap P (ε (DrinfeldCenter.pairFunctor hTA))
        (ε (DrinfeldCenter.pairFunctor hTB))) := by
  refine ⟨isProductVia_id E, isProductVia_central E hTA hTB _ _ _ _, fun m n => ?_⟩
  let p := (E.functor.obj m).obj n
  have h := comp_pair ((Category.assoc _ _ _).trans (unitor_pairLeft (E := E) (𝟙 p)))
    ((Category.assoc _ _ _).trans
      (unitor_pairRight (E := E) (pairLeft E (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) (𝟙 p))))
  rw [centralComparison_hom]
  refine (congrArg (· ≫ _) ((congrArg (· ≫ (centralMap P (ε (DrinfeldCenter.pairFunctor hTA))
    (ε (DrinfeldCenter.pairFunctor hTB))).1.app p) (P.ε_endCentreFunctor_app p)).trans
      (unit_comp_act p (ε TA.functor) (ε TB.functor)))).trans
    (h.trans (congrArg (_ ≫ ·) (congrArg₂ (TensorCat.bimap E.functor) ?_ ?_)))
  · exact (M.ε_endCentreFunctor_app m).symm
  · exact (N.ε_endCentreFunctor_app n).symm

end Unit

section Lineator

variable {M' : FinBimodCat k A₁ B₁} {N' : FinBimodCat k A₂ B₂} {P' : FinBimodCat k A B}
  {E} {E' : FinBimodCat.ExternalProduct M' N' TA TB P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
  {e : ProductComparison E E' F G H}

/-- The left lineator of a product of functors, through pairs. -/
theorem lineator_pairLeft (he : IsProductVia E E' F G H e) (a₁ : A₁.carrier) (a₂ : A₂.carrier)
    {p : P.carrier} {m : M.carrier} {n : N.carrier} (u : p ⟶ (E.functor.obj m).obj n) :
    μₗ H.toFunctor (TA.functor.obj (a₁, a₂)) p ≫ H.toFunctor.map (pairLeft E a₁ a₂ u) ≫
        (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom =
      pairLeft E' a₁ a₂ (H.toFunctor.map u ≫ (e m n).hom) ≫
        bimap E'.functor (μₗ F.toFunctor a₁ m) (μₗ G.toFunctor a₂ n) := by
  have h : H.toFunctor.map (E.leftIso a₁ a₂ m n).hom ≫
        δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ (e m n).hom) =
      (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom ≫
        bimap E'.functor (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) ≫
          (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).hom :=
    (he.2.1 a₁ a₂ m n).trans (by rw [bimap_def_assoc])
  have hb : bimap E'.functor (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) ≫
      bimap E'.functor (μₗ F.toFunctor a₁ m) (μₗ G.toFunctor a₂ n) = 𝟙 _ := by
    rw [← bimap_comp]
    simp [TensorCat.bimap]
  have h' : μₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
        H.toFunctor.map (E.leftIso a₁ a₂ m n).inv ≫ (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom =
      TA.functor.obj (a₁, a₂) ⊴ₗ (e m n).hom ≫
        (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).inv ≫
          bimap E'.functor (μₗ F.toFunctor a₁ m) (μₗ G.toFunctor a₂ n) := by
    rw [← cancel_epi (H.toFunctor.map (E.leftIso a₁ a₂ m n).hom ≫
      δₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n))]
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.hom_inv_id_assoc, hb, Category.comp_id,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← H.toFunctor.map_comp_assoc, Iso.hom_inv_id,
      H.toFunctor.map_id, Category.id_comp]
  simp only [pairLeft, Functor.map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← h', μₗ_naturality_right_assoc]

/-- The right lineator of a product of functors, through pairs. -/
theorem lineator_pairRight (he : IsProductVia E E' F G H e) {p : P.carrier} {m : M.carrier}
    {n : N.carrier} (u : p ⟶ (E.functor.obj m).obj n) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    μᵣ H.toFunctor p (TB.functor.obj (b₁, b₂)) ≫ H.toFunctor.map (pairRight E u b₁ b₂) ≫
        (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom =
      pairRight E' (H.toFunctor.map u ≫ (e m n).hom) b₁ b₂ ≫
        bimap E'.functor (μᵣ F.toFunctor m b₁) (μᵣ G.toFunctor n b₂) := by
  have h : H.toFunctor.map (E.rightIso m n b₁ b₂).hom ≫
        δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
          ((e m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) =
      (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
        bimap E'.functor (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫
          (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).hom :=
    (he.2.2 m n b₁ b₂).trans (by rw [bimap_def_assoc])
  have hb : bimap E'.functor (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫
      bimap E'.functor (μᵣ F.toFunctor m b₁) (μᵣ G.toFunctor n b₂) = 𝟙 _ := by
    rw [← bimap_comp]
    simp [TensorCat.bimap]
  have h' : μᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
        H.toFunctor.map (E.rightIso m n b₁ b₂).inv ≫ (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom =
      (e m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
        (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).inv ≫
          bimap E'.functor (μᵣ F.toFunctor m b₁) (μᵣ G.toFunctor n b₂) := by
    rw [← cancel_epi (H.toFunctor.map (E.rightIso m n b₁ b₂).hom ≫
      δᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)))]
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.hom_inv_id_assoc, hb, Category.comp_id,
      Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← H.toFunctor.map_comp_assoc, Iso.hom_inv_id,
      H.toFunctor.map_id, Category.id_comp]
  simp only [pairRight, Functor.map_comp, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← h', μᵣ_naturality_left_assoc]

end Lineator

section Exchange

variable (x₁ : DrinfeldCenter A₁.carrier) (x₂ : DrinfeldCenter A₂.carrier)
  (y₁ : DrinfeldCenter B₁.carrier) (y₂ : DrinfeldCenter B₂.carrier)

/-- The half-braiding of the endofunctor of a pair of central objects. -/
def centralExchange (M : FinBimodCat k A₁ B₁) (x : DrinfeldCenter A₁.carrier)
    (y : DrinfeldCenter B₁.carrier) (F : M ⟶ M) :
    F ≫ centralEnd M x y ⟶ centralEnd M x y ≫ F :=
  (FinBimodCat.endCat.toHom M).map
    (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (x, y)) (MonoidalOpposite.mop F)).hom

/-- The half-braiding for pairs of central objects at a product of endofunctors is the product of
those of the factors. -/
theorem isProductTransformation_centralExchange {F : M ⟶ M} {G : N ⟶ N} {H : P ⟶ P}
    {e : ProductComparison E E F G H} (he : IsProductVia E E F G H e) :
    IsProductTransformation E E (compComparison e (centralComparison E hTA hTB x₁ x₂ y₁ y₂))
      (compComparison (centralComparison E hTA hTB x₁ x₂ y₁ y₂) e) (centralExchange M x₁ y₁ F)
      (centralExchange N x₂ y₂ G)
      (centralExchange P ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂))
        ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂)) H) := by
  refine ⟨isProductVia_comp he (isProductVia_central E hTA hTB _ _ _ _),
    isProductVia_comp (isProductVia_central E hTA hTB _ _ _ _) he, fun m n => ?_⟩
  let a₁ := (DrinfeldCenter.forget A₁.carrier).obj x₁
  let a₂ := (DrinfeldCenter.forget A₂.carrier).obj x₂
  let b₁ := (DrinfeldCenter.forget B₁.carrier).obj y₁
  let b₂ := (DrinfeldCenter.forget B₂.carrier).obj y₂
  let p := (E.functor.obj m).obj n
  have h₁ := actionHomLeft_pairRight (lineator_pairLeft he a₁ a₂ (𝟙 p)) b₁ b₂
  have h₂ := lineator_pairRight he (pairLeft E a₁ a₂ (𝟙 p)) b₁ b₂
  have hs : (compComparison e (centralComparison E hTA hTB x₁ x₂ y₁ y₂) m n).hom =
      pairRight E (pairLeft E a₁ a₂ (H.toFunctor.map (𝟙 p) ≫ (e m n).hom)) b₁ b₂ :=
    (map_comp_centralComparison E hTA hTB x₁ x₂ y₁ y₂ (e m n).hom).trans
      (by rw [H.toFunctor.map_id, Category.id_comp])
  have ht : (compComparison (centralComparison E hTA hTB x₁ x₂ y₁ y₂) e m n).hom =
      H.toFunctor.map (pairRight E (pairLeft E a₁ a₂ (𝟙 p)) b₁ b₂) ≫
        (e ((a₁ ⊙ₗ m) ⊙ᵣ b₁) ((a₂ ⊙ₗ n) ⊙ᵣ b₂)).hom :=
    congrArg (fun u => H.toFunctor.map u ≫ (e ((a₁ ⊙ₗ m) ⊙ᵣ b₁) ((a₂ ⊙ₗ n) ⊙ᵣ b₂)).hom)
      (centralComparison_hom E hTA hTB x₁ x₂ y₁ y₂ m n)
  rw [hs, ht]
  refine (congrArg (· ≫ _) (P.endCentreFunctor_halfBraiding_app
    ((DrinfeldCenter.pairFunctor hTA).obj (x₁, x₂)) ((DrinfeldCenter.pairFunctor hTB).obj (y₁, y₂))
    (MonoidalOpposite.mop H) p)).trans ((comp_pair h₁ h₂).trans
      (congrArg (_ ≫ ·) (congrArg₂ (TensorCat.bimap E.functor) ?_ ?_)))
  · exact (M.endCentreFunctor_halfBraiding_app x₁ y₁ (MonoidalOpposite.mop F) m).symm
  · exact (N.endCentreFunctor_halfBraiding_app x₂ y₂ (MonoidalOpposite.mop G) n).symm

end Exchange

end FurtherTheorems.CentreMonoidality
