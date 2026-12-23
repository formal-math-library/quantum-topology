/-
Pairs of central objects acting on a product of bimodule categories.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.WittRelation.CenterProduct
import Canon.TensorCat.TC.Subcategory

/-!
# The action of a pair of central objects on a product

Let `E` present `P` as the product of the bimodule categories `M` and `N`. A pair of central objects
`X` of `A₁` and `Y` of `A₂` gives a central object `X ⊠ Y` of `A₁ ⊠ A₂`, and acting by it on `P` is
the product of the action of `X` on `M` and of the action of `Y` on `N`; in the same way on the
right.

* `FurtherTheorems.CentreMonoidality.isProductVia_actCenter`, `.isProductVia_actCenterRight`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (E : FinBimodCat.ExternalProduct M N TA TB P)

/-- The isomorphisms `(x ⊠ y) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ (y ⊙ₗ n)` are natural. -/
theorem leftIso_inv_naturality {x x' : A₁.carrier} {y y' : A₂.carrier} {m m' : M.carrier}
    {n n' : N.carrier} (a : x ⟶ x') (b : y ⟶ y') (f : m ⟶ m') (g : n ⟶ n') :
    (TA.functor.map (Prod.mkHom a b) ⊙ₗₘ
        ((E.functor.map f).app n ≫ (E.functor.obj m').map g)) ≫ (E.leftIso x' y' m' n').inv =
      (E.leftIso x y m n).inv ≫ (E.functor.map (a ⊙ₗₘ f)).app (y ⊙ₗ n) ≫
        (E.functor.obj (x' ⊙ₗ m')).map (b ⊙ₗₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
  exact (E.leftIso_naturality a b f g).symm

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (x ⊠ y) ≅ (m ⊙ᵣ x) ⊠ (n ⊙ᵣ y)` are natural. -/
theorem rightIso_inv_naturality {x x' : B₁.carrier} {y y' : B₂.carrier} {m m' : M.carrier}
    {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') (a : x ⟶ x') (b : y ⟶ y') :
    (((E.functor.map f).app n ≫ (E.functor.obj m').map g) ⊙ᵣₘ
        TB.functor.map (Prod.mkHom a b)) ≫ (E.rightIso m' n' x' y').inv =
      (E.rightIso m n x y).inv ≫ (E.functor.map (f ⊙ᵣₘ a)).app (n ⊙ᵣ y) ≫
        (E.functor.obj (m' ⊙ᵣ x')).map (g ⊙ᵣₘ b) := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
  exact (E.rightIso_naturality f g a b).symm

/-- The isomorphisms `(x ⊠ y) ⊙ₗ (m ⊠ n) ≅ (x ⊙ₗ m) ⊠ (y ⊙ₗ n)` take the exchange of `x ⊠ y` and
`a₁ ⊠ a₂` given by morphisms `b₁ : x ⊗ a₁ ⟶ a₁ ⊗ x` and `b₂ : y ⊗ a₂ ⟶ a₂ ⊗ y` to the exchanges
given by `b₁` and `b₂`. -/
theorem leftIso_comp_exchange (x a₁ : A₁.carrier) (y a₂ : A₂.carrier) (m : M.carrier)
    (n : N.carrier) (b₁ : x ⊗ a₁ ⟶ a₁ ⊗ x) (b₂ : y ⊗ a₂ ⟶ a₂ ⊗ y) :
    TA.functor.obj (x, y) ⊴ₗ (E.leftIso a₁ a₂ m n).hom ≫
        ((αₗ (TA.functor.obj (x, y)) (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)).inv ≫
          (μ TA.functor (x, y) (a₁, a₂) ≫ TA.functor.map (Prod.mkHom b₁ b₂) ≫
            δ TA.functor (a₁, a₂) (x, y)) ⊵ₗ (E.functor.obj m).obj n ≫
          (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (x, y)) ((E.functor.obj m).obj n)).hom) ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso x y m n).inv =
      (E.leftIso x y (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).inv ≫
        (E.functor.map ((αₗ x a₁ m).inv ≫ b₁ ⊵ₗ m ≫ (αₗ a₁ x m).hom)).app _ ≫
          (E.functor.obj _).map ((αₗ y a₂ n).inv ≫ b₂ ⊵ₗ n ≫ (αₗ a₂ y n).hom) ≫
            (E.leftIso a₁ a₂ (x ⊙ₗ m) (y ⊙ₗ n)).hom := by
  have assoc₁ := E.leftIso_associativity x a₁ y a₂ m n
  have assoc₂ := E.leftIso_associativity a₁ x a₂ y m n
  have nat₁ := E.leftIso_naturality b₁ b₂ (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id] at nat₁
  have hδμ : δ TA.functor (x, y) (a₁, a₂) ⊵ₗ (E.functor.obj m).obj n ≫
      μ TA.functor (x, y) (a₁, a₂) ⊵ₗ (E.functor.obj m).obj n = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ]
    exact MonoidalLeftAction.id_actionHomLeft _ _
  rw [← cancel_epi ((E.functor.map (αₗ x a₁ m).hom).app ((y ⊗ a₂) ⊙ₗ n) ≫
      (E.functor.obj (x ⊙ₗ a₁ ⊙ₗ m)).map (αₗ y a₂ n).hom ≫
        (E.leftIso x y (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% assoc₁, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% hδμ, ← reassoc_of% nat₁, ← reassoc_of% assoc₂,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ (x ⊠ y) ≅ (m ⊙ᵣ x) ⊠ (n ⊙ᵣ y)` take the exchange of `x ⊠ y` and
`c₁ ⊠ c₂` given by morphisms `b₁ : c₁ ⊗ x ⟶ x ⊗ c₁` and `b₂ : c₂ ⊗ y ⟶ y ⊗ c₂` to the exchanges
given by `b₁` and `b₂`. -/
theorem rightIso_comp_exchange (x c₁ : B₁.carrier) (y c₂ : B₂.carrier) (m : M.carrier)
    (n : N.carrier) (b₁ : c₁ ⊗ x ⟶ x ⊗ c₁) (b₂ : c₂ ⊗ y ⟶ y ⊗ c₂) :
    (E.rightIso m n c₁ c₂).hom ⊵ᵣ TB.functor.obj (x, y) ≫
        ((αᵣ ((E.functor.obj m).obj n) (TB.functor.obj (c₁, c₂)) (TB.functor.obj (x, y))).inv ≫
          (E.functor.obj m).obj n ⊴ᵣ (μ TB.functor (c₁, c₂) (x, y) ≫
            TB.functor.map (Prod.mkHom b₁ b₂) ≫ δ TB.functor (x, y) (c₁, c₂)) ≫
          (αᵣ ((E.functor.obj m).obj n) (TB.functor.obj (x, y)) (TB.functor.obj (c₁, c₂))).hom) ≫
        (E.rightIso m n x y).inv ⊵ᵣ TB.functor.obj (c₁, c₂) =
      (E.rightIso (m ⊙ᵣ c₁) (n ⊙ᵣ c₂) x y).inv ≫
        (E.functor.map ((αᵣ m c₁ x).inv ≫ m ⊴ᵣ b₁ ≫ (αᵣ m x c₁).hom)).app _ ≫
          (E.functor.obj _).map ((αᵣ n c₂ y).inv ≫ n ⊴ᵣ b₂ ≫ (αᵣ n y c₂).hom) ≫
            (E.rightIso (m ⊙ᵣ x) (n ⊙ᵣ y) c₁ c₂).hom := by
  have assoc₁ := E.rightIso_associativity m n c₁ x c₂ y
  have assoc₂ := E.rightIso_associativity m n x c₁ y c₂
  have nat₁ := E.rightIso_naturality (𝟙 m) (𝟙 n) b₁ b₂
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at nat₁
  have hδμ : (E.functor.obj m).obj n ⊴ᵣ δ TB.functor (c₁, c₂) (x, y) ≫
      (E.functor.obj m).obj n ⊴ᵣ μ TB.functor (c₁, c₂) (x, y) = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.δ_μ]
    exact MonoidalRightAction.actionHomRight_id _ _
  rw [← cancel_epi ((E.functor.map (αᵣ m c₁ x).hom).app (n ⊙ᵣ (c₂ ⊗ y)) ≫
      (E.functor.obj ((m ⊙ᵣ c₁) ⊙ᵣ x)).map (αᵣ n c₂ y).hom ≫
        (E.rightIso (m ⊙ᵣ c₁) (n ⊙ᵣ c₂) x y).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% assoc₁, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hδμ, ← reassoc_of% nat₁, ← reassoc_of% assoc₂,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]

variable (hTA : IsDeligneProduct k TA.functor) (hTB : IsDeligneProduct k TB.functor)

/-- The comparison of the left action of a pair of central objects with their actions. -/
def actCenterPairComparison (X : DrinfeldCenter A₁.carrier) (Y : DrinfeldCenter A₂.carrier) :
    ProductComparison E E (M.actCenter.obj X) (N.actCenter.obj Y)
      (P.actCenter.obj ((DrinfeldCenter.pairFunctor hTA).obj (X, Y))) :=
  fun m n => (E.leftIso ((DrinfeldCenter.forget A₁.carrier).obj X)
    ((DrinfeldCenter.forget A₂.carrier).obj Y) m n).symm

/-- The left action of a pair of central objects on a product is the product of their actions. -/
theorem isProductVia_actCenter (X : DrinfeldCenter A₁.carrier) (Y : DrinfeldCenter A₂.carrier) :
    IsProductVia E E (M.actCenter.obj X) (N.actCenter.obj Y)
      (P.actCenter.obj ((DrinfeldCenter.pairFunctor hTA).obj (X, Y)))
      (actCenterPairComparison E hTA X Y) := by
  let x := (DrinfeldCenter.forget A₁.carrier).obj X
  let y := (DrinfeldCenter.forget A₂.carrier).obj Y
  refine ⟨fun {m m' n n'} f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · have h := leftIso_inv_naturality E (𝟙 x) (𝟙 y) f g
    rw [show TA.functor.map (Prod.mkHom (𝟙 x) (𝟙 y)) = 𝟙 (TA.functor.obj (x, y)) from
      TA.functor.map_id (x, y), MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.id_actionHom] at h
    exact h
  · have h := leftIso_comp_exchange E x a₁ y a₂ m n (DrinfeldCenter.halfBraiding X a₁).hom
      (DrinfeldCenter.halfBraiding Y a₂).hom
    have h' := DrinfeldCenter.halfBraiding_pairObj_obj hTA X Y (a₁, a₂)
    rw [pushHalfBraiding_hom] at h'
    rw [← show (DrinfeldCenter.halfBraiding ((DrinfeldCenter.pairFunctor hTA).obj (X, Y))
        (TA.functor.obj (a₁, a₂))).hom = μ TA.functor (x, y) (a₁, a₂) ≫
          TA.functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding X a₁).hom
            (DrinfeldCenter.halfBraiding Y a₂).hom) ≫ δ TA.functor (a₁, a₂) (x, y) from h'] at h
    exact h
  · have h := E.middle x y m n b₁ b₂
    change TA.functor.obj (x, y) ⊴ₗ (E.rightIso m n b₁ b₂).hom ≫
        (BimoduleCategory.middleAssocIso (TA.functor.obj (x, y)) ((E.functor.obj m).obj n)
          (TB.functor.obj (b₁, b₂))).inv ≫ (E.leftIso x y m n).inv ⊵ᵣ TB.functor.obj (b₁, b₂) =
      (E.leftIso x y (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).inv ≫
        (E.functor.map (BimoduleCategory.middleAssocIso x m b₁).inv).app (y ⊙ₗ n ⊙ᵣ b₂) ≫
          (E.functor.obj _).map (BimoduleCategory.middleAssocIso y n b₂).inv ≫
            (E.rightIso (x ⊙ₗ m) (y ⊙ₗ n) b₁ b₂).hom
    rw [← cancel_epi ((E.functor.map (BimoduleCategory.middleAssocIso x m b₁).hom).app
        ((y ⊙ₗ n) ⊙ᵣ b₂) ≫ (E.functor.obj (x ⊙ₗ m ⊙ᵣ b₁)).map
          (BimoduleCategory.middleAssocIso y n b₂).hom ≫
            (E.leftIso x y (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom)]
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]

/-- The inverse of the half-braiding of a pair of central objects at a pair. -/
theorem halfBraiding_pair_inv (X : DrinfeldCenter B₁.carrier) (Y : DrinfeldCenter B₂.carrier)
    (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (DrinfeldCenter.halfBraiding ((DrinfeldCenter.pairFunctor hTB).obj (X, Y))
        (TB.functor.obj (b₁, b₂))).inv =
      μ TB.functor (b₁, b₂) ((DrinfeldCenter.forget B₁.carrier).obj X,
          (DrinfeldCenter.forget B₂.carrier).obj Y) ≫
        TB.functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding X b₁).inv
          (DrinfeldCenter.halfBraiding Y b₂).inv) ≫
          δ TB.functor ((DrinfeldCenter.forget B₁.carrier).obj X,
            (DrinfeldCenter.forget B₂.carrier).obj Y) (b₁, b₂) := by
  rw [show DrinfeldCenter.halfBraiding ((DrinfeldCenter.pairFunctor hTB).obj (X, Y))
      (TB.functor.obj (b₁, b₂)) = pushHalfBraiding TB.functor
        (DrinfeldCenter.prodHalfBraiding X Y) (b₁, b₂) from
    Iso.ext (DrinfeldCenter.halfBraiding_pairObj_obj hTB X Y (b₁, b₂))]
  exact Category.assoc _ _ _

/-- The comparison of the right action of a pair of central objects with their actions. -/
def actCenterRightPairComparison (X : DrinfeldCenter B₁.carrier) (Y : DrinfeldCenter B₂.carrier) :
    ProductComparison E E (M.actCenterRight.obj X) (N.actCenterRight.obj Y)
      (P.actCenterRight.obj ((DrinfeldCenter.pairFunctor hTB).obj (X, Y))) :=
  fun m n => (E.rightIso m n ((DrinfeldCenter.forget B₁.carrier).obj X)
    ((DrinfeldCenter.forget B₂.carrier).obj Y)).symm

/-- The right action of a pair of central objects on a product is the product of their actions. -/
theorem isProductVia_actCenterRight (X : DrinfeldCenter B₁.carrier)
    (Y : DrinfeldCenter B₂.carrier) :
    IsProductVia E E (M.actCenterRight.obj X) (N.actCenterRight.obj Y)
      (P.actCenterRight.obj ((DrinfeldCenter.pairFunctor hTB).obj (X, Y)))
      (actCenterRightPairComparison E hTB X Y) := by
  let x := (DrinfeldCenter.forget B₁.carrier).obj X
  let y := (DrinfeldCenter.forget B₂.carrier).obj Y
  refine ⟨fun {m m' n n'} f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · have h := rightIso_inv_naturality E f g (𝟙 x) (𝟙 y)
    rw [show TB.functor.map (Prod.mkHom (𝟙 x) (𝟙 y)) = 𝟙 (TB.functor.obj (x, y)) from
      TB.functor.map_id (x, y), MonoidalRightAction.actionHom_id,
      MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id] at h
    exact h
  · have h := E.middle a₁ a₂ m n x y
    change (E.leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (x, y) ≫
        (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
          (TB.functor.obj (x, y))).hom ≫ TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n x y).inv =
      (E.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) x y).inv ≫
        (E.functor.map (BimoduleCategory.middleAssocIso a₁ m x).hom).app ((a₂ ⊙ₗ n) ⊙ᵣ y) ≫
          (E.functor.obj _).map (BimoduleCategory.middleAssocIso a₂ n y).hom ≫
            (E.leftIso a₁ a₂ (m ⊙ᵣ x) (n ⊙ᵣ y)).hom
    rw [← cancel_epi (E.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) x y).hom, ← reassoc_of% h,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id, Iso.hom_inv_id_assoc]
  · have h := rightIso_comp_exchange E x b₁ y b₂ m n (DrinfeldCenter.halfBraiding X b₁).inv
      (DrinfeldCenter.halfBraiding Y b₂).inv
    rw [← halfBraiding_pair_inv hTB X Y b₁ b₂] at h
    exact h

end FurtherTheorems.CentreMonoidality
