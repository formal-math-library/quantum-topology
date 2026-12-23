import Canon.TensorCat.TC.Product

/-!
# Morphisms of a Deligne tensor product of bimodule categories

The morphism `f ⊠ g` of two morphisms in the factors of a Deligne tensor product, and the
naturality of the comparison of the actions in terms of it.
-/

namespace Published2.ExternalProduct

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
  (X : FinBimodCat.ExternalProduct M N TA TB P)

/-- The morphism `f ⊠ g` from `m ⊠ n` to `m' ⊠ n'`. -/
abbrev map₂ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    (X.functor.obj m).obj n ⟶ (X.functor.obj m').obj n' :=
  (Functor.uncurry.obj X.functor).map (X := (m, n)) (Y := (m', n')) (Prod.mkHom f g)

/-- The product of morphisms is compatible with composition. -/
@[reassoc]
theorem map₂_comp {m m' m'' : M.carrier} {n n' n'' : N.carrier} (f : m ⟶ m') (g : n ⟶ n')
    (f' : m' ⟶ m'') (g' : n' ⟶ n'') : map₂ X f g ≫ map₂ X f' g' = map₂ X (f ≫ f') (g ≫ g') :=
  ((Functor.uncurry.obj X.functor).map_comp (X := (m, n)) (Y := (m', n')) (Z := (m'', n''))
    (Prod.mkHom f g) (Prod.mkHom f' g')).symm

/-- The comparison of the left actions is natural. -/
@[reassoc]
theorem map₂_leftIso {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} {m m' : M.carrier}
      {n n' : N.carrier} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n') :
    map₂ X (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h) ≫ (X.leftIso a₁' a₂' m' n').hom =
      (X.leftIso a₁ a₂ m n).hom ≫ (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ map₂ X g h) :=
  (Category.assoc _ _ _).trans (X.leftIso_naturality f₁ f₂ g h)

/-- The comparison of the right actions is natural. -/
@[reassoc]
theorem map₂_rightIso {m m' : M.carrier} {n n' : N.carrier} {b₁ b₁' : B₁.carrier}
      {b₂ b₂' : B₂.carrier} (g : m ⟶ m') (h : n ⟶ n') (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    map₂ X (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂) ≫ (X.rightIso m' n' b₁' b₂').hom =
      (X.rightIso m n b₁ b₂).hom ≫ (map₂ X g h ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂)) :=
  (Category.assoc _ _ _).trans (X.rightIso_naturality g h f₁ f₂)

/-- The comparison of the left actions is natural in the objects of the bimodule categories. -/
@[reassoc]
theorem map₂_whisker_leftIso (a₁ : A₁.carrier) (a₂ : A₂.carrier) {m m' : M.carrier}
    {n n' : N.carrier} (g : m ⟶ m') (h : n ⟶ n') :
    map₂ X (a₁ ⊴ₗ g) (a₂ ⊴ₗ h) ≫ (X.leftIso a₁ a₂ m' n').hom =
      (X.leftIso a₁ a₂ m n).hom ≫ (TA.functor.obj (a₁, a₂) ⊴ₗ map₂ X g h) := by
  rw [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.id_actionHom,
    ← MonoidalLeftAction.id_actionHom, map₂_leftIso, ← TA.functor.map_id]
  rfl

/-- The comparison of the right actions is natural in the objects of the bimodule categories. -/
@[reassoc]
theorem map₂_whisker_rightIso {m m' : M.carrier} {n n' : N.carrier} (g : m ⟶ m') (h : n ⟶ n')
    (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    map₂ X (g ⊵ᵣ b₁) (h ⊵ᵣ b₂) ≫ (X.rightIso m' n' b₁ b₂).hom =
      (X.rightIso m n b₁ b₂).hom ≫ (map₂ X g h ⊵ᵣ TB.functor.obj (b₁, b₂)) := by
  rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_id,
    ← MonoidalRightAction.actionHom_id, map₂_rightIso, ← TB.functor.map_id]
  rfl

end Published2.ExternalProduct
