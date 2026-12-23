import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear

/-!
# External products as linear functors of two variables

The external product of two bimodule categories is a universal functor of two variables with
isomorphisms that carry the componentwise actions to those of the products.  These isomorphisms and
their laws are the same as a left and a right linear structure on the functor, over the functors
that present the acting tensor categories as products, that are compatible with each other.

## Main results

* `Published2.Links.DeligneProduct.externalProductEquiv`
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Published2.Links.DeligneProduct

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M] {U : X ⥤ W} [U.Monoidal]
  {V : Y ⥤ M}

private theorem left_naturality [MonoidalLeftAction X Y] [MonoidalLeftAction W M]
    (l : LeftLinearOver U V) {x x' : X} {y y' : Y} (f : x ⟶ x') (g : y ⟶ y') :
    V.map (f ⊙ₗₘ g) ≫ (l.iso x' y').hom = (l.iso x y).hom ≫ (U.map f ⊙ₗₘ V.map g) := by
  rw [MonoidalLeftAction.actionHom_def, Functor.map_comp, Category.assoc, l.naturality_right,
    ← Category.assoc, l.naturality_left, Category.assoc, ← MonoidalLeftAction.actionHom_def]

private theorem right_naturality [MonoidalRightAction X Y] [MonoidalRightAction W M]
    (r : RightLinearOver U V) {x x' : X} {y y' : Y} (g : y ⟶ y') (f : x ⟶ x') :
    V.map (g ⊙ᵣₘ f) ≫ (r.iso y' x').hom = (r.iso y x).hom ≫ (V.map g ⊙ᵣₘ U.map f) := by
  rw [MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc, r.naturality_right,
    ← Category.assoc, r.naturality_left, Category.assoc, ← MonoidalRightAction.actionHom_def]

end

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

/-- The structures of an external product, `TensorCat.FinBimodCat.ExternalProduct`, are the
universal functors of two variables with compatible left and right linear structures; the left
linear structure is `TensorCat.FinBimodCat.ExternalProduct.leftLinearOver`. -/
def externalProductEquiv : FinBimodCat.ExternalProduct M N TA TB P ≃
    (F : {F : M.carrier ⥤ N.carrier ⥤ P.carrier // IsDeligneTensorProduct k F}) ×
      {x : LeftLinearOver TA.functor (Functor.uncurry.obj F.1) ×
        RightLinearOver TB.functor (Functor.uncurry.obj F.1) // IsBilinearOver x.1 x.2} where
  toFun e := ⟨⟨e.functor, e.isDeligneTensorProduct⟩,
    ⟨(e.leftLinearOver, e.rightLinearOver), e.isBilinearOver⟩⟩
  invFun x :=
    { functor := x.1.1
      isDeligneTensorProduct := x.1.2
      leftIso a₁ a₂ m n := x.2.1.1.iso (a₁, a₂) (m, n)
      rightIso m n b₁ b₂ := x.2.1.2.iso (m, n) (b₁, b₂)
      leftIso_naturality f₁ f₂ g h := (Category.assoc _ _ _).symm.trans
        (left_naturality x.2.1.1 (Prod.mkHom f₁ f₂) (Prod.mkHom g h))
      rightIso_naturality g h f₁ f₂ := (Category.assoc _ _ _).symm.trans
        (right_naturality x.2.1.2 (Prod.mkHom g h) (Prod.mkHom f₁ f₂))
      leftIso_associativity a₁ a₁' a₂ a₂' m n := ((x.2.1.1.associativity (a₁, a₂) (a₁', a₂')
        (m, n)).trans (Category.assoc _ _ _)).symm
      leftIso_unitality m n := x.2.1.1.unitality (m, n)
      rightIso_associativity m n b₁ b₁' b₂ b₂' := ((x.2.1.2.associativity (m, n) (b₁, b₂)
        (b₁', b₂')).trans (Category.assoc _ _ _)).symm
      rightIso_unitality m n := x.2.1.2.unitality (m, n)
      middle a₁ a₂ m n b₁ b₂ := (Category.assoc _ _ _).symm.trans
        (x.2.2 (a₁, a₂) (m, n) (b₁, b₂)) }
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.DeligneProduct
