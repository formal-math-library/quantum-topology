/-
The Morita 4-category of braided tensor categories in finitely cocomplete linear categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central

/-!
# Braided tensor categories in finitely cocomplete categories and their Morita 4-category

`Cat_k` is the 2-category of essentially small `k`-linear categories with finite colimits, right
exact linear functors and natural transformations, with the Deligne–Kelly product.  The objects of
its Morita 4-category `Alg₂(Cat_k)` are the braided tensor categories in it (Freed and Teleman,
Definition 1.7 (iv)).  The cells are those of Brochier, Jordan and Snyder, with finitely cocomplete
categories and right exact functors throughout.

* `HigherFusion.BrTensorCatC k`: the objects.
* `HigherFusion.CentralAlgC A B`: the 1-morphisms, tensor categories with a central structure.
* `HigherFusion.CenteredBimodC C D`: the 2-morphisms, centered bimodule categories.
* `HigherFusion.CentralAlgC.Composite`, `HigherFusion.CenteredBimodC.Composite`: composition, by
  relative Deligne–Kelly products.
* `HigherFusion.BrTensorCatC.IsInvertible X`: the object `X` is invertible.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- A braided tensor category over a field `k`, an object of the Morita 4-category
`Alg₂(Cat_k)`: an essentially small `k`-linear category with all finite colimits and a braided
monoidal structure whose tensor product is linear and right exact in each variable. -/
structure BrTensorCatC (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type (w + 1)
  [category : Category.{w} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [braided : BraidedCategory carrier]
  [hasFiniteColimits : HasFiniteColimits carrier]
  [essentiallySmall : EssentiallySmall.{w} carrier]
  /-- The tensor product is right exact and linear in each variable. -/
  tensor_bilinear : TensorCat.IsRightExactBilinear k (curriedTensor carrier)

namespace BrTensorCatC

variable {k : Type w} [Field k]

instance instCategory (A : BrTensorCatC k) : Category.{w} A.carrier := A.category

instance instPreadditive (A : BrTensorCatC k) : Preadditive A.carrier := A.preadditive

instance instLinear (A : BrTensorCatC k) : Linear k A.carrier := A.linear

instance instMonoidalCategory (A : BrTensorCatC k) : MonoidalCategory A.carrier := A.monoidal

instance instBraidedCategory (A : BrTensorCatC k) : BraidedCategory A.carrier := A.braided

instance instHasFiniteColimits (A : BrTensorCatC k) : HasFiniteColimits A.carrier :=
  A.hasFiniteColimits

instance instEssentiallySmall (A : BrTensorCatC k) : EssentiallySmall.{w} A.carrier :=
  A.essentiallySmall

/-- The tensor category underlying a braided tensor category. -/
def toTensorCatC (A : BrTensorCatC k) : TensorCatC k where
  carrier := A.carrier
  tensor_bilinear := A.tensor_bilinear

/-- The same tensor category with the reversed braiding. -/
@[reducible]
def bop (A : BrTensorCatC k) : BrTensorCatC k where
  carrier := A.carrier
  braided := reverseBraiding A.carrier
  tensor_bilinear := A.tensor_bilinear

variable (k) in
/-- The finite-dimensional vector spaces, the unit object of `Alg₂(Cat_k)`. -/
noncomputable def vect : BrTensorCatC k where
  carrier := FGModuleCat.{w} k
  tensor_bilinear := TensorCat.isRightExactBilinear_curriedTensor_of_rigid k _
    TensorCat.fgModuleCat_nonempty_rigidCategory

/-- A presentation of the braided tensor category `P` as the Deligne–Kelly product of `A` and `B`,
with its componentwise braided tensor structure: the monoidal product of objects of
`Alg₂(Cat_k)`. -/
structure Product (A B P : BrTensorCatC k) where
  /-- The functor `(a, b) ↦ a ⊠ b`. -/
  functor : A.carrier × B.carrier ⥤ P.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is braided for the componentwise braiding. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The functor exhibits the Deligne–Kelly product. -/
  isDeligneKellyProduct : TensorCat.IsDeligneKellyProduct k (Functor.curry.obj functor)

instance Product.instMonoidal {A B P : BrTensorCatC k} (T : Product A B P) : T.functor.Monoidal :=
  T.monoidal

end BrTensorCatC

variable {k : Type w} [Field k]

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- An `A`–`B`-central algebra in finitely cocomplete categories, a 1-morphism of `Alg₂(Cat_k)`: a
tensor category `C` with a functor `(a, b) ↦ F (a ⊠ b)` from `A × B` to the Drinfeld centre of `C`
that is right exact and linear in each variable, monoidal for the componentwise tensor product, and
braided for the braiding of `A` and the reversed braiding of `B`. -/
structure CentralAlgC (A B : BrTensorCatC k) where
  /-- The underlying tensor category. -/
  toTensorCatC : TensorCatC k
  /-- The central functor `(a, b) ↦ F (a ⊠ b)`. -/
  functor : A.carrier × B.bop.carrier ⥤ Center toTensorCatC.carrier
  /-- The central functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The central functor is braided, for the reversed braiding on the second factor. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The central functor is right exact and linear in each variable. -/
  isRightExactBilinear : TensorCat.IsRightExactBilinear k
    (Functor.curry.obj (functor ⋙ Center.forget toTensorCatC.carrier))

namespace CentralAlgC

variable {A B : BrTensorCatC k}

/-- The type of objects of the underlying tensor category of a central algebra. -/
abbrev carrier (C : CentralAlgC A B) : Type (w + 1) :=
  C.toTensorCatC.carrier

instance instMonoidal (C : CentralAlgC A B) : C.functor.Monoidal :=
  C.monoidal

/-- The restriction `a ↦ F (a ⊠ 𝟙)` of the central functor. -/
abbrev left (C : CentralAlgC A B) : A.carrier ⥤ Center C.carrier :=
  Prod.sectL A.carrier (𝟙_ B.bop.carrier) ⋙ C.functor

/-- The restriction `b ↦ F (𝟙 ⊠ b)` of the central functor. -/
abbrev right (C : CentralAlgC A B) : B.bop.carrier ⥤ Center C.carrier :=
  Prod.sectR (𝟙_ A.carrier) B.bop.carrier ⋙ C.functor

attribute [local instance] endofunctorMonoidalCategory

/-- The left action `a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c` of `A` on a central algebra. -/
@[instance_reducible]
noncomputable def leftAction (C : CentralAlgC A B) : MonoidalLeftAction A.carrier C.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((C.left ⋙ Center.forget C.carrier) ⋙
      MonoidalLeftAction.curriedActionMop C.carrier C.carrier)

/-- The right action `c ⊙ᵣ b = c ⊗ F (𝟙 ⊠ b)` of `B` on a central algebra. -/
@[instance_reducible]
noncomputable def rightAction (C : CentralAlgC A B) : MonoidalRightAction B.carrier C.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((C.right ⋙ Center.forget C.carrier) ⋙
      MonoidalRightAction.curriedAction C.carrier C.carrier)

/-- The identity 1-morphism of `A`: the tensor category `A` with the central functor
`(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`. -/
noncomputable def regular (A : BrTensorCatC k) : CentralAlgC A A where
  toTensorCatC := A.toTensorCatC
  functor := PrTensorLemmas.regularFunctor A.carrier
  monoidal := PrTensorLemmas.regularFunctorMonoidal A.carrier
  isProdBraided := PrTensorLemmas.isProdBraided_regularFunctor A.carrier
  isRightExactBilinear := by
    refine ⟨fun a => (A.tensor_bilinear.1 a).of_iso ?_, fun b => (A.tensor_bilinear.2 b).of_iso ?_⟩
    · exact NatIso.ofComponents (fun b => Iso.refl _) (by
        intro b b' g
        change a ◁ g ≫ 𝟙 (a ⊗ b') = 𝟙 (a ⊗ b) ≫ (𝟙 a ⊗ₘ g)
        rw [Category.comp_id, Category.id_comp, id_tensorHom])
    · exact NatIso.ofComponents (fun a => Iso.refl _) (by
        intro a a' f
        change f ▷ b ≫ 𝟙 (a' ⊗ b) = 𝟙 (a ⊗ b) ≫ (f ⊗ₘ 𝟙 b)
        rw [Category.comp_id, Category.id_comp, tensorHom_id])

section Composite

attribute [local instance] CentralAlgC.leftAction CentralAlgC.rightAction

variable {A₁ A₂ A₃ : BrTensorCatC k}

/-- A presentation of the `A₁`–`A₃`-central algebra `E` as the composite of the `A₁`–`A₂`-central
algebra `C` and the `A₂`–`A₃`-central algebra `D`: an `A₂`-balanced functor `(c, d) ↦ c ⊠ d` that
exhibits `E` as their relative Deligne–Kelly product over `A₂`, monoidal for the componentwise
tensor product, through the two half-braidings, and compatible with the central functors. -/
structure Composite (C : CentralAlgC A₁ A₂) (D : CentralAlgC A₂ A₃) (E : CentralAlgC A₁ A₃) where
  /-- The balanced functor `(c, d) ↦ c ⊠ d`. -/
  balanced : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct : TensorCat.IsRelativeDeligneKellyProduct k balanced
  /-- The functor `(c, d) ↦ c ⊠ d` is monoidal for the componentwise tensor product. -/
  [monoidal : (Functor.uncurry.obj balanced.functor).Monoidal]
  /-- The balancing in the first pair of variables is compatible with the tensor product,
  through the half-braiding of `C`. -/
  balancing_tensor_left (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier) :
    ((balanced.balancing c₁ a d₁).hom ▷ (Functor.uncurry.obj balanced.functor).obj (c₂, d₂)) ≫
        μ (Functor.uncurry.obj balanced.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj balanced.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom ((α_ c₁ (C.right.obj a).1 c₂).hom ≫
            (c₁ ◁ ((C.right.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (C.right.obj a).1).inv)
            (𝟙 (d₁ ⊗ d₂))) ≫
          (balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)
  /-- The balancing in the second pair of variables is compatible with the tensor product,
  through the half-braiding of `D`. -/
  balancing_tensor_right (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier) :
    ((Functor.uncurry.obj balanced.functor).obj (c₁, d₁) ◁ (balanced.balancing c₂ a d₂).hom) ≫
        μ (Functor.uncurry.obj balanced.functor) (c₁, d₁) (c₂, a ⊙ₗ d₂) =
      μ (Functor.uncurry.obj balanced.functor) (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
          (balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (D.left.obj a).1 d₁ d₂).inv ≫
                (((D.left.obj a).2.β d₁).hom ▷ d₂) ≫ (α_ d₁ (D.left.obj a).1 d₂).hom))
  /-- The isomorphism `F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃) ≅ F_E (a₁ ⊠ a₃)`. -/
  centralIso :
    ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
        Functor.uncurry.obj balanced.functor ≅
      E.functor ⋙ Center.forget E.carrier
  /-- The isomorphism of central functors is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- The half-braiding of `F_E (a₁ ⊠ a₃)` with `c ⊠ d` is the pair of half-braidings. -/
  centralIso_halfBraiding (p : A₁.carrier × A₃.bop.carrier) (c : C.carrier) (d : D.carrier) :
    (centralIso.hom.app p ▷ (Functor.uncurry.obj balanced.functor).obj (c, d)) ≫
        ((E.functor.obj p).2.β ((Functor.uncurry.obj balanced.functor).obj (c, d))).hom =
      μ (Functor.uncurry.obj balanced.functor) ((C.left.obj p.1).1, (D.right.obj p.2).1) (c, d) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom ((C.left.obj p.1).2.β c).hom ((D.right.obj p.2).2.β d).hom) ≫
          δ (Functor.uncurry.obj balanced.functor) (c, d)
            ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫
            ((Functor.uncurry.obj balanced.functor).obj (c, d) ◁ centralIso.hom.app p)

end Composite

end CentralAlgC

variable {A B : BrTensorCatC k}

/-- A centered bimodule category between the `A`–`B`-central algebras `C` and `D`, a 2-morphism of
`Alg₂(Cat_k)`: a finitely cocomplete bimodule category `M` with `C` acting on the left and `D` on
the right, and natural isomorphisms `F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)` for the pairs `p = (a, b)`, which
are compatible with both actions through the half-braidings and with the tensor product of pairs. -/
structure CenteredBimodC (C D : CentralAlgC A B) where
  /-- The underlying bimodule category. -/
  toBimodCatC : BimodCatC k D.toTensorCatC C.toTensorCatC
  /-- The centered structure `F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. -/
  centering (p : A.carrier × B.bop.carrier) (m : toBimodCatC.carrier) :
    (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1
  /-- The centered structure is natural in both variables. -/
  centering_naturality {p p' : A.carrier × B.bop.carrier} {m m' : toBimodCatC.carrier}
      (f : p ⟶ p') (g : m ⟶ m') :
    ((C.functor.map f).f ⊙ₗₘ g) ≫ (centering p' m').hom =
      (centering p m).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f)
  /-- Compatibility with the left action and the half-braiding of `C`. -/
  centering_left (p : A.carrier × B.bop.carrier) (c : C.carrier) (m : toBimodCatC.carrier) :
    (centering p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (centering p m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
  /-- Compatibility with the right action and the half-braiding of `D`. -/
  centering_right (p : A.carrier × B.bop.carrier) (m : toBimodCatC.carrier) (d : D.carrier) :
    (centering p (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((centering p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom
  /-- Compatibility with the tensor product of the acting pairs. -/
  centering_tensor (p q : A.carrier × B.bop.carrier) (m : toBimodCatC.carrier) :
    (centering (p ⊗ q) m).hom =
      ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        ((C.functor.obj p).1 ⊴ₗ (centering q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
            (D.functor.obj q).1).inv ≫
            ((centering p m).hom ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f)

namespace CenteredBimodC

variable {C D E : CentralAlgC A B}

/-- The type of objects of the underlying bimodule category. -/
abbrev carrier (M : CenteredBimodC C D) : Type (w + 1) :=
  M.toBimodCatC.carrier

/-- The identity 2-morphism of a central algebra `C`: the category `C` as a bimodule category over
itself, with the half-braidings of its central functor. -/
def regular (C : CentralAlgC A B) : CenteredBimodC C C where
  toBimodCatC := BimodCatC.regular C.toTensorCatC
  centering p (m : C.carrier) := (C.functor.obj p).2.β m
  centering_naturality {p p'} (m m' : C.carrier) f (g : @Quiver.Hom C.carrier _ m m') := by
    have h1 := (C.functor.map f).comm m'
    have h2 := (C.functor.obj p).2.naturality g
    calc ((C.functor.map f).f ⊗ₘ g) ≫ ((C.functor.obj p').2.β m').hom
        = ((C.functor.obj p).1 ◁ g) ≫ ((C.functor.map f).f ▷ m') ≫
            ((C.functor.obj p').2.β m').hom := by rw [tensorHom_def', Category.assoc]
      _ = ((C.functor.obj p).1 ◁ g) ≫ ((C.functor.obj p).2.β m').hom ≫
            (m' ◁ (C.functor.map f).f) := by rw [h1]
      _ = ((C.functor.obj p).2.β m).hom ≫ (g ▷ (C.functor.obj p).1) ≫
            (m' ◁ (C.functor.map f).f) := by rw [← Category.assoc, h2, Category.assoc]
      _ = ((C.functor.obj p).2.β m).hom ≫ (g ⊗ₘ (C.functor.map f).f) := by rw [tensorHom_def]
  centering_left p c (m : C.carrier) := (C.functor.obj p).2.monoidal c m
  centering_right p (m : C.carrier) d := (C.functor.obj p).2.monoidal m d
  centering_tensor p q (m : C.carrier) := by
    have h := (δ C.functor p q).comm m
    have hμ : (δ C.functor p q).f ≫ (μ C.functor p q).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ]
      rfl
    calc ((C.functor.obj (p ⊗ q)).2.β m).hom
        = ((C.functor.obj (p ⊗ q)).2.β m).hom ≫ (m ◁ (δ C.functor p q).f) ≫
            (m ◁ (μ C.functor p q).f) := by
          rw [← MonoidalCategory.whiskerLeft_comp, hμ]
          simp
      _ = ((δ C.functor p q).f ▷ m) ≫ ((C.functor.obj p ⊗ C.functor.obj q).2.β m).hom ≫
            (m ◁ (μ C.functor p q).f) := by
          rw [← Category.assoc, ← h, Category.assoc]
      _ = _ := by
          simp [Center.tensor_β]
          rfl

/-- A bimodule functor between centered bimodule categories commutes with the centered structures:
the 3-morphisms of `Alg₂(Cat_k)`. -/
def IsCentered {M N : CenteredBimodC C D} (F : M.toBimodCatC ⟶ N.toBimodCatC) : Prop :=
  ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
    F.toFunctor.map (M.centering p m).hom ≫ δᵣ F.toFunctor m (D.functor.obj p).1 =
      δₗ F.toFunctor (C.functor.obj p).1 m ≫ (N.centering p (F.toFunctor.obj m)).hom

/-- Two 2-morphisms of `Alg₂(Cat_k)` are equivalent: there are 3-morphisms back and forth whose
composites are isomorphic to the identities. -/
def AreEquivalent (M N : CenteredBimodC C D) : Prop :=
  ∃ (F : M.toBimodCatC ⟶ N.toBimodCatC) (G : N.toBimodCatC ⟶ M.toBimodCatC),
    (IsCentered F ∧ IsCentered G) ∧
      Nonempty (CategoryStruct.comp F G ≅ 𝟙 M.toBimodCatC) ∧
        Nonempty (CategoryStruct.comp G F ≅ 𝟙 N.toBimodCatC)

/-- A presentation of `Q` as the composite of the centered bimodule categories `M`, between `C` and
`D`, and `N`, between `D` and `E`: the relative Deligne–Kelly product `M ⊠_D N` with the centered
structure that is, at `m ⊠ n`, the composite of those of `M` and `N` and the balancing. -/
structure Composite (M : CenteredBimodC C D) (N : CenteredBimodC D E) (Q : CenteredBimodC C E)
    where
  /-- The underlying presentation as a relative Deligne–Kelly product. -/
  toComposite : BimodCatC.Composite N.toBimodCatC M.toBimodCatC Q.toBimodCatC
  /-- The centered structure at `m ⊠ n`. -/
  centering_eq (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (Q.centering p ((toComposite.functor.functor.obj m).obj n)).hom =
      μₗ (toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (toComposite.functor.functor.map (M.centering p m).hom).app n ≫
          (toComposite.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (toComposite.functor.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (toComposite.functor.functor.obj m) n (E.functor.obj p).1

end CenteredBimodC

/-- Two 1-morphisms `C` and `D` of `Alg₂(Cat_k)` are equivalent: there are 2-morphisms back and
forth with composites equivalent to the identity 2-morphisms. -/
def CentralAlgC.AreEquivalent (C D : CentralAlgC A B) : Prop :=
  ∃ (M : CenteredBimodC C D) (N : CenteredBimodC D C) (P : CenteredBimodC C C)
    (Q : CenteredBimodC D D),
    Nonempty (CenteredBimodC.Composite M N P) ∧ P.AreEquivalent (CenteredBimodC.regular C) ∧
      Nonempty (CenteredBimodC.Composite N M Q) ∧ Q.AreEquivalent (CenteredBimodC.regular D)

/-- The braided tensor category `X` is invertible as an object of the Morita 4-category
`Alg₂(Cat_k)`: some object `Y` has a Deligne–Kelly product `P` with `X` that is equivalent to the
unit object, the vector spaces, by 1-morphisms back and forth with composites equivalent to the
identity 1-morphisms. -/
def BrTensorCatC.IsInvertible (X : BrTensorCatC k) : Prop :=
  ∃ Y P : BrTensorCatC k, Nonempty (BrTensorCatC.Product X Y P) ∧
    ∃ (C : CentralAlgC P (BrTensorCatC.vect k)) (D : CentralAlgC (BrTensorCatC.vect k) P)
      (E : CentralAlgC P P) (F : CentralAlgC (BrTensorCatC.vect k) (BrTensorCatC.vect k)),
      Nonempty (CentralAlgC.Composite C D E) ∧ E.AreEquivalent (CentralAlgC.regular P) ∧
        Nonempty (CentralAlgC.Composite D C F) ∧
          F.AreEquivalent (CentralAlgC.regular (BrTensorCatC.vect k))

end HigherFusion
