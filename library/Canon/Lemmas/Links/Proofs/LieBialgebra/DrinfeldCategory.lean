import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Lemmas.Quantization.DrinfeldYetter.Category
import Canon.Published.LieBialgebra.DrinfeldCategory

/-!
# The Drinfeld category of a Lie bialgebra in two versions

Both `LieBialgebra.FormalDimod` and `Published.LieBialgebra.DrinfeldCategory` have the
Drinfeld–Yetter modules of a Lie bialgebra as objects and the formal series of their morphisms as
morphisms.  As the two kinds of modules agree over the Lie bialgebra with the opposite cobracket, the
two categories are isomorphic.  The associator `Φ` that `LieBialgebra.FormalDimod` carries does not
enter into the category.

## Main results

* `Published.Links.DrinfeldCategory.objEquiv`: the objects.
* `Published.Links.DrinfeldCategory.homEquiv`: the morphisms.
* `Published.Links.DrinfeldCategory.functor`, `functor_comp_inverse`: the isomorphism of categories.
-/

open CategoryTheory TensorProduct LieBialgebra

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace Published.Links.DrinfeldCategory

open Published.LieBialgebra Published.Links.DrinfeldYetter

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {Φ : UnitAssociator k}

/-- **The objects.** An object of `LieBialgebra.FormalDimod` is an object of
`Published.LieBialgebra.DrinfeldCategory` over the Lie bialgebra with the opposite cobracket: the
module, the action and the coaction are the same. -/
def objEquiv (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    DrinfeldCategory.{max u w} (opposite L) ≃ FormalDimod.{u, v, w} L Φ where
  toFun X := ⟨⟨X.carrier⟩, equiv L X.carrier ⟨_, inferInstance, X.str⟩⟩
  invFun Y :=
    let M := (equiv L Y.obj.carrier).symm Y.dimod
    letI := M.1
    haveI := M.2.1
    ⟨Y.obj.carrier, M.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The morphisms.** The morphisms `LieBialgebra.FormalDimod.Hom` are the morphisms
`Published.LieBialgebra.DrinfeldCategory.Hom`, with the same series of linear maps. -/
def homEquiv (X Y : DrinfeldCategory.{max u w} (opposite L)) :
    DrinfeldCategory.Hom X Y ≃ FormalDimod.Hom (objEquiv L Φ X) (objEquiv L Φ Y) where
  toFun f := ⟨⟨f.coeff⟩, fun n => (isHom_iff LieHom.id X.str Y.str (f.coeff n)).1 (f.isHom n)⟩
  invFun f := ⟨f.hom.series, fun n => (isHom_iff LieHom.id X.str Y.str _).2 (f.isHom n)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The morphisms agree.** A morphism `LieBialgebra.FormalDimod.Hom` and the morphism
`Published.LieBialgebra.DrinfeldCategory.Hom` that belongs to it have the same coefficients. -/
@[simp]
theorem homEquiv_series (X Y : DrinfeldCategory.{max u w} (opposite L))
    (f : DrinfeldCategory.Hom X Y) (n : ℕ) :
    (homEquiv (Φ := Φ) X Y f).hom.series n = f.coeff n :=
  rfl

/-- The functor given by the objects and the morphisms. -/
def functor (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    DrinfeldCategory.{max u w} (opposite L) ⥤ FormalDimod.{u, v, w} L Φ where
  obj := objEquiv L Φ
  map f := homEquiv _ _ f

/-- The inverse functor. -/
def inverse (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    FormalDimod.{u, v, w} L Φ ⥤ DrinfeldCategory.{max u w} (opposite L) where
  obj := (objEquiv L Φ).symm
  map f := (homEquiv ((objEquiv L Φ).symm _) ((objEquiv L Φ).symm _)).symm f

/-- **The Drinfeld category.** The category `LieBialgebra.FormalDimod` is isomorphic to the category
`Published.LieBialgebra.DrinfeldCategory` of the Lie bialgebra with the opposite cobracket. -/
theorem functor_comp_inverse (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    functor.{u, v, w} L Φ ⋙ inverse L Φ = 𝟭 _ ∧ inverse.{u, v, w} L Φ ⋙ functor L Φ = 𝟭 _ :=
  ⟨rfl, rfl⟩

end Published.Links.DrinfeldCategory
