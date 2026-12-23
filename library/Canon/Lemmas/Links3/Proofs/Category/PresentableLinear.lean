import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.Other.Proofs.Category.PresentableLinearCategory

/-!
# Locally presentable linear categories

Some proofs use the bicategory `Canon.PresentableLinearCategory k` of locally presentable `k`-linear
categories, cocontinuous linear functors and natural isomorphisms. It is the official bicategory
`CategoryTheory.Pr k` without its non-invertible 2-cells, that is, `CategoryTheory.PrPith k`: the
objects, the 1-cells and the invertible 2-cells correspond one to one, and the correspondence is a
pseudofunctor.

## Main results

* `Published3.Links.PresentableLinear.equiv`: the objects.
* `Published3.Links.PresentableLinear.homEquiv`: the 1-cells.
* `Published3.Links.PresentableLinear.hom₂Equiv`: the 2-cells.
* `Published3.Links.PresentableLinear.toPith`: the bicategories.
-/

universe w v u

open CategoryTheory

namespace Published3.Links.PresentableLinear

variable {k : Type w} [CommRing k]

variable (k) in
/-- The objects of the proofs' bicategory are those of the official one: a category with a
`k`-linear structure that is locally presentable. -/
def equiv : Canon.PresentableLinearCategory.{w, v, u} k ≃ Pr.{w, v, u} k where
  toFun C := { carrier := C.carrier, isLocallyPresentable := C.isLocallyPresentable }
  invFun C := { carrier := C.carrier }
  left_inv _ := rfl
  right_inv _ := rfl

variable {C D : Canon.PresentableLinearCategory.{w, v, u} k}

/-- The 1-cells of the proofs' bicategory are those of the official one: the linear functors that
preserve small colimits. -/
def homEquiv (C D : Canon.PresentableLinearCategory.{w, v, u} k) :
    Canon.PresentableLinearCategory.Hom C D ≃ Pr.Hom (equiv k C) (equiv k D) where
  toFun F :=
    { functor := F.functor
      additive := F.additive
      linear := F.linear
      preservesColimits := F.preservesColimits }
  invFun F :=
    { functor := F.functor
      additive := F.additive
      linear := F.linear
      preservesColimits := F.preservesColimits }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding 1-cells are the same functor. -/
theorem functor_homEquiv (F : Canon.PresentableLinearCategory.Hom C D) :
    (homEquiv C D F).functor = F.functor :=
  rfl

/-- The 2-cells of the proofs' bicategory are the invertible 2-cells of the official one. -/
def hom₂Equiv (F G : C ⟶ D) : (F ⟶ G) ≃ (homEquiv C D F ≅ homEquiv C D G) where
  toFun η := Pr.Hom.mkIso η.iso
  invFun η := ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (k) in
/-- The proofs' bicategory is the official one without its non-invertible 2-cells: the three
correspondences `equiv`, `homEquiv` and `hom₂Equiv` form a pseudofunctor to the pith of `Pr k`. -/
def toPith : Pseudofunctor (Canon.PresentableLinearCategory.{w, v, u} k)
    (Bicategory.Pith (Pr.{w, v, u} k)) where
  obj C := ⟨equiv k C⟩
  map F := ⟨homEquiv _ _ F⟩
  map₂ η := ⟨hom₂Equiv _ _ η⟩
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := Bicategory.Pith.hom₂_ext _ <| NatTrans.ext <| funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := Bicategory.Pith.hom₂_ext _ <| NatTrans.ext <| funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator _ _ H := Bicategory.Pith.hom₂_ext _ <| NatTrans.ext <| funext fun X => by
    change 𝟙 _ = 𝟙 _ ≫ H.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor F := Bicategory.Pith.hom₂_ext _ <| NatTrans.ext <| funext fun _ =>
    ((Category.id_comp _).trans ((Category.comp_id _).trans (F.functor.map_id _))).symm
  map₂_right_unitor _ := Bicategory.Pith.hom₂_ext _ <| NatTrans.ext <| funext fun _ =>
    ((Category.id_comp _).trans (Category.id_comp _)).symm

end Published3.Links.PresentableLinear
