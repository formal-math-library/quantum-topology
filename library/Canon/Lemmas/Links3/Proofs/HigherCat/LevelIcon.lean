/-
Morphisms of strings of level diagrams are icons.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.LevelTetrahedron
import Canon.Published3.CategoryTheory.Icon
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Icons between strings of level diagrams

A string of level diagrams over a preorder is a lax functor from the preorder to the bicategory of
level diagrams.  The morphisms between two strings with the same vertices are the icons between
these lax functors.

## Main definitions and results

* `Published3.Links.LevelIcon.toLaxFunctor`: a string as a lax functor.
* `Published3.Links.LevelIcon.iconEquiv`: the morphisms of strings are the icons.
* `Published3.Links.LevelIcon.iconEquiv_comp`: their compositions agree.
-/

open CategoryTheory Bicategory

namespace Published3.Links.LevelIcon

open Canon LevelTetrahedron

variable {k : Type} [Field k] {m : ℕ} {P R : Type} [Preorder P] [Preorder R]
  {V : R → LevelData k m P}

/-- A string of level diagrams as a lax functor from its preorder of points. -/
def toLaxFunctor (x : LevelString V) : LocallyDiscrete R ⥤ᴸ LevelData k m P where
  obj β := V β.as
  map f := x.map f.as.le
  map₂ _ := 𝟙 (x.map _)
  map₂_comp _ _ := (Category.comp_id _).symm
  mapId β := (x.idIso β.as).hom
  mapComp f g := (x.compIso f.as.le g.as.le).hom
  mapComp_naturality_left _ _ := (Category.comp_id _).trans
    ((congrArg (· ≫ _) (LevelHom.hcomp_id _ _)).trans (Category.id_comp _)).symm
  mapComp_naturality_right _ _ _ _ := (Category.comp_id _).trans
    ((congrArg (· ≫ _) (LevelHom.hcomp_id _ _)).trans (Category.id_comp _)).symm
  map₂_associator {a b c d} f g h := (congrArg (_ ≫ ·) (Category.comp_id _)).trans <|
    (isTetrahedron_iff (W := ![V a.as, V b.as, V c.as, V d.as]) (x.compIso f.as.le g.as.le)
      (x.compIso (f.as.le.trans g.as.le) h.as.le) (x.compIso f.as.le (g.as.le.trans h.as.le))
      (x.compIso g.as.le h.as.le)).1 fun S _ _ e X => x.assoc f.as.le g.as.le h.as.le S e X
  map₂_leftUnitor f := LevelHom.hom_ext_cell fun S _ _ e X =>
    (x.id_comp f.as.le S e X).symm.trans <| Eq.symm <| (Category.id_comp _).trans <|
      congrArg (· ≫ _) (Category.id_comp _)
  map₂_rightUnitor f := LevelHom.hom_ext_cell fun S _ _ e X =>
    (x.comp_id f.as.le S e X).symm.trans <| Eq.symm <| (Category.id_comp _).trans <|
      congrArg (· ≫ _) <|
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The horizontal composition of two icons is made of whiskerings. -/
theorem hcomp_id_comp_id_hcomp {L L' L'' : LevelData k m P} {F F' : LevelHom L L'}
    {G G' : LevelHom L' L''} (η : F ⟶ F') (θ : G ⟶ G') :
    LevelHom.hcomp η (𝟙 G) ≫ LevelHom.hcomp (𝟙 F') θ = LevelHom.hcomp η θ := by
  rw [LevelHom.hcomp_comp, Category.comp_id, Category.id_comp]

/-- The morphisms of strings with the same vertices are **icons**. -/
def iconEquiv (x y : LevelString V) :
    LevelString.Icon x y ≃ Icon (toLaxFunctor x) (toLaxFunctor y) where
  toFun η :=
    { obj_eq _ := rfl
      app f := η.app f.as.le
      naturality _ := (Category.id_comp _).trans (Category.comp_id _).symm
      mapId_app β := (η.idIso_comm β.as).trans (Category.id_comp _).symm
      mapComp_app f g := (η.compIso_comm f.as.le g.as.le).trans <|
        congrArg₂ (· ≫ ·) (hcomp_id_comp_id_hcomp _ _).symm (Category.id_comp _).symm }
  invFun θ :=
    { app h := θ.app (a := ⟨_⟩) (b := ⟨_⟩) ⟨homOfLE h⟩
      idIso_comm β := (θ.mapId_app ⟨β⟩).trans (Category.id_comp _)
      compIso_comm h h' := (θ.mapComp_app (a := ⟨_⟩) (b := ⟨_⟩) (c := ⟨_⟩) ⟨homOfLE h⟩
        ⟨homOfLE h'⟩).trans <|
          congrArg₂ (· ≫ ·) (hcomp_id_comp_id_hcomp _ _) (Category.id_comp _) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composites of morphisms of strings are composites of icons. -/
theorem iconEquiv_comp {x y z : LevelString V} (η : x ⟶ y) (θ : y ⟶ z) :
    iconEquiv x z (η ≫ θ) = (iconEquiv x y η).trans (iconEquiv y z θ) :=
  Icon.ext <| funext fun _ => funext fun _ => funext fun _ =>
    congrArg (_ ≫ ·) (Category.comp_id _).symm

end Published3.Links.LevelIcon
