/-
Functors linear over a monoidal functor, preceded by linear functors and up to isomorphism.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseRightLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIso
import Canon.Lemmas.TensorCat.Dual.ProductAction

/-!
# Linear functors followed by functors linear over a monoidal functor

* `FurtherTheorems.CentreMonoidality.leftLinearPrecomp`, `.rightLinearPrecomp`: a linear functor
  followed by a functor linear over `U` is linear over `U`; `.isBilinearOver_precomp`: compatibly.
* `FurtherTheorems.CentreMonoidality.rightLinearOfNatIso`: a functor isomorphic to a functor linear
  over `U` for right actions is linear over `U`; `.isBilinearOver_ofNatIso`: compatibly.
* `FurtherTheorems.CentreMonoidality.prodLeftLinear`, `.prodRightLinear`: the product of two linear
  functors is linear for the componentwise actions.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace FurtherTheorems.CentreMonoidality

section LinearOver

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {Y' : Type u₄} [Category.{v₄} Y']
  {M : Type u₅} [Category.{v₅} M] {U : X ⥤ W} [U.Monoidal]

/-- A functor linear for left actions, followed by a functor linear over `U`, is linear over
`U`. -/
def leftLinearPrecomp [MonoidalLeftAction X Y] [MonoidalLeftAction X Y'] [MonoidalLeftAction W M]
    (K : Y ⥤ Y') [K.LeftLinear X] {V : Y' ⥤ M} (l : LeftLinearOver U V) :
    LeftLinearOver U (K ⋙ V) where
  iso x y := V.mapIso (Functor.LeftLinear.μₗIso K x y).symm ≪≫ l.iso x (K.obj y)
  naturality_left f y := by
    dsimp
    rw [← V.map_comp_assoc, δₗ_naturality_left, V.map_comp_assoc, l.naturality_left, Category.assoc]
  naturality_right x _ _ g := by
    dsimp
    rw [← V.map_comp_assoc, δₗ_naturality_right, V.map_comp_assoc, l.naturality_right,
      Category.assoc]
  associativity x x' y := by
    dsimp
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc, l.associativity,
      ← reassoc_of% (l.naturality_right x (δₗ K x' y)), ← V.map_comp_assoc, ← V.map_comp_assoc,
      ← V.map_comp_assoc, δₗ_associativity, Category.assoc]
  unitality y := by
    dsimp
    rw [Category.assoc, l.unitality, ← V.map_comp, δₗ_unitality_hom]

/-- A functor linear for right actions, followed by a functor linear over `U`, is linear over
`U`. -/
def rightLinearPrecomp [MonoidalRightAction X Y] [MonoidalRightAction X Y']
    [MonoidalRightAction W M] (K : Y ⥤ Y') [K.RightLinear X] {V : Y' ⥤ M}
    (r : RightLinearOver U V) : RightLinearOver U (K ⋙ V) where
  iso y x := V.mapIso (Functor.RightLinear.μᵣIso K y x).symm ≪≫ r.iso (K.obj y) x
  naturality_left g x := by
    dsimp
    rw [← V.map_comp_assoc, δᵣ_naturality_left, V.map_comp_assoc, r.naturality_left, Category.assoc]
  naturality_right y _ _ f := by
    dsimp
    rw [← V.map_comp_assoc, δᵣ_naturality_right, V.map_comp_assoc, r.naturality_right,
      Category.assoc]
  associativity y x x' := by
    dsimp
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, r.associativity,
      ← reassoc_of% (r.naturality_left (δᵣ K y x) x'), ← V.map_comp_assoc, ← V.map_comp_assoc,
      ← V.map_comp_assoc, δᵣ_associativity, Category.assoc]
  unitality y := by
    dsimp
    rw [Category.assoc, r.unitality, ← V.map_comp, δᵣ_unitality_hom]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
/-- A functor isomorphic to a functor linear over `U` for right actions is linear over `U`. -/
def rightLinearOfNatIso [MonoidalRightAction X Y] [MonoidalRightAction W M] {V V' : Y ⥤ M}
    (r : RightLinearOver U V) (ι : V' ≅ V) : RightLinearOver U V' :=
  let l := (leftLinearOverMop r).ofNatIso ι
  { iso y x := l.iso (MonoidalOpposite.mop x) y
    naturality_left g x := l.naturality_right (MonoidalOpposite.mop x) g
    naturality_right y _ _ f := l.naturality_left f.mop y
    associativity y x x' := l.associativity (MonoidalOpposite.mop x') (MonoidalOpposite.mop x) y
    unitality y := l.unitality y }

end LinearOver

section Bilinear

variable {X Z W T Y Y' M : Type u} [Category.{v} X] [MonoidalCategory X] [Category.{v} Z]
  [MonoidalCategory Z] [Category.{v} W] [MonoidalCategory W] [Category.{v} T] [MonoidalCategory T]
  [Category.{v} Y] [MonoidalLeftAction X Y] [MonoidalRightAction Z Y] [BimoduleCategory X Z Y]
  [Category.{v} Y'] [MonoidalLeftAction X Y'] [MonoidalRightAction Z Y'] [BimoduleCategory X Z Y']
  [Category.{v} M] [MonoidalLeftAction W M] [MonoidalRightAction T M] [BimoduleCategory W T M]
  {U : X ⥤ W} [U.Monoidal] {R : Z ⥤ T} [R.Monoidal]

/-- Compatible linear structures stay compatible when the functor is preceded by a bimodule
functor. -/
theorem isBilinearOver_precomp (K : Y ⥤ Y') [K.LeftLinear X] [K.RightLinear Z]
    (hK : ∀ (x : X) (y : Y) (z : Z),
      K.map (BimoduleCategory.middleAssocIso x y z).hom ≫ δₗ K x (y ⊙ᵣ z) ≫ x ⊴ₗ δᵣ K y z =
        δᵣ K (x ⊙ₗ y) z ≫ δₗ K x y ⊵ᵣ z ≫ (BimoduleCategory.middleAssocIso x (K.obj y) z).hom)
    {V : Y' ⥤ M} {l : LeftLinearOver U V} {r : RightLinearOver R V} (h : IsBilinearOver l r) :
    IsBilinearOver (leftLinearPrecomp K l) (rightLinearPrecomp K r) := by
  intro x y z
  dsimp [leftLinearPrecomp, rightLinearPrecomp]
  rw [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Category.assoc, Category.assoc, ← reassoc_of% (r.naturality_left (δₗ K x y) z),
    ← h x (K.obj y) z, ← reassoc_of% (l.naturality_right x (δᵣ K y z)), ← V.map_comp_assoc,
    ← V.map_comp_assoc, ← V.map_comp_assoc, ← V.map_comp_assoc, Category.assoc, Category.assoc,
    hK x y z]

/-- Compatible linear structures stay compatible when the functor is replaced by an isomorphic
one. -/
theorem isBilinearOver_ofNatIso {V V' : Y ⥤ M} {l : LeftLinearOver U V} {r : RightLinearOver R V}
    (h : IsBilinearOver l r) (ι : V' ≅ V) :
    IsBilinearOver (l.ofNatIso ι) (rightLinearOfNatIso r ι) := by
  intro x y z
  have key := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (U.obj x)) (ι.inv.app y)
    (𝟙 (R.obj z))
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at key
  change V'.map _ ≫ (ι.hom.app _ ≫ (l.iso x (y ⊙ᵣ z)).hom ≫ U.obj x ⊴ₗ ι.inv.app (y ⊙ᵣ z)) ≫
      U.obj x ⊴ₗ (ι.hom.app _ ≫ (r.iso y z).hom ≫ ι.inv.app y ⊵ᵣ R.obj z) =
    (ι.hom.app _ ≫ (r.iso (x ⊙ₗ y) z).hom ≫ ι.inv.app (x ⊙ₗ y) ⊵ᵣ R.obj z) ≫
      (ι.hom.app _ ≫ (l.iso x y).hom ≫ U.obj x ⊴ₗ ι.inv.app y) ⊵ᵣ R.obj z ≫ _
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc (U.obj x) (ι.inv.app (y ⊙ᵣ z)),
    Iso.inv_hom_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    ← MonoidalRightAction.comp_actionHomLeft_assoc (ι.inv.app (x ⊙ₗ y)),
    Iso.inv_hom_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp, key,
    ← reassoc_of% (h x y z), ι.hom.naturality_assoc]

end Bilinear

section Prod

variable {A₁ : Type u₁} [Category.{v₁} A₁] [MonoidalCategory A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [MonoidalCategory A₂]
  {M M' : Type u₃} [Category.{v₃} M] [Category.{v₃} M']
  {N N' : Type u₄} [Category.{v₄} N] [Category.{v₄} N'] (F : M ⥤ M') (G : N ⥤ N')

attribute [local instance] prodLeftAction prodRightAction

/-- The product of two functors linear for left actions is linear for the componentwise actions. -/
@[reducible]
def prodLeftLinear [MonoidalLeftAction A₁ M] [MonoidalLeftAction A₁ M'] [MonoidalLeftAction A₂ N]
    [MonoidalLeftAction A₂ N'] [F.LeftLinear A₁] [G.LeftLinear A₂] :
    (F.prod G).LeftLinear (A₁ × A₂) where
  μₗ a m := Prod.mkHom (μₗ F a.1 m.1) (μₗ G a.2 m.2)
  δₗ a m := Prod.mkHom (δₗ F a.1 m.1) (δₗ G a.2 m.2)
  μₗ_naturality_left f m := Prod.ext (μₗ_naturality_left F f.1 m.1) (μₗ_naturality_left G f.2 m.2)
  μₗ_naturality_right a _ _ f :=
    Prod.ext (μₗ_naturality_right F a.1 f.1) (μₗ_naturality_right G a.2 f.2)
  μₗ_associativity a a' m :=
    Prod.ext (μₗ_associativity F a.1 a'.1 m.1) (μₗ_associativity G a.2 a'.2 m.2)
  μₗ_unitality m := Prod.ext (μₗ_unitality (C := A₁) F m.1) (μₗ_unitality (C := A₂) G m.2)
  δₗ_naturality_left f m := Prod.ext (δₗ_naturality_left F f.1 m.1) (δₗ_naturality_left G f.2 m.2)
  δₗ_naturality_right a _ _ f :=
    Prod.ext (δₗ_naturality_right F a.1 f.1) (δₗ_naturality_right G a.2 f.2)
  δₗ_associativity a a' m :=
    Prod.ext (δₗ_associativity F a.1 a'.1 m.1) (δₗ_associativity G a.2 a'.2 m.2)
  δₗ_unitality_inv m :=
    Prod.ext (δₗ_unitality_inv (C := A₁) F m.1) (δₗ_unitality_inv (C := A₂) G m.2)
  μₗ_comp_δₗ a m := Prod.ext (Functor.LeftLinear.μₗ_comp_δₗ F a.1 m.1)
    (Functor.LeftLinear.μₗ_comp_δₗ G a.2 m.2)
  δₗ_comp_μₗ a m := Prod.ext (Functor.LeftLinear.δₗ_comp_μₗ F a.1 m.1)
    (Functor.LeftLinear.δₗ_comp_μₗ G a.2 m.2)

/-- The product of two functors linear for right actions is linear for the componentwise
actions. -/
@[reducible]
def prodRightLinear [MonoidalRightAction A₁ M] [MonoidalRightAction A₁ M']
    [MonoidalRightAction A₂ N] [MonoidalRightAction A₂ N'] [F.RightLinear A₁] [G.RightLinear A₂] :
    (F.prod G).RightLinear (A₁ × A₂) where
  μᵣ m a := Prod.mkHom (μᵣ F m.1 a.1) (μᵣ G m.2 a.2)
  δᵣ m a := Prod.mkHom (δᵣ F m.1 a.1) (δᵣ G m.2 a.2)
  μᵣ_naturality_left f a := Prod.ext (μᵣ_naturality_left F f.1 a.1) (μᵣ_naturality_left G f.2 a.2)
  μᵣ_naturality_right m _ _ f :=
    Prod.ext (μᵣ_naturality_right F m.1 f.1) (μᵣ_naturality_right G m.2 f.2)
  μᵣ_associativity m a a' :=
    Prod.ext (μᵣ_associativity F m.1 a.1 a'.1) (μᵣ_associativity G m.2 a.2 a'.2)
  μᵣ_unitality m := Prod.ext (μᵣ_unitality (C := A₁) F m.1) (μᵣ_unitality (C := A₂) G m.2)
  δᵣ_naturality_left f a := Prod.ext (δᵣ_naturality_left F f.1 a.1) (δᵣ_naturality_left G f.2 a.2)
  δᵣ_naturality_right m _ _ f :=
    Prod.ext (δᵣ_naturality_right F m.1 f.1) (δᵣ_naturality_right G m.2 f.2)
  δᵣ_associativity m a a' :=
    Prod.ext (δᵣ_associativity F m.1 a.1 a'.1) (δᵣ_associativity G m.2 a.2 a'.2)
  δᵣ_unitality_inv m :=
    Prod.ext (δᵣ_unitality_inv (C := A₁) F m.1) (δᵣ_unitality_inv (C := A₂) G m.2)
  μᵣ_comp_δᵣ m a := Prod.ext (Functor.RightLinear.μᵣ_comp_δᵣ F m.1 a.1)
    (Functor.RightLinear.μᵣ_comp_δᵣ G m.2 a.2)
  δᵣ_comp_μᵣ m a := Prod.ext (Functor.RightLinear.δᵣ_comp_μᵣ F m.1 a.1)
    (Functor.RightLinear.δᵣ_comp_μᵣ G m.2 a.2)

end Prod

end FurtherTheorems.CentreMonoidality
