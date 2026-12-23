/-
Finite bimodule categories with the right action restricted along a tensor functor, and their
composites.
-/
import Canon.TensorCat.TC.Composite
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Restricting the right action of a bimodule category

A right exact linear monoidal functor `F : D' ⥤ D` turns a `C`–`D`-bimodule category into a
`C`–`D'`-bimodule category.

* `FurtherTheory.OuterTwist.restrictRightAction F M`: a right action restricted along `F`.
* `FurtherTheory.OuterTwist.restrictRight F hF M`: the bimodule category `M` with `m ⊙ᵣ F d` as
  right action.
* `FurtherTheory.OuterTwist.compositeRestrictRight`: a composite of `M` and `N` with both right
  actions restricted.
-/

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

attribute [local instance] endofunctorMonoidalCategory in
/-- The right action of `D'` on `M` through a monoidal functor `F : D' ⥤ D`: an object `d` acts as
`F d`. -/
@[instance_reducible]
def restrictRightAction {D D' : Type u} [Category.{v} D] [MonoidalCategory D] [Category.{v} D']
    [MonoidalCategory D'] (F : D' ⥤ D) [F.Monoidal] (M : Type u) [Category.{v} M]
    [MonoidalRightAction D M] : MonoidalRightAction D' M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ MonoidalRightAction.curriedAction D M)

variable {k : Type w} [Field k] {A B D D' : FinTensorCat.{w, v, u} k}

/-- The middle associator of a bimodule category with restricted right action. -/
@[instance_reducible]
def restrictRightBimodule (F : D'.carrier ⥤ D.carrier) [F.Monoidal] (M : FinBimodCat k A D) :
    letI := restrictRightAction F M.carrier
    BimoduleCategory A.carrier D'.carrier M.carrier :=
  letI := restrictRightAction F M.carrier
  { middleAssocIso := fun a m b => BimoduleCategory.middleAssocIso a m (F.obj b)
    middleAssocIso_hom_naturality := fun f g h => by
      have e := BimoduleCategory.middleAssocIso_hom_naturality f g (F.map h)
      rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def] at e ⊢
      exact e
    pentagon_left := fun a a' m b => BimoduleCategory.pentagon_left a a' m (F.obj b)
    pentagon_right := fun a m b b' => by
      change (BimoduleCategory.middleAssocIso a m (F.obj (b ⊗ b'))).hom ≫
          a ⊴ₗ (m ⊴ᵣ δ F b b' ≫ (αᵣ m (F.obj b) (F.obj b')).hom) =
        ((a ⊙ₗ m) ⊴ᵣ δ F b b' ≫ (αᵣ (a ⊙ₗ m) (F.obj b) (F.obj b')).hom) ≫ _ ≫ _
      have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) (δ F b b')
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at h
      rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h,
        BimoduleCategory.pentagon_right, Category.assoc]
      rfl
    triangle_left := fun m b => BimoduleCategory.triangle_left m (F.obj b)
    triangle_right := fun a m => by
      change (BimoduleCategory.middleAssocIso a m (F.obj (𝟙_ D'.carrier))).hom ≫
          a ⊴ₗ (m ⊴ᵣ η F ≫ (ρᵣ m).hom) = (a ⊙ₗ m) ⊴ᵣ η F ≫ (ρᵣ (a ⊙ₗ m)).hom
      have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) (η F)
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at h
      rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h,
        BimoduleCategory.triangle_right] }

/-- The bimodule category `M` with right action restricted along `F`: an object `d` of `D'` acts
by `m ⊙ᵣ F d`. -/
@[reducible]
def restrictRight (F : D'.carrier ⥤ D.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
    (M : FinBimodCat k A D) : FinBimodCat k A D' where
  carrier := M.carrier
  leftAction := M.leftAction
  rightAction := restrictRightAction F M.carrier
  bimodule := restrictRightBimodule F M
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear :=
    ⟨fun b => M.rightAction_bilinear.1 (F.obj b), fun m => hF.comp (M.rightAction_bilinear.2 m)⟩

/-- A right linear structure on a functor, restricted along a monoidal functor. -/
@[instance_reducible]
def restrictRightLinear (G : D'.carrier ⥤ D.carrier) [G.Monoidal] {M N : Type u} [Category.{v} M]
    [Category.{v} N] [MonoidalRightAction D.carrier M] [MonoidalRightAction D.carrier N]
    (F : M ⥤ N) (h : F.RightLinear D.carrier) :
    letI := restrictRightAction G M
    letI := restrictRightAction G N
    F.RightLinear D'.carrier :=
  letI := restrictRightAction G M
  letI := restrictRightAction G N
  rightLinearOfLineator F (fun m d => (Functor.RightLinear.μᵣIso F m (G.obj d)).symm)
    (fun m _ _ f => δᵣ_naturality_right F m (G.map f))
    (fun f d => δᵣ_naturality_left F f (G.obj d))
    (fun m d d' => by
      change δᵣ F m (G.obj (d ⊗ d')) ≫
          F.obj m ⊴ᵣ δ G d d' ≫ (αᵣ (F.obj m) (G.obj d) (G.obj d')).hom =
        F.map (m ⊴ᵣ δ G d d' ≫ (αᵣ m (G.obj d) (G.obj d')).hom) ≫
          δᵣ F (m ⊙ᵣ G.obj d) (G.obj d') ≫ δᵣ F m (G.obj d) ⊵ᵣ G.obj d'
      rw [← δᵣ_naturality_right_assoc, δᵣ_associativity, F.map_comp, Category.assoc])
    (fun m => by
      change δᵣ F m (G.obj (𝟙_ D'.carrier)) ≫ F.obj m ⊴ᵣ η G ≫ (ρᵣ (F.obj m)).hom =
        F.map (m ⊴ᵣ η G ≫ (ρᵣ m).hom)
      rw [← δᵣ_naturality_right_assoc, δᵣ_unitality_hom, F.map_comp])

/-- A composite of `M` and `N`, with the right actions of `N` and of the composite restricted
along `G`: the balanced functor is the same. -/
def compositeRestrictRight {M : FinBimodCat k A B} {N : FinBimodCat k B D} {P : FinBimodCat k A D}
    (c : FinBimodCat.Composite M N P) (G : D'.carrier ⥤ D.carrier) [G.Monoidal]
    (hG : IsRightExactLinear k G) :
    FinBimodCat.Composite M (restrictRight G hG N) (restrictRight G hG P) where
  functor := c.functor
  isRelativeDeligneProduct := c.isRelativeDeligneProduct
  leftLinear := c.leftLinear
  rightLinear m := restrictRightLinear G (c.functor.functor.obj m) (c.rightLinear m)
  isBimoduleBalanced :=
    ⟨c.isBimoduleBalanced.1, fun f n d => c.isBimoduleBalanced.2.1 f n (G.obj d),
      fun a m n d => c.isBimoduleBalanced.2.2.1 a m n (G.obj d), c.isBimoduleBalanced.2.2.2.1,
      fun m β n d => c.isBimoduleBalanced.2.2.2.2 m β n (G.obj d)⟩

end FurtherTheory.OuterTwist
