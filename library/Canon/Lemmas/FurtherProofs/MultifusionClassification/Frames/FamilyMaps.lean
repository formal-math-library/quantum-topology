/-
Strict 2-functors between families of 2-categories with an action.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Commutant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Basic

/-!
# Maps of 2-categories with an action

Let strict 2-functors `F` carry an action on some 2-categories to an action on others.  Strict
2-functors, transformations and modifications that commute with the second action may lie over such
that commute with the first one.  They do so closed under all operations.

## Main definitions

* `ActedFamily.Map M M' f σ`: strict 2-functors that carry one action to another.
* `ActedFamily.Map.predicates F P P'`: the pairs that correspond under `F`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

namespace ActedFamily

variable {k : Type w} [Field k] {ι κ : Type} {S S' : Type u} [Quiver.{u} S] [Quiver.{u} S']

/-- Strict 2-functors between 2-categories with an action that commute with the actions. -/
structure Map (M : ActedFamily.{w, u} k ι S) (M' : ActedFamily.{w, u} k κ S') (f : κ → ι)
    (σ : S ⥤q S') where
  /-- The maps of objects. -/
  obj {i : κ} : M.hom (f i) → M'.hom i
  /-- The 2-functors. -/
  fn (i : κ) : LinearTwoFun (M.hom (f i)) (M'.hom i) obj
  /-- They commute with vertices on objects. -/
  obj_act {i : κ} (r : S) (x : M.hom (f i)) : obj (M.act r x) = M'.act (σ.obj r) (obj x)
  /-- They commute with vertices. -/
  fn_act {i : κ} (r : S) (x y : M.hom (f i)) :
    (M.fn r).map x y ⋙ (fn i).map _ _ ≍ (fn i).map x y ⋙ (M'.fn (σ.obj r)).map _ _
  /-- They commute with edges. -/
  fn_edge {i : κ} {r s : S} (φ : r ⟶ s) (x : M.hom (f i)) :
    ((fn i).map _ _).obj (M.edge φ x) ≍ M'.edge (σ.map φ) (obj x)
  /-- They preserve the naturality of edges. -/
  fn_swap {i : κ} {r s : S} (φ : r ⟶ s) {x y : M.hom (f i)} (p : x ⟶ y) :
    cell (((fn i).map _ _).map (M.swap φ p).hom) =
      cell (M'.swap (σ.map φ) (((fn i).map x y).obj p)).hom

namespace Map

variable {M : ActedFamily.{w, u} k ι S} {M' : ActedFamily.{w, u} k κ S'} {f : κ → ι} {σ : S ⥤q S'}
  (F : Map M M' f σ) {i j l : κ}

/-- The 2-functor `U'` corresponds to `U`. -/
structure FunOver (U' : M'.Fun i j) (U : M.Fun (f i) (f j)) : Prop where
  /-- On objects. -/
  obj (x : M.hom (f j)) : U'.obj (F.obj x) = F.obj (U.obj x)
  /-- On morphisms. -/
  fn (x y : M.hom (f j)) : (F.fn j).map x y ⋙ U'.fn.map _ _ ≍ U.fn.map x y ⋙ (F.fn i).map _ _

/-- The transformation `T'` corresponds to `T`. -/
structure TransOver {U' V' : M'.Fun i j} {U V : M.Fun (f i) (f j)} (T' : Trans U' V')
    (T : Trans U V) : Prop where
  /-- The components. -/
  app (x : M.hom (f j)) : T'.app (F.obj x) ≍ ((F.fn i).map _ _).obj (T.app x)
  /-- The naturality. -/
  nat {x y : M.hom (f j)} (p : x ⟶ y) :
    cell (T'.nat (((F.fn j).map x y).obj p)).hom = mapFun (F.fn i) (cell (T.nat p).hom)

/-- The modification `Γ'` corresponds to `Γ`. -/
def ModificationOver {U' V' : M'.Fun i j} {U V : M.Fun (f i) (f j)} {T₁' T₂' : Trans U' V'}
    {T₁ T₂ : Trans U V} (Γ' : T₁' ⟶ T₂') (Γ : T₁ ⟶ T₂) : Prop :=
  ∀ x : M.hom (f j), cell (component Γ' (F.obj x)) = mapFun (F.fn i) (cell (component Γ x))

/-- The pairs that correspond. -/
def predicates (P' : M'.FunctorClass) (P : M.FunctorClass) :
    PairPredicates P'.gray (P.gray.reindex f) where
  obj U' U := F.FunOver U'.1 U.1
  one {_ _ U' V' U V} T' T := F.TransOver (U' := U'.1) (V' := V'.1) (U := U.1) (V := V.1) T' T
  two {_ _ U' V' U V T₁' T₂' T₁ T₂} Γ' Γ := F.ModificationOver (U' := U'.1) (V' := V'.1) (U := U.1)
    (V := V.1) (T₁' := T₁') (T₂' := T₂') (T₁ := T₁) (T₂ := T₂) Γ' Γ

end Map

end ActedFamily

end FurtherProofs.MultifusionClassification
