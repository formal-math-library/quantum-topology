/-
The unit cells of a functor from Segal's category, and the functor that is constant at them.
-/
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CellBoundary

/-!
# Unit cells

Let `C` be a functor from Segal's category `Γ` to n-uple simplicial spaces and `u` an object of
`C⟨0⟩`.  The object `⟨0⟩` of `Γ` has exactly one morphism to every `⟨m⟩`, and the multi-index
`(0, …, 0)` receives exactly one morphism from every multi-index `k`.  So `u` has exactly one
image in every level of every value of `C`: the unit cell `HigherCat.unitCell C u m k`, the
degenerate cell of multi-index `k` on the image of `u` in `C⟨m⟩`.  These cells are preserved by
all structure maps, so that sending every cell of any `A` to them is a natural transformation
`HigherCat.unitTransFrom A C u` from `A` to `C`, and a symmetric monoidal functor
`HigherCat.symmMonoidalFun.unitObj A C u`: the functor that is constant at the unit.

An edge of the space of objects of `C⟨0⟩` from `u` to `u'` gives an edge from the constant
functor at `u` to the constant functor at `u'` in the space of symmetric monoidal functors.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-! ### Unit cells -/

/-- The unit cell of `C⟨m⟩` of multi-index `k` given by an object `u` of `C⟨0⟩`: the image of
`u` under the degeneracy to the multi-index `k` and the map induced by `⟨0⟩ ⟶ ⟨m⟩`. -/
def unitCell (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (u : (C.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) : ((C.obj m).obj k) _⦋0⦌ :=
  ((C.map (SegalGamma.unitHom m)).app k).app _
    (((C.obj (0 : ℕ)).map (toZero k.unop).op).app _ u)

/-- The structure maps of a value of `C` preserve the unit cells. -/
theorem unitCell_map_level (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (m : SegalGamma) {k k' : (Fin n → SimplexCategory)ᵒᵖ}
    (f : k ⟶ k') :
    ((C.obj m).map f).app _ (unitCell C u m k) = unitCell C u m k' := by
  have h₁ : ((C.obj m).map f).app (op ⦋0⦌) (unitCell C u m k) =
      ((C.map (SegalGamma.unitHom m)).app k').app (op ⦋0⦌)
        (((C.obj (0 : ℕ)).map f).app (op ⦋0⦌)
          (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u)) :=
    (congrArg (fun t : (C.obj (0 : ℕ)).obj k ⟶ (C.obj m).obj k' =>
      t.app (op ⦋0⦌) (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u))
      ((C.map (SegalGamma.unitHom m)).naturality f)).symm
  have h₂ : (toZero k.unop).op ≫ f = (toZero k'.unop).op :=
    Quiver.Hom.unop_inj (NUpleDiscrete.eq_toZero _)
  have h₃ : ((C.obj (0 : ℕ)).map f).app (op ⦋0⦌)
      (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u) =
      ((C.obj (0 : ℕ)).map (toZero k'.unop).op).app (op ⦋0⦌) u :=
    (congrArg (fun t : (C.obj (0 : ℕ)).obj (op (zeroIndex n)) ⟶ (C.obj (0 : ℕ)).obj k' =>
      t.app (op ⦋0⦌) u) ((C.obj (0 : ℕ)).map_comp (toZero k.unop).op f)).symm.trans
      (congrArg (fun g => ((C.obj (0 : ℕ)).map g).app (op ⦋0⦌) u) h₂)
  exact h₁.trans (congrArg _ h₃)

/-- The maps induced by the morphisms of Segal's category preserve the unit cells. -/
theorem unitCell_map_gamma (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (g : m ⟶ m')
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((C.map g).app k).app _ (unitCell C u m k) = unitCell C u m' k := by
  have h : SegalGamma.unitHom m ≫ g = SegalGamma.unitHom m' := SegalGamma.hom_zero_ext _ _
  exact (congrArg (fun t : (C.obj (0 : ℕ)).obj k ⟶ (C.obj m').obj k =>
      t.app (op ⦋0⦌) (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u))
      (congrArg (fun t => t.app k) (C.map_comp (SegalGamma.unitHom m) g))).symm.trans
    (congrArg (fun g' => ((C.map g').app k).app (op ⦋0⦌)
      (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u)) h)

/-- The unit cell of multi-index `k` is the degenerate cell on the unit cell of multi-index
`(0, …, 0)`, the unit object. -/
theorem unitCell_eq_map_toZero (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    unitCell C u m k =
      ((C.obj m).map (toZero k.unop).op).app _ (unitCell C u m (op (zeroIndex n))) :=
  (unitCell_map_level C u m (toZero k.unop).op).symm

/-- The unit cell of `C⟨0⟩` of multi-index `(0, …, 0)` is the object `u` itself. -/
theorem unitCell_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (u : (C.obj (0 : ℕ)).Obj) :
    unitCell C u (0 : ℕ) (op (zeroIndex n)) = u := by
  have h₁ : SegalGamma.unitHom (0 : ℕ) = 𝟙 _ := SegalGamma.hom_zero_ext _ _
  have h₂ : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
    Quiver.Hom.unop_inj (NUpleDiscrete.eq_toZero _).symm
  unfold unitCell
  rw [h₁, C.map_id]
  change ((C.obj (0 : ℕ)).map (toZero (zeroIndex n)).op).app (op ⦋0⦌) u = u
  rw [h₂, (C.obj (0 : ℕ)).map_id]
  rfl

/-- The unit cell of `C⟨m⟩` of multi-index `(0, …, 0)` is the image of `u` in `C⟨m⟩`, the base
object at which the loopings of `C` are taken. -/
theorem unitCell_zeroIndex (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    unitCell C u m (op (zeroIndex n)) = gammaBase C u m := by
  have h₂ : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
    Quiver.Hom.unop_inj (NUpleDiscrete.eq_toZero _).symm
  unfold unitCell gammaBase
  change ((C.map (SegalGamma.unitHom m)).app (op (zeroIndex n))).app (op ⦋0⦌)
    (((C.obj (0 : ℕ)).map (toZero (zeroIndex n)).op).app (op ⦋0⦌) u) = _
  rw [h₂, (C.obj (0 : ℕ)).map_id]
  rfl

/-! ### The natural transformation that is constant at the unit -/

/-- The natural transformation from `A` to `C` that sends every cell of every value of `A` to
the unit cell of `C` given by the object `u` of `C⟨0⟩`. -/
def unitTransFrom (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (u : (C.obj (0 : ℕ)).Obj) :
    A ⟶ C where
  app m :=
    { app := fun k => SSet.const (unitCell C u m k)
      naturality := fun k k' f => by
        rw [SSet.comp_const, SSet.const_comp, unitCell_map_level] }
  naturality m m' g := by
    ext k : 2
    change ((A.map g).app k) ≫ SSet.const (unitCell C u m' k) =
      SSet.const (unitCell C u m k) ≫ (C.map g).app k
    rw [SSet.comp_const, SSet.const_comp, unitCell_map_gamma]

/-- The natural transformation that is constant at the unit sends every cell to the unit
cell. -/
theorem unitTransFrom_app_app (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj m).obj k) _⦋0⦌) :
    (((unitTransFrom A C u).app m).app k).app _ p = unitCell C u m k := by
  change ((C.obj m).obj k).map _ (unitCell C u m k) = unitCell C u m k
  rw [show ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _]
  exact congrArg (fun g => g (unitCell C u m k)) (((C.obj m).obj k).map_id _)

/-- Composing any natural transformation with the one that is constant at the unit gives the
one that is constant at the unit. -/
theorem comp_unitTransFrom {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (H : A' ⟶ A)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (u : (C.obj (0 : ℕ)).Obj) :
    H ≫ unitTransFrom A C u = unitTransFrom A' C u := by
  ext m k : 4
  exact SSet.comp_const _ _

/-- A natural transformation `G` carries the natural transformation that is constant at the
unit `u` to the one that is constant at the image of `u`. -/
theorem unitTransFrom_comp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : C ⟶ C') (u : (C.obj (0 : ℕ)).Obj) :
    unitTransFrom A C u ≫ G = unitTransFrom A C' (objMap (G.app (0 : ℕ)) u) := by
  ext m k : 4
  change SSet.const (unitCell C u m k) ≫ (G.app m).app k = SSet.const _
  rw [SSet.const_comp]
  congr 1
  have h₁ : ((G.app m).app k).app (op ⦋0⦌) (unitCell C u m k) =
      ((C'.map (SegalGamma.unitHom m)).app k).app (op ⦋0⦌)
        (((G.app (0 : ℕ)).app k).app (op ⦋0⦌)
          (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u)) :=
    (congrArg (fun t : (C.obj (0 : ℕ)).obj k ⟶ (C'.obj m).obj k =>
      t.app (op ⦋0⦌) (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u))
      (congrArg (fun t => t.app k) (G.naturality (SegalGamma.unitHom m))))
  have h₂ : ((G.app (0 : ℕ)).app k).app (op ⦋0⦌)
      (((C.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) u) =
      ((C'.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌)
        (((G.app (0 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) u) :=
    (congrArg (fun t : (C.obj (0 : ℕ)).obj (op (zeroIndex n)) ⟶ (C'.obj (0 : ℕ)).obj k =>
      t.app (op ⦋0⦌) u) ((G.app (0 : ℕ)).naturality (toZero k.unop).op))
  exact h₁.trans (congrArg _ h₂)

/-- A natural transformation `F` to `C` that factors through the one that is constant at a unit
of its own source is constant at a unit of `C`. -/
theorem eq_unitTransFrom_of_unitTransFrom_comp {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (v : (B.obj (0 : ℕ)).Obj) (F : B ⟶ C) :
    unitTransFrom A B v ≫ F = unitTransFrom A C (objMap (F.app (0 : ℕ)) v) :=
  unitTransFrom_comp A F v

/-! ### The functor that is constant at the unit -/

/-- The symmetric monoidal functor from `A` to `C` that is constant at the unit of `C` given
by the object `u` of `C⟨0⟩`. -/
def symmMonoidalFun.unitObj (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) : (symmMonoidalFun A C).Obj :=
  symmMonoidalFun.ofNatTrans (unitTransFrom A C u)

/-- The functor that is constant at the unit takes the unit cell as its value at every cell. -/
theorem symmMonoidalFun.evalAt_unitObj (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) (symmMonoidalFun.unitObj A C u) =
      unitCell C u (1 : ℕ) k :=
  (symmMonoidalFun.evalAt_ofNatTrans (unitTransFrom A C u) k p).trans
    (unitTransFrom_app_app A C u (1 : ℕ) k p)

/-! ### The map from the space of units -/

/-- The cone from the space of objects of `C⟨0⟩` to the diagram of all levels of all values of
`C`: at `(⟨m⟩, k)` the degeneracy to the multi-index `k` followed by the map induced by
`⟨0⟩ ⟶ ⟨m⟩`.  On vertices it sends an object `u` to its unit cells. -/
def unitCone (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (Functor.const (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)).obj (C.obj (0 : ℕ)).core ⟶
      Functor.uncurry.obj C where
  app d := (C.obj (0 : ℕ)).map (toZero d.2.unop).op ≫ (C.map (SegalGamma.unitHom d.1)).app d.2
  naturality d d' f := by
    have h₁ : SegalGamma.unitHom d.1 ≫ f.1 = SegalGamma.unitHom d'.1 :=
      SegalGamma.hom_zero_ext _ _
    have h₂ : (toZero d.2.unop).op ≫ f.2 = (toZero d'.2.unop).op :=
      Quiver.Hom.unop_inj (NUpleDiscrete.eq_toZero _)
    have h₃ : (C.map (SegalGamma.unitHom d.1)).app d.2 ≫ (C.map f.1).app d.2 =
        (C.map (SegalGamma.unitHom d'.1)).app d.2 := by
      rw [← NatTrans.comp_app, ← C.map_comp, h₁]
    change 𝟙 _ ≫ (C.obj (0 : ℕ)).map (toZero d'.2.unop).op ≫
        (C.map (SegalGamma.unitHom d'.1)).app d'.2 =
      ((C.obj (0 : ℕ)).map (toZero d.2.unop).op ≫ (C.map (SegalGamma.unitHom d.1)).app d.2) ≫
        (C.map f.1).app d.2 ≫ (C.obj d'.1).map f.2
    rw [Category.id_comp, Category.assoc, reassoc_of% h₃,
      ← (C.map (SegalGamma.unitHom d'.1)).naturality f.2, ← Category.assoc,
      ← (C.obj (0 : ℕ)).map_comp, h₂]

/-- The cone sends an object `u` of `C⟨0⟩` to its unit cells. -/
theorem unitCone_app_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ((unitCone C).app d).app (op ⦋0⦌) u = unitCell C u d.1 d.2 :=
  rfl

/-- The map from the space of objects of `C⟨0⟩` to the space of symmetric monoidal functors
from `A` to `C` whose vertices are the functors that are constant at the units. -/
def symmMonoidalFun.unitMap (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (C.obj (0 : ℕ)).core ⟶ (symmMonoidalFun A C).core :=
  coherentNat.constMap _ (unitCone C)

/-- The map from the space of objects of `C⟨0⟩` sends an object `u` to the functor that is
constant at the unit given by `u`. -/
theorem symmMonoidalFun.unitMap_app_zero (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) :
    (symmMonoidalFun.unitMap A C).app (op ⦋0⦌) u = symmMonoidalFun.unitObj A C u := by
  refine (coherentNat.constMap_app_zero _ _ u).trans ?_
  unfold symmMonoidalFun.unitObj symmMonoidalFun.ofNatTrans
  congr 1
  ext d : 2
  exact SSet.const_comp u ((unitCone C).app d)

/-- An edge of the space of objects of `C⟨0⟩` from `u` to `u'` gives an edge from the functor
that is constant at `u` to the functor that is constant at `u'` in the space of symmetric
monoidal functors. -/
def symmMonoidalFun.unitEdge (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {u u' : (C.obj (0 : ℕ)).Obj}
    (e : SSet.Edge (X := (C.obj (0 : ℕ)).core) u u') :
    SSet.Edge (X := (symmMonoidalFun A C).core) (symmMonoidalFun.unitObj A C u)
      (symmMonoidalFun.unitObj A C u') :=
  (symmMonoidalFun.unitMap_app_zero A C u) ▸ (symmMonoidalFun.unitMap_app_zero A C u') ▸
    e.map (symmMonoidalFun.unitMap A C)

/-- Objects of `C⟨0⟩` in one path component give functors constant at the unit in one path
component of the space of symmetric monoidal functors. -/
theorem symmMonoidalFun.π₀_mk_unitObj_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {u u' : (C.obj (0 : ℕ)).Obj}
    (h : SSet.π₀.mk (X := (C.obj (0 : ℕ)).core) u = SSet.π₀.mk u') :
    SSet.π₀.mk (X := (symmMonoidalFun A C).core) (symmMonoidalFun.unitObj A C u) =
      SSet.π₀.mk (symmMonoidalFun.unitObj A C u') := by
  rw [← symmMonoidalFun.unitMap_app_zero, ← symmMonoidalFun.unitMap_app_zero]
  exact congrArg (SSet.mapπ₀ (symmMonoidalFun.unitMap A C)) h

end HigherCat
