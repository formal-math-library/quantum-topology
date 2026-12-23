/-
The superspace of numbered coverings with lifts.
-/
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Numbering

/-!
# Numbered coverings with lifts

Let `Br : B ⟶ W` be a map of superspaces. Finite coverings of a space with a map of the covering to
`B` and a compatible map to `W` from the space of selections of points of the covering are
classified by a superspace over the nerve of the groupoid of finite sets.

## Main definitions

* `StringMap J B`: maps from the nerve of a category to a simplicial set.
* `Selection t`: the points of a numbered covering, with all morphisms of the base between them.
* `coveringSpace Br`: the superspace.
* `coveringSpace.sheets`: the projection to the nerve of the groupoid of finite sets.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-! ### Maps from the nerve of a category -/

/-- A map from the nerve of a category to a simplicial set, in any universes. -/
@[ext]
structure StringMap (J : Type*) [Category J] (B : SSet.{w}) where
  /-- The values at strings. -/
  app ⦃n : SimplexCategory⦄ (x : ComposableArrows J n.len) : B.obj (op n)
  /-- They are compatible with simplicial operators. -/
  map_app ⦃m n : SimplexCategory⦄ (φ : m ⟶ n) (x : ComposableArrows J n.len) :
    B.map φ.op (app x) = app (φ.toOrderHom.monotone.functor ⋙ x)

namespace StringMap

variable {J K : Type*} [Category J] [Category K] {B : SSet.{w}}

/-- Composition with a functor. -/
def precomp (F : K ⥤ J) (f : StringMap J B) : StringMap K B where
  app _ x := f.app (x ⋙ F)
  map_app _ _ φ x := f.map_app φ (x ⋙ F)

end StringMap

/-! ### Selections of points of a numbered covering -/

section

variable {I : Type u} [Category.{v} I]

/-- A point of a numbered covering. -/
structure Selection (t : I ⥤ Numbers) where
  /-- The object below. -/
  base : I
  /-- The number of the point. -/
  point : Fin ((t.obj base).last + 1)

namespace Selection

/-- The morphisms are those of the base: a string is a string of the base with a choice of points
over its objects. -/
instance (t : I ⥤ Numbers) : Category (Selection t) where
  Hom x y := x.base ⟶ y.base
  id x := 𝟙 x.base
  comp f g := f ≫ g

/-- The covering, with its own morphisms, maps to the selections. -/
def ofElements (t : I ⥤ Numbers) : (t ⋙ Numbers.elements).Elements ⥤ Selection t where
  obj x := ⟨x.1, x.2⟩
  map f := f.1

/-- The projection to the base. -/
def forget (t : I ⥤ Numbers) : Selection t ⥤ I where
  obj x := x.base
  map f := f

variable {I' : Type*} [Category I']

/-- The selections of a pulled back covering. -/
def pull (φ : I' ⥤ I) (t : I ⥤ Numbers) : Selection (φ ⋙ t) ⥤ Selection t where
  obj x := ⟨φ.obj x.base, x.point⟩
  map f := φ.map f
  map_id x := φ.map_id x.base
  map_comp f g := φ.map_comp f g

/-- The points of a pulled back covering. -/
def pullElements (φ : I' ⥤ I) (t : I ⥤ Numbers) :
    ((φ ⋙ t) ⋙ Numbers.elements).Elements ⥤ (t ⋙ Numbers.elements).Elements where
  obj x := ⟨φ.obj x.1, x.2⟩
  map f := ⟨φ.map f.1, f.2⟩
  map_id x := Subtype.ext (φ.map_id x.1)
  map_comp f g := Subtype.ext (φ.map_comp f.1 g.1)

end Selection

end

/-! ### The superspace -/

variable {B W : Superspace.{w}} (Br : B ⟶ W)

/-- A numbered covering of a simplex with a map to `B` and a compatible map from the selections of
its points to `W`. -/
@[ext]
structure CoveringSimplex (n : SimplexCategory) where
  /-- The covering. -/
  sheets : ComposableArrows Numbers n.len
  /-- The map from the covering. -/
  lift : StringMap (sheets ⋙ Numbers.elements).Elements B.X
  /-- The map from the selections of points. -/
  value : StringMap (Selection sheets) W.X
  /-- They are compatible. -/
  comm ⦃m : SimplexCategory⦄ (x : ComposableArrows (sheets ⋙ Numbers.elements).Elements m.len) :
    Br.hom.app (op m) (lift.app x) = value.app (x ⋙ Selection.ofElements sheets)

namespace CoveringSimplex

variable {Br}

/-- Coverings are pulled back along simplicial operators. -/
def restrict {m n : SimplexCategory} (φ : m ⟶ n) (x : CoveringSimplex Br n) :
    CoveringSimplex Br m where
  sheets := φ.toOrderHom.monotone.functor ⋙ x.sheets
  lift := x.lift.precomp (Selection.pullElements φ.toOrderHom.monotone.functor x.sheets)
  value := x.value.precomp (Selection.pull φ.toOrderHom.monotone.functor x.sheets)
  comm _ y := x.comm (y ⋙ Selection.pullElements _ x.sheets)

/-- The group acts on the values. -/
def act {n : SimplexCategory} (z : ComposableArrows ParityCat.{w} n.len)
    (x : CoveringSimplex Br n) : CoveringSimplex Br n where
  sheets := x.sheets
  lift :=
    { app := fun m y => smulApp BZTwo.{w}.X B.X (n := op m)
        (y ⋙ CategoryOfElements.π _ ⋙ z : ComposableArrows ParityCat.{w} m.len) (x.lift.app y)
      map_app := fun _ _ φ y => (map_smulApp BZTwo.{w}.X B.X φ.op _ _).trans
        (congrArg (smulApp BZTwo.{w}.X B.X _) (x.lift.map_app φ y)) }
  value :=
    { app := fun m y => smulApp BZTwo.{w}.X W.X (n := op m)
        (y ⋙ Selection.forget _ ⋙ z : ComposableArrows ParityCat.{w} m.len) (x.value.app y)
      map_app := fun _ _ φ y => (map_smulApp BZTwo.{w}.X W.X φ.op _ _).trans
        (congrArg (smulApp BZTwo.{w}.X W.X _) (x.value.map_app φ y)) }
  comm _ y := ((isModHom_iff_smulApp _ _ _ Br.hom).1 inferInstance _ _ _).trans
    (congrArg (smulApp BZTwo.{w}.X W.X _) (x.comm y))

/-- Simplices with the same covering are equal if their maps are. -/
theorem ext_maps {n : SimplexCategory} {t : ComposableArrows Numbers n.len}
    {l l' : StringMap (t ⋙ Numbers.elements).Elements B.X} {v v' : StringMap (Selection t) W.X}
    {h : ∀ ⦃m : SimplexCategory⦄ (x : ComposableArrows (t ⋙ Numbers.elements).Elements m.len),
      Br.hom.app (op m) (l.app x) = v.app (x ⋙ Selection.ofElements t)}
    {h' : ∀ ⦃m : SimplexCategory⦄ (x : ComposableArrows (t ⋙ Numbers.elements).Elements m.len),
      Br.hom.app (op m) (l'.app x) = v'.app (x ⋙ Selection.ofElements t)}
    (hl : ∀ (m : SimplexCategory) (x : ComposableArrows _ m.len), l.app x = l'.app x)
    (hv : ∀ (m : SimplexCategory) (x : ComposableArrows _ m.len), v.app x = v'.app x) :
    (⟨t, l, v, h⟩ : CoveringSimplex Br n) = ⟨t, l', v', h'⟩ := by
  obtain rfl : l = l' := StringMap.ext (funext fun m => funext (hl m))
  obtain rfl : v = v' := StringMap.ext (funext fun m => funext (hv m))
  rfl

theorem act_one {n : SimplexCategoryᵒᵖ} (x : CoveringSimplex Br n.unop) :
    act (oneApp BZTwo.{w}.X n) x = x :=
  ext_maps (fun m _ => oneApp_smulApp BZTwo.{w}.X B.X (n := op m) _)
    fun m _ => oneApp_smulApp BZTwo.{w}.X W.X (n := op m) _

theorem act_mul {n : SimplexCategoryᵒᵖ} (a b : BZTwo.{w}.X.obj n)
    (x : CoveringSimplex Br n.unop) :
    act (mulApp BZTwo.{w}.X a b) x = act a (act b x) :=
  ext_maps
    (fun m y => mulApp_smulApp BZTwo.{w}.X B.X (n := op m)
      (y ⋙ CategoryOfElements.π _ ⋙ a : ComposableArrows ParityCat.{w} m.len)
      (y ⋙ CategoryOfElements.π _ ⋙ b : ComposableArrows ParityCat.{w} m.len) (x.lift.app y))
    fun m y => mulApp_smulApp BZTwo.{w}.X W.X (n := op m)
      (y ⋙ Selection.forget _ ⋙ a : ComposableArrows ParityCat.{w} m.len)
      (y ⋙ Selection.forget _ ⋙ b : ComposableArrows ParityCat.{w} m.len) (x.value.app y)

end CoveringSimplex

/-- The superspace of numbered coverings with lifts. -/
def coveringSpace : Superspace.{w} where
  X :=
    { obj := fun n => CoveringSimplex Br n.unop
      map := fun φ => ↾(CoveringSimplex.restrict φ.unop)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  mod :=
    { smul :=
        { app := fun _ => ↾fun x => CoveringSimplex.act x.1 x.2
          naturality := fun _ _ _ => rfl }
      one_smul := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
        CoveringSimplex.act_one x.2)
      mul_smul := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
        CoveringSimplex.act_mul x.1.1 x.1.2 x.2) }

/-- The nerve of the groupoid of finite sets, with the trivial action. -/
def numbersSpace : Superspace.{w} where
  X := nerve Numbers ⋙ uliftFunctor.{w}
  mod :=
    { smul := { app := fun _ => ↾fun x => x.2 }
      one_smul := rfl
      mul_smul := rfl }

/-- The covering of a covering with lifts. -/
def coveringSpace.sheets : coveringSpace Br ⟶ numbersSpace.{w} where
  hom := { app := fun _ => ↾fun x => ⟨x.sheets⟩ }
  isModHom := ⟨rfl⟩

end FurtherProofs.MultifusionClassification
