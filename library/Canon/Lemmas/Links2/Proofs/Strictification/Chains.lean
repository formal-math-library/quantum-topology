import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus
import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The chains of a calculus of squares as a diagram of categories

In the data of a calculus of squares, the vertical arrows between the horizontal chains of a length
are a set with sources and targets.  They form a category, and restriction along the operators of
the simplex category makes these categories a strict diagram.

## Main definitions

* `Published2.Links.Strictification.Chain C n`: the category of the chains of length `n`.
* `Published2.Links.Strictification.chains C`: the diagram of these categories, as a pseudofunctor.
-/

universe u

open CategoryTheory Opposite Bicategory Simplicial HigherCat.PointedMorita

namespace Published2.Links.Strictification

/-- A horizontal chain of a length, as an object of a category. -/
@[ext]
structure Chain (C : SquareData.{u}) (n : ℕ) : Type u where
  /-- The chain. -/
  val : C.Ob n

namespace Chain

variable {C : SquareData.{u}} {l m n : ℕ}

/-- A vertical arrow with a given source and a given target. -/
@[ext]
structure Hom (x y : Chain C n) : Type u where
  /-- The arrow. -/
  val : C.Mor n
  src_val : C.src val = x.val
  tgt_val : C.tgt val = y.val

instance : Category (Chain C n) where
  Hom := Hom
  id x := ⟨C.one x.val, C.src_one _, C.tgt_one _⟩
  comp f g := ⟨C.comp f.val g.val (f.tgt_val.trans g.src_val.symm),
    (C.src_comp _ _ _).trans f.src_val, (C.tgt_comp _ _ _).trans g.tgt_val⟩
  id_comp _ := Hom.ext (C.one_comp' _)
  comp_id _ := Hom.ext (C.comp_one' _)
  assoc _ _ _ := Hom.ext (C.assoc _ _ _ _ _)

/-- Arrows of the category with the same underlying arrow are equal. -/
@[ext]
theorem hom_ext {x y : Chain C n} {f g : x ⟶ y} (h : f.val = g.val) : f = g :=
  Hom.ext h

/-- The identity of an equality of chains is an identity arrow. -/
theorem eqToHom_val {x y : Chain C n} (h : x = y) : (eqToHom h).val = C.one y.val := by
  subst h
  rfl

/-- The identity of an equality of chains can be left out before an arrow. -/
theorem eqToHom_comp_val {x y z : Chain C n} (h : x = y) (f : y ⟶ z) :
    (eqToHom h ≫ f).val = f.val := by
  subst h
  simp

/-- The identity of an equality of chains can be left out after an arrow. -/
theorem comp_eqToHom_val {x y z : Chain C n} (f : x ⟶ y) (h : y = z) :
    (f ≫ eqToHom h).val = f.val := by
  subst h
  simp

/-- Functors to the category of chains with the same underlying chains and arrows are equal. -/
theorem functor_ext {D : Type u} [Category.{u} D] {F G : D ⥤ Chain C n}
    (h : ∀ x, (F.obj x).val = (G.obj x).val)
    (h' : ∀ ⦃x y : D⦄ (f : x ⟶ y), (F.map f).val = (G.map f).val) : F = G :=
  CategoryTheory.Functor.ext (fun x => Chain.ext (h x)) fun x y f => hom_ext (by
    rw [eqToHom_comp_val, comp_eqToHom_val, h'])

/-- Restriction along an operator. -/
@[simps]
def restrict (θ : ⦋m⦌ ⟶ ⦋n⦌) : Chain C n ⥤ Chain C m where
  obj x := ⟨C.res θ x.val⟩
  map f := ⟨C.resM θ f.val, (C.src_resM _ _).trans (congrArg _ f.src_val),
    (C.tgt_resM _ _).trans (congrArg _ f.tgt_val)⟩
  map_id _ := hom_ext (C.resM_one _ _)
  map_comp _ _ := hom_ext (C.resM_comp _ _ _ _)

end Chain

/-- The categories of the chains of all lengths, with their strict restrictions. -/
def chainDiagram (C : SquareData.{u}) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj X := Cat.of (Chain C X.unop.len)
  map f := (Chain.restrict f.unop).toCatHom
  map_id _ := Cat.Hom.ext (Chain.functor_ext (fun _ => C.res_id _) fun _ _ _ => C.resM_id _)
  map_comp _ _ := Cat.Hom.ext (Chain.functor_ext (fun _ => (C.res_res _ _ _).symm)
    fun _ _ _ => (C.resM_resM _ _ _).symm)

/-- The categories of the chains of all lengths, as a pseudofunctor. -/
def chains (C : SquareData.{u}) : LocallyDiscrete SimplexCategoryᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (chainDiagram C).toPseudofunctor'

variable (C : SquareData.{u})

/-- The comparison isomorphism of an identity consists of identity arrows. -/
theorem chains_mapId_val (X : SimplexCategoryᵒᵖ) (x : Chain C X.unop.len) :
    Chain.Hom.val (((chains C).mapId (.mk X)).hom.toNatTrans.app x) = C.one x.val :=
  (congrArg Chain.Hom.val (Cat.eqToHom_app _ _ ((chainDiagram C).map_id X) x)).trans
    (Chain.eqToHom_val _)

/-- The comparison isomorphism of a composite consists of identity arrows. -/
theorem chains_mapComp'_val {X Y Z : SimplexCategoryᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f.toLoc ≫ g.toLoc = h.toLoc) (x : Chain C X.unop.len) :
    Chain.Hom.val (((chains C).mapComp' f.toLoc g.toLoc h.toLoc w).hom.toNatTrans.app x) =
      C.one (C.res h.unop x.val) := by
  obtain rfl : f ≫ g = h := congrArg (·.as) w
  refine (congrArg (fun i : (chains C).map (f ≫ g).toLoc ≅ _ =>
    Chain.Hom.val (i.hom.toNatTrans.app x))
      ((chains C).mapComp'_eq_mapComp f.toLoc g.toLoc)).trans ?_
  exact (congrArg Chain.Hom.val
    (Cat.eqToHom_app _ _ ((chainDiagram C).map_comp f g) x)).trans
      ((Chain.eqToHom_val _).trans (congrArg C.one (C.res_res _ _ _)))

/-- The inverse of the comparison isomorphism of a composite consists of identity arrows. -/
theorem chains_mapComp'_inv_val {X Y Z : SimplexCategoryᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f.toLoc ≫ g.toLoc = h.toLoc) (x : Chain C X.unop.len) :
    Chain.Hom.val (((chains C).mapComp' f.toLoc g.toLoc h.toLoc w).inv.toNatTrans.app x) =
      C.one (C.res h.unop x.val) := by
  obtain rfl : f ≫ g = h := congrArg (·.as) w
  refine (congrArg (fun i : (chains C).map (f ≫ g).toLoc ≅ _ =>
    Chain.Hom.val (i.inv.toNatTrans.app x))
      ((chains C).mapComp'_eq_mapComp f.toLoc g.toLoc)).trans ?_
  exact (congrArg Chain.Hom.val
    (Cat.eqToHom_app _ _ ((chainDiagram C).map_comp f g).symm x)).trans (Chain.eqToHom_val _)

end Published2.Links.Strictification
