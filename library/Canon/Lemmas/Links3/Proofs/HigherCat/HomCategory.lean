import Canon.HigherCat.ComponentCategory
import Canon.Lemmas.Links3.Proofs.HigherCat.ComponentCategory
import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Calculus

/-!
# The category of 1-morphisms between two objects

The proof's `MultiSimplicialSpace.homCategory hX hN x y` has the 1-morphisms from `x` to `y` of an
n-fold Segal space `X` as objects and the path components of their 2-morphisms as morphisms. It is
the official category of components of the mapping space from `x` to `y`; when `X` is a two-fold
Segal space it is the official homotopy category of the mapping space. In higher dimensions the
homotopy category also identifies 2-morphisms that are equivalent through 3-morphisms.

## Main definitions

* `homCategoryIso`: the isomorphism with the category of components of the mapping space.
* `homCategoryHoCatIso`: for a two-fold Segal space, the isomorphism with the homotopy category
  of the mapping space.
-/

namespace Published3.Links.HomCategory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon Canon.MultiSimplicialSpace
open ComponentCategory (componentFunctor homEquiv isoOfBijective)

variable {n : ℕ} {Y : MultiSimplicialSpace.{0} (n + 1)}

/-- The two lines along the first index agree. -/
def lineIso (Y : NUpleSimplicialSpace.{0} (n + 1)) : firstLine Y ≅ Y.zeroSlice :=
  Functor.isoWhiskerRight (sliceIso Y) ((evaluation _ _).obj (op (zeroIndex n)))

/-- An object has the same place in the two lines. -/
theorem lineIso_lineObject (x : Y.Object) :
    ((lineIso Y).hom.app (op ⦋0⦌)).app (op ⦋0⦌) (lineObject x) =
      NUpleSimplicialSpace.objZero Y x :=
  MappingSpace.sliceIso_objectSimplex (X := Y) x (op (zeroIndex n))

/-- An isomorphism of spaces gives an equivalence of their homotopy categories. -/
theorem isEquivalence_map {X X' : NUpleSimplicialSpace.{0} (n + 1)} (e : X ≅ X') :
    (hoCat.map e.hom).IsEquivalence :=
  .mk' (hoCat.map e.inv) (eqToIso (by rw [← hoCat.map_comp, e.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, e.inv_hom_id, hoCat.map_id]))

variable (hY : IsInjectivelyFibrant Y) (hS : ∀ l, (Y.direction 0 l).IsSegalSpace)

/-- The functor to the homotopy category of the official line. -/
noncomputable def lineFunctor :
    @Functor Y.Object (MultiSimplicialSpace.componentCategory hY hS)
      (hoCat (ofSimplicial.obj (NUpleSimplicialSpace.zeroSlice Y))) _ :=
  letI := MultiSimplicialSpace.componentCategory hY hS
  (componentFunctor hY hS ⋙ hoCat.map (ofSimplicial.mapIso (lineIso Y)).hom).copyObj
    (fun x => hoCat.mk (NUpleSimplicialSpace.objZero Y x))
    fun x => eqToIso (congrArg hoCat.mk (lineIso_lineObject x))

/-- The functor to the homotopy category of the official line is bijective on morphisms. -/
noncomputable def lineFunctorFullyFaithful :
    letI := MultiSimplicialSpace.componentCategory hY hS
    (lineFunctor hY hS).FullyFaithful :=
  letI := MultiSimplicialSpace.componentCategory hY hS
  have := isEquivalence_map (ofSimplicial.mapIso (lineIso Y))
  (((show (componentFunctor hY hS).FullyFaithful from
    { preimage := fun {x y} f => (homEquiv hY hS x y).symm f
      map_preimage := fun {x y} f => (homEquiv hY hS x y).apply_symm_apply f
      preimage_map := fun {x y} f => (homEquiv hY hS x y).symm_apply_apply f }).comp
    (.ofFullyFaithful _)).ofIso (Functor.isoCopyObj _ _ _))

/-- The functor to the official category of components. -/
noncomputable def toComponentCat :
    @Functor Y.Object (MultiSimplicialSpace.componentCategory hY hS)
      (NUpleSimplicialSpace.ComponentCat Y) _ :=
  letI := MultiSimplicialSpace.componentCategory hY hS
  { obj := fun x => x
    map := fun f => InducedCategory.homMk ((lineFunctor hY hS).map f)
    map_id := fun x => InducedCategory.hom_ext ((lineFunctor hY hS).map_id x)
    map_comp := fun f g => InducedCategory.hom_ext ((lineFunctor hY hS).map_comp f g) }

/-- **The category of components** of the arrows of `Y` is the official one. -/
noncomputable def componentCatIso :
    @Cat.of Y.Object (MultiSimplicialSpace.componentCategory hY hS) ≅
      Cat.of (NUpleSimplicialSpace.ComponentCat Y) :=
  letI := MultiSimplicialSpace.componentCategory hY hS
  isoOfBijective (F := toComponentCat hY hS)
    { preimage := fun f => (lineFunctorFullyFaithful hY hS).preimage f.hom
      map_preimage := fun f =>
        InducedCategory.hom_ext ((lineFunctorFullyFaithful hY hS).map_preimage f.hom)
      preimage_map := fun f => (lineFunctorFullyFaithful hY hS).preimage_map f }
    (Equiv.refl _) fun _ => rfl

/-- Isomorphic spaces have isomorphic categories of components. -/
noncomputable def componentCatMapIso {W V : NUpleSimplicialSpace.{0} (n + 1)} (e : W ≅ V) :
    Cat.of (ComponentCat W) ≅ Cat.of (ComponentCat V) where
  hom := (componentMap e.hom).toCatHom
  inv := (componentMap e.inv).toCatHom
  hom_inv_id := congrArg Functor.toCatHom ((componentMap_comp _ _).symm.trans
    ((congrArg componentMap e.hom_inv_id).trans (componentMap_id W)))
  inv_hom_id := congrArg Functor.toCatHom ((componentMap_comp _ _).symm.trans
    ((congrArg componentMap e.inv_hom_id).trans (componentMap_id V)))

/-- **The category of 1-morphisms** from `x` to `y` and components of 2-morphisms is the official
category of components of the mapping space. -/
noncomputable def homCategoryIso {X : MultiSimplicialSpace.{0} (n + 2)}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (x y : X.Object) :
    @Cat.of (Hom x y).Object (homCategory hX hN x y) ≅
      Cat.of (ComponentCat (SegalSpace.mappingSpace X x y)) :=
  componentCatIso _ _ ≪≫ componentCatMapIso (MappingSpace.homIso x y)

/-- An index of length one is its only entry. -/
def indexIso : Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
    Functor.prod' (𝟭 _) ((Functor.const _).obj (zeroIndex 0)) ⋙ consFunctor 0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun k => Pi.isoMk (C := fun _ : Fin 1 => SimplexCategory)
      fun i => Fin.cases (Iso.refl (k 0)) (fun m => m.elim0) i)
    (by intro k k' f; funext i; fin_cases i; simp; rfl)

/-- A space with one index is recovered from its line. -/
def ofLineIso (W : NUpleSimplicialSpace.{0} 1) : ofSimplicial.obj W.zeroSlice ≅ W :=
  Functor.isoWhiskerRight (NatIso.op indexIso).symm W

/-- An object of a space with one index is recovered from its place in the line. -/
theorem ofLineIso_objZero (W : NUpleSimplicialSpace.{0} 1) (x : W.Obj) :
    objMap (ofLineIso W).hom (W.objZero x) = x := by
  have h : (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
      (indexIso.inv.app (zeroIndex 1)).op = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  exact congrArg (fun t => t.app (op ⦋0⦌) x)
    ((W.map_comp _ _).symm.trans ((congrArg W.map h).trans (W.map_id _)))

/-- The functor from the category of components of a space with one index to its homotopy
category. -/
noncomputable def toHoCat (W : NUpleSimplicialSpace.{0} 1) : ComponentCat W ⥤ hoCat W :=
  (inducedFunctor _ ⋙ hoCat.map (ofLineIso W).hom).copyObj hoCat.mk
    fun x => eqToIso (congrArg hoCat.mk (ofLineIso_objZero W x))

/-- The category of components of a space with one index is its homotopy category. -/
noncomputable def hoCatIso (W : NUpleSimplicialSpace.{0} 1) :
    Cat.of (ComponentCat W) ≅ Cat.of (hoCat W) :=
  have := isEquivalence_map (ofLineIso W)
  isoOfBijective (F := toHoCat W)
    (((fullyFaithfulInducedFunctor _).comp (.ofFullyFaithful _)).ofIso (Functor.isoCopyObj _ _ _))
    ⟨hoCat.mk, fun p => p.as, fun _ => rfl, fun _ => rfl⟩ fun _ => rfl

/-- **The category of 1-morphisms** from `x` to `y` in a two-fold Segal space is the official
homotopy category of the mapping space. -/
noncomputable def homCategoryHoCatIso {X : MultiSimplicialSpace.{0} 2}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (x y : X.Object) :
    @Cat.of (Hom x y).Object (homCategory hX hN x y) ≅
      Cat.of (hoCat (SegalSpace.mappingSpace X x y)) :=
  homCategoryIso hX hN x y ≪≫ hoCatIso _

end Published3.Links.HomCategory
