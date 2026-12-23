import Canon.Lemmas.InfinityCat.CylinderNerve
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The simplicial set of maps between nerves of small and large categories

For a small category `A` and a category `D`, maps from the nerve of `A`, moved to the universe
of `D`, to the nerve of `D` are functors, and the simplicial set of these maps is the nerve of the
category of functors.

## Main definitions

* `InfinityCat.FunctorNerve.toFunctorNerve`, `InfinityCat.FunctorNerve.ofFunctorNerve`: the
  inverse isomorphisms, with `InfinityCat.FunctorNerve.evalNerve` the evaluation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

namespace FunctorNerve

variable {A : Type} [Category.{u} A] {B : Type} [Category.{u} B]
  {D : Type (u + 1)} [Category.{u} D]

/-- The nerve of a small category, in the universe of large categories. -/
abbrev smallNerve (A : Type) [Category.{u} A] : SSet.{u + 1} :=
  nerve (AsSmall.{u + 1} A)

/-- The map of nerves of a functor between small categories. -/
def smallNerveMap (F : A ⥤ B) : smallNerve.{u} A ⟶ smallNerve.{u} B :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up)

/-- The map of nerves of a functor from a small category to a large one. -/
def mapOfFunctor (F : A ⥤ D) : smallNerve.{u} A ⟶ nerve D where
  app _ := ↾fun x => x ⋙ AsSmall.down ⋙ F

/-- The object of the vertex that a map of nerves assigns to an object. -/
def objOfMap (P : smallNerve.{u} A ⟶ nerve D) (a : A) : D :=
  nerveEquiv (P.app (op ⦋0⦌) (nerveEquiv.symm ((AsSmall.up (C := A)).obj a)))

/-- The functor of a map of nerves from a small category to a large one. -/
def functorOfMap (P : smallNerve.{u} A ⟶ nerve D) : A ⥤ D where
  obj := objOfMap P
  map f := nerve.homEquiv ((nerve.edgeMk ((AsSmall.up (C := A)).map f)).map P)
  map_id a := by
    refine Eq.trans (congrArg nerve.homEquiv ?_) (nerve.homEquiv_id _)
    rw [CategoryTheory.Functor.map_id, nerve.edgeMk_id]
    exact Edge.map_id (X := smallNerve.{u} A) _ P
  map_comp {a b c} f g := (nerve.homEquiv_comp
    (((nerve.nonempty_compStruct_iff _ _ _).2 ((AsSmall.up (C := A)).map_comp f g).symm).some.map
      P)).symm

/-- The functor of the map of a functor is that functor. -/
theorem functorOfMap_mapOfFunctor (F : A ⥤ D) : functorOfMap (mapOfFunctor F) = F := by
  refine CategoryTheory.Functor.hext (fun a => rfl) fun a b f => heq_of_eq ?_
  obtain h := nerve.homEquiv_apply
    ((nerve.edgeMk ((AsSmall.up (C := A)).map f)).map (mapOfFunctor F))
  refine h.trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Edges of a nerve on the same simplex give the same morphism. -/
theorem heq_homEquiv {C : Type (u + 1)} [Category.{u} C] {x y x' y' : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) (e' : (nerve C).Edge x' y') (h : e.edge = e'.edge) :
    HEq (nerve.homEquiv e) (nerve.homEquiv e') := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]

/-- The image of the edge of a morphism under the map of nerves of a functor. -/
theorem smallNerveMap_app_mk₁ (F : B ⥤ A) {a b : B} (f : a ⟶ b) :
    (smallNerveMap.{u} F).app (op ⦋1⦌) (ComposableArrows.mk₁ ((AsSmall.up (C := B)).map f)) =
      ComposableArrows.mk₁ ((AsSmall.up (C := A)).map (F.map f)) :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An edge of a nerve is the edge of its morphism. -/
theorem edge_eq_mk₁ {C : Type (u + 1)} [Category.{u} C] {x y : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) : e.edge = ComposableArrows.mk₁ (nerve.homEquiv e) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk, nerve.edgeMk_edge]
  rfl

/-- Restricting along a functor composes the functor of a map with it. -/
theorem functorOfMap_comp (F : B ⥤ A) (P : smallNerve.{u} A ⟶ nerve D) :
    functorOfMap (smallNerveMap F ≫ P) = F ⋙ functorOfMap P := by
  refine CategoryTheory.Functor.hext (fun b => congrArg (fun v => nerveEquiv (P.app (op ⦋0⦌) v))
    (ComposableArrows.ext₀ rfl)) fun a b f => ?_
  exact heq_homEquiv _ _
    (congrArg (fun z => (P.app (op ⦋1⦌) z : (nerve D) _⦋1⦌)) (smallNerveMap_app_mk₁ F f))

/-- A map of nerves is the map of its functor. -/
theorem mapOfFunctor_functorOfMap (P : smallNerve.{u} A ⟶ nerve D) :
    mapOfFunctor (functorOfMap P) = P := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine Eq.trans ?_ (edge_eq_mk₁
    ((nerve.edgeMk ((AsSmall.up (C := A)).map (AsSmall.down.map f))).map P)).symm
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (A)

/-- A chain in the product with an interval, as a chain and a simplex of the interval. -/
def splitMap (m : ℕ) : smallNerve.{u} (Fin (m + 1) × A) ⟶ smallNerve.{u} A ⊗ Δ[m] where
  app d := ↾fun x => (x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.snd (Fin (m + 1)) A ⋙ AsSmall.up,
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i => ((x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst (Fin (m + 1)) A).obj i), fun i j h =>
        leOfHom ((x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst (Fin (m + 1)) A).map (homOfLE h))⟩))
  naturality d d' θ := by
    ext x
    exact Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl)

/-- A chain and a simplex of the interval, as a chain in the product. -/
def joinMap (m : ℕ) : smallNerve.{u} A ⊗ Δ[m] ⟶ smallNerve.{u} (Fin (m + 1) × A) where
  app d := ↾fun p => (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor.prod'
    ((p.1 : ComposableArrows (AsSmall.{u + 1} A) d.unop.len) ⋙ AsSmall.down) ⋙ AsSmall.up
  naturality d d' θ := by
    ext p
    rfl

/-- Joining and splitting a chain gives it back. -/
theorem joinMap_splitMap (m : ℕ) : joinMap.{u} A m ≫ splitMap A m = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl)

/-- Splitting commutes with the maps between intervals. -/
theorem splitMap_whiskerLeft {m m' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌) :
    splitMap.{u} A m' ≫ (smallNerve.{u} A ◁ stdSimplex.map f) =
      smallNerveMap ((SimplexCategory.toCat.map f).toFunctor.prod (𝟭 A)) ≫ splitMap A m := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl)

variable (D)

/-- Evaluation of chains of functors at chains of objects. -/
def evalNerve : smallNerve.{u} A ⊗ (nerve (A ⥤ D) : SSet.{u + 1}) ⟶ nerve D where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} A) d.unop.len ×
      ComposableArrows (A ⥤ D) d.unop.len) =>
    p.2.prod' (p.1 ⋙ AsSmall.down) ⋙ Functor.uncurry.obj (𝟭 (A ⥤ D))
  naturality _ _ _ := rfl

/-- The map from the nerve of functors to the maps between nerves. -/
def ofFunctorNerve : (nerve (A ⥤ D) : SSet.{u + 1}) ⟶ (ihom (smallNerve.{u} A)).obj (nerve D) :=
  curry (evalNerve A D)

variable {A D}

/-- The map out of the product with an interval that a simplex of maps is. -/
def simplexMap {m : ℕ} (σ : ((ihom (smallNerve.{u} A)).obj (nerve D)) _⦋m⦌) :
    smallNerve.{u} A ⊗ Δ[m] ⟶ nerve D :=
  uncurry (yonedaEquiv.symm σ)

/-- A face or degeneracy of a simplex of maps is its restriction. -/
theorem simplexMap_map {m m' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌)
    (σ : ((ihom (smallNerve.{u} A)).obj (nerve D)) _⦋m⦌) :
    simplexMap (((ihom (smallNerve.{u} A)).obj (nerve D)).map f.op σ) =
      (smallNerve.{u} A ◁ stdSimplex.map f) ≫ simplexMap σ := by
  unfold simplexMap
  rw [← uncurry_natural_left]
  refine congrArg uncurry (SSet.yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

variable (A D)

/-- The map from the maps between nerves to the nerve of functors. -/
def toFunctorNerve : (ihom (smallNerve.{u} A)).obj (nerve D) ⟶ (nerve (A ⥤ D) : SSet.{u + 1}) where
  app d := ↾fun σ => Functor.curry.obj
    (functorOfMap (splitMap A d.unop.len ≫ simplexMap (m := d.unop.len) σ))
  naturality d d' θ := by
    ext σ
    change Functor.curry.obj (functorOfMap (splitMap A d'.unop.len ≫
      simplexMap (((ihom (smallNerve.{u} A)).obj (nerve D)).map θ.unop.op σ))) = _
    rw [simplexMap_map]
    refine (congrArg (fun P => Functor.curry.obj (functorOfMap P))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (splitMap_whiskerLeft A θ.unop)).trans (Category.assoc _ _ _)))).trans ?_
    refine (congrArg Functor.curry.obj (functorOfMap_comp _ _)).trans ?_
    rfl

variable {A D}

/-- Evaluation at a simplex of the nerve of functors is the functor of that simplex. -/
theorem splitMap_evalNerve {m : ℕ} (y : (nerve (A ⥤ D) : SSet.{u + 1}) _⦋m⦌) :
    splitMap A m ≫ (smallNerve.{u} A ◁ yonedaEquiv.symm y) ≫ evalNerve A D =
      mapOfFunctor (Functor.uncurry.obj y) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl

/-- The simplex of maps of a simplex of functors. -/
theorem simplexMap_ofFunctorNerve {m : ℕ} (y : (nerve (A ⥤ D) : SSet.{u + 1}) _⦋m⦌) :
    simplexMap ((ofFunctorNerve A D).app _ y) =
      (smallNerve.{u} A ◁ yonedaEquiv.symm y) ≫ evalNerve A D := by
  rw [simplexMap, ← yonedaEquiv_symm_comp, uncurry_natural_left, ofFunctorNerve, uncurry_curry]

/-- Both ways around give the identity of the nerve of functors. -/
theorem ofFunctorNerve_toFunctorNerve : ofFunctorNerve A D ≫ toFunctorNerve A D = 𝟙 _ := by
  ext d y
  change Functor.curry.obj (functorOfMap (splitMap A d.unop.len ≫
    simplexMap ((ofFunctorNerve A D).app _ y))) = y
  rw [simplexMap_ofFunctorNerve, splitMap_evalNerve, functorOfMap_mapOfFunctor]
  exact Functor.curry_obj_uncurry_obj y

/-- Both ways around give the identity of the maps between nerves. -/
theorem toFunctorNerve_ofFunctorNerve : toFunctorNerve A D ≫ ofFunctorNerve A D = 𝟙 _ := by
  ext d σ
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  change simplexMap ((ofFunctorNerve A D).app _ ((toFunctorNerve A D).app d σ)) =
    simplexMap (m := d.unop.len) σ
  rw [simplexMap_ofFunctorNerve]
  refine Eq.trans ?_ (Category.id_comp _)
  rw [← joinMap_splitMap, Category.assoc]
  refine Eq.trans ?_ (congrArg (joinMap A d.unop.len ≫ ·)
    (mapOfFunctor_functorOfMap (splitMap A d.unop.len ≫ simplexMap (m := d.unop.len) σ)))
  refine Eq.trans ?_ (congrArg (fun F => joinMap A d.unop.len ≫ mapOfFunctor F)
    (Functor.uncurry_obj_curry_obj _))
  refine Eq.trans ?_ (congrArg (joinMap A d.unop.len ≫ ·)
    (splitMap_evalNerve ((toFunctorNerve A D).app d σ)))
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (joinMap_splitMap A d.unop.len)).trans (Category.id_comp _))).symm

end FunctorNerve

end InfinityCat

end
