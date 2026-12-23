import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.FurtherNotions.YonedaRigid.Orbits
import Canon.Lemmas.FurtherNotions.YonedaRigid.TwoSidedMaps

/-!
# Cofree simplicial functors

For an object `y` of a simplicial category and a Kan complex `W`, the maps to `W` from the maps
`x ⟶ y` form a simplicial functor of `x`.  It is cofree: a map `F y ⟶ W` from the value of a
simplicial functor `F` gives a natural map from `F` to it, with the given map as its value at the
identity.

## Main definitions and results

* `FurtherNotions.YonedaRigid.cofree`: the cofree functor.
* `FurtherNotions.YonedaRigid.toCofree`, `FurtherNotions.YonedaRigid.isNatural_toCofree`: the natural map.
* `FurtherNotions.YonedaRigid.toCofree_eval`, `FurtherNotions.YonedaRigid.toCofree_app_vertex`: its values.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open InfinityCat.SpacesProduct (Kan)

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {C : Type (w + 1)} [Category.{w} C] [SimplicialCategory C] (y : C) (W : Kan.{w})

/-- A map `x ⟶ x'` acts on the maps to `W` from the maps to `y`. -/
def cofreeMap {x x' : C} {d : SimplexCategoryᵒᵖ} (p : (sHom x x').obj d) :
    (sHom (sHom (sHom x y) W.obj) (sHom (sHom x' y) W.obj)).obj d :=
  twoSided (C := SSet.{w}) (twoSided p (sId y d)) (sId W.obj d)

/-- The identity simplices are degenerate. -/
theorem map_sId (z : C) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (sHom z z).map θ (sId z d) = sId z d' :=
  (congrArg ((sHom z z).map θ) (constSimplex_id z d).symm).trans
    ((map_constSimplex (𝟙 z) θ).trans (constSimplex_id z d'))

/-- The action commutes with the simplicial operators. -/
theorem cofreeMap_map {x x' : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (p : (sHom x x').obj d) :
    cofreeMap y W ((sHom x x').map θ p) = (sHom _ _).map θ (cofreeMap y W p) := by
  refine Eq.trans ?_ (twoSided_map (C := SSet.{w}) θ _ _)
  refine congrArg₂ (twoSided (C := SSet.{w})) ?_ (map_sId (C := SSet.{w}) W.obj θ).symm
  exact (congrArg (twoSided _) (map_sId y θ).symm).trans (twoSided_map θ _ _)

/-- The identity acts trivially. -/
theorem cofreeMap_id (x : C) (d : SimplexCategoryᵒᵖ) :
    cofreeMap y W (sId x d) = sId (C := SSet.{w}) (sHom (sHom x y) W.obj) d :=
  (congrArg (fun z => twoSided (C := SSet.{w}) z (sId W.obj d)) (twoSided_id x y d)).trans
    (twoSided_id (C := SSet.{w}) _ _ d)

/-- The action of a composite. -/
theorem cofreeMap_comp {x x' x'' : C} {d : SimplexCategoryᵒᵖ} (p : (sHom x x').obj d)
    (q : (sHom x' x'').obj d) : cofreeMap y W (sComp p q) =
      sComp (C := SSet.{w}) (cofreeMap y W p) (cofreeMap y W q) := by
  refine Eq.trans ?_ (twoSided_comp (C := SSet.{w}) _ _ _ _)
  refine congrArg₂ (twoSided (C := SSet.{w})) ?_ (sId_comp (C := SSet.{w}) _).symm
  exact (congrArg (twoSided _) (sId_comp _).symm).trans (twoSided_comp _ _ _ _)

/-- The maps to a Kan complex `W` from the maps `x ⟶ y`, as a simplicial functor of `x`. -/
def cofree : EnrichedFunctor SSet.{w} C Kan.{w} where
  obj x := ⟨sHom (sHom x y) W.obj, by
    have := W.property
    exact inferInstanceAs (KanComplex ((ihom (sHom x y)).obj W.obj))⟩
  map x x' :=
    { app := fun _ => ↾fun p => cofreeMap y W p
      naturality := fun d d' θ => by
        ext p
        exact cofreeMap_map y W θ p }
  map_id x := by
    apply (SSet.unitHomEquiv _).injective
    exact cofreeMap_id y W x _
  map_comp x x' x'' := by
    ext d ⟨p, q⟩
    exact cofreeMap_comp y W p q

section Act

variable (F : EnrichedFunctor SSet.{w} C Kan.{w}) {x x' : C} {c c' : SimplexCategoryᵒᵖ}

/-- A simplex of maps acts on the simplices of the value of a simplicial functor. -/
def act (q : (sHom x x').obj c) (s : (F.obj x).obj.obj c) : (F.obj x').obj.obj c :=
  ((F.map x x').app c q).app c (𝟙 c) s

/-- The value of a simplex of maps on the faces of another simplex. -/
theorem map_app_app (p : (sHom x x').obj c) (θ : c ⟶ c') (s : (F.obj x).obj.obj c') :
    ((F.map x x').app c p).app c' θ s = act F ((sHom x x').map θ p) s := by
  have h := NatTrans.naturality_apply (F.map x x') θ p
  refine Eq.trans ?_ (congrArg (fun z : (sHom (F.obj x) (F.obj x')).obj c' => z.app c' (𝟙 c') s)
    h).symm
  exact congrArg (fun φ => ((F.map x x').app c p).app c' φ s) (Category.comp_id θ).symm

/-- The action commutes with the simplicial operators. -/
theorem map_act (q : (sHom x x').obj c) (s : (F.obj x).obj.obj c) (θ : c ⟶ c') :
    (F.obj x').obj.map θ (act F q s) = act F ((sHom x x').map θ q) ((F.obj x).obj.map θ s) := by
  have h := ConcreteCategory.congr_hom (((F.map x x').app c q).naturality θ (𝟙 c)) s
  refine h.symm.trans (Eq.trans ?_ (map_app_app F q θ _))
  exact congrArg (fun φ => ((F.map x x').app c q).app c' φ _) (Category.id_comp θ)

/-- The action of a composite. -/
theorem act_sComp {x'' : C} (p : (sHom x x').obj c) (q : (sHom x' x'').obj c)
    (s : (F.obj x).obj.obj c) : act F (sComp p q) s = act F q (act F p s) :=
  congrArg (fun z : (sHom (F.obj x) (F.obj x'')).obj c => z.app c (𝟙 c) s) (map_app_sComp F p q)

/-- The identity acts trivially. -/
theorem act_sId (s : (F.obj x).obj.obj c) : act F (sId x c) s = s :=
  congrArg (fun φ => (φ.app c PUnit.unit).app c (𝟙 c) s) (F.map_id x)

variable {y W} (z : F.obj y ⟶ W)

/-- A simplex of the value at `x` gives a family of maps from the maps `x ⟶ y` to `W`. -/
def toCofreeSimplex (s : (F.obj x).obj.obj c) : (sHom (sHom x y) W.obj).obj c where
  app e θ := ↾fun q => z.hom.app e (act F q ((F.obj x).obj.map θ s))
  naturality {e e'} φ θ := by
    ext q
    refine Eq.trans (congrArg (fun t => z.hom.app e' (act F ((sHom x y).map φ q) t))
      ((F.obj x).obj.map_comp_apply θ φ s)) ?_
    exact (congrArg (z.hom.app e') (map_act F q _ φ).symm).trans
      (NatTrans.naturality_apply z.hom φ _)

/-- The map from the value at `x` to the maps from the maps `x ⟶ y` to `W`, for a map from the
value at `y` to `W`. -/
def toCofree (x : C) : F.obj x ⟶ (cofree y W).obj x :=
  ObjectProperty.homMk
    { app := fun c => ↾fun s => toCofreeSimplex F z s
      naturality := fun c c' θ => by
        ext s
        refine Functor.functorHom_ext fun e φ => ?_
        ext q
        exact congrArg (fun t => z.hom.app e (act F q t))
          ((F.obj x).obj.map_comp_apply θ φ s).symm }

/-- The maps to the cofree functor are natural. -/
theorem isNatural_toCofree : IsNatural (F₀ := F) (F₁ := cofree y W) (toCofree F z) := by
  intro x x' d p
  refine Functor.functorHom_ext fun c θ => ?_
  ext s
  refine Functor.functorHom_ext fun e φ => ?_
  ext q
  change z.hom.app e (act F (sComp ((sHom x x').map (θ ≫ φ) p)
      (sComp q ((sHom y y).map (θ ≫ φ) (sId y d)))) ((F.obj x).obj.map φ s)) =
    z.hom.app e (act F q ((F.obj x').obj.map φ (((F.map x x').app d p).app c θ s)))
  rw [map_sId, sComp_id, act_sComp, map_app_app, map_act, ← (sHom x x').map_comp_apply]

/-- The value at the identity. -/
theorem toCofree_eval :
    (toCofree F z y).hom ≫ evalVertex (sId y (op ⦋0⦌)) W.obj = z.hom := by
  ext c s
  refine Eq.trans (congrArg (fun q => z.hom.app c (act F q ((F.obj y).obj.map (𝟙 c) s)))
    (map_sId y _)) ?_
  rw [act_sId, CategoryTheory.Functor.map_id_apply]
  rfl

/-- The value at a point is the action on the point. -/
theorem toCofree_app_vertex (x : C) (η : (F.obj x).obj _⦋0⦌) :
    (toCofree F z x).hom.app _ η = InfinityCat.MapEdge.mapVertex (orbit F η y ≫ z.hom) := by
  refine Functor.functorHom_ext fun c θ => ?_
  ext q
  exact congrArg (fun φ => z.hom.app c (act F q ((F.obj x).obj.map φ η)))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end Act

end FurtherNotions.YonedaRigid
