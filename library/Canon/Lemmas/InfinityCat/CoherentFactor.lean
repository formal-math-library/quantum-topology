/-
Pulling a simplex of a coherent nerve back along monomorphisms.
-/
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Pulling back a simplex of a coherent nerve along monomorphisms

Given, for every vertex `a` of a simplicial functor `σ` from a simplicial thickening, a map
`hom a : obj a ⟶ σ a` along which simplices of morphisms lift in at most one way, such that
every composite `hom a ≫ σ v` does lift along `hom b`, the lifts form a simplicial functor
with the objects `obj a`.

## Main definitions and results

* `CoherentNerve.FactorData σ` and `CoherentNerve.FactorData.functor`.
* `CoherentNerve.FactorData.eq_functor`: the lifts are unique.
* `CoherentNerve.FactorData.functor_comap`: compatibility with the simplicial operators.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite EnrichedCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- Maps to the values of a simplicial functor along which the values on chains of paths lift in
exactly one way. -/
structure FactorData (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) where
  /-- The objects of the lift. -/
  obj : J → C
  /-- The maps to the values. -/
  hom : ∀ a, obj a ⟶ σ.obj ⟨a⟩
  injective : ∀ (a b : J) (d : SimplexCategoryᵒᵖ),
    Function.Injective fun w : (sHom (obj a) (obj b)).obj d => sComp w (constSimplex (hom b) d)
  exists_factor : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
    ∃ w : (sHom (obj a) (obj b)).obj d,
      sComp w (constSimplex (hom b) d) =
        sComp (constSimplex (hom a) d) ((σ.map ⟨a⟩ ⟨b⟩).app d v)

namespace FactorData

variable {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

/-- The lift of the value at a chain of paths. -/
noncomputable def lift (R : FactorData σ) (a b : J) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) : (sHom (R.obj a) (R.obj b)).obj d :=
  (R.exists_factor a b d v).choose

theorem lift_spec (R : FactorData σ) (a b : J) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) :
    sComp (R.lift a b d v) (constSimplex (R.hom b) d) =
      sComp (constSimplex (R.hom a) d) ((σ.map ⟨a⟩ ⟨b⟩).app d v) :=
  (R.exists_factor a b d v).choose_spec

/-- The coherent diagram of the lifts. -/
noncomputable def diagram (R : FactorData σ) : Diagram R.obj where
  app := R.lift
  app_map a b d d' θ v := by
    refine R.injective a b d' ?_
    have h := congrArg ((sHom _ _).map θ) (R.lift_spec a b d v)
    rw [sComp_map, sComp_map, map_constSimplex, map_constSimplex] at h
    exact (R.lift_spec a b d' _).trans ((congrArg (sComp _)
      (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v)).trans h.symm)
  app_id a d := by
    refine R.injective a a d ?_
    dsimp only
    rw [R.lift_spec, map_app_id, sComp_id, sId_comp]
  app_comp a c b d s t := by
    refine R.injective a b d ?_
    dsimp only
    rw [R.lift_spec, map_app_comp, sComp_assoc (R.lift a c d s) (R.lift c b d t), R.lift_spec,
      ← sComp_assoc (R.lift a c d s), R.lift_spec, sComp_assoc]

/-- The simplicial functor of the lifts. -/
noncomputable def functor (R : FactorData σ) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  R.diagram.toFunctor

/-- A simplicial functor that maps to `σ` by the given maps is the functor of the lifts. -/
theorem eq_functor (R : FactorData σ) (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (hobj : ∀ a, G.obj ⟨a⟩ = R.obj a)
    (h : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
      sComp ((G.map ⟨a⟩ ⟨b⟩).app d v) (constSimplex (eqToHom (hobj b) ≫ R.hom b) d) =
        sComp (constSimplex (eqToHom (hobj a) ≫ R.hom a) d) ((σ.map ⟨a⟩ ⟨b⟩).app d v)) :
    G = R.functor := by
  obtain ⟨obj, hom, h1, h2⟩ := R
  obtain rfl : (fun a => G.obj ⟨a⟩) = obj := funext hobj
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  refine h1 X.as Y.as d (Eq.trans ?_ (FactorData.lift_spec ⟨_, hom, h1, h2⟩ X.as Y.as d v).symm)
  have h' := h X.as Y.as d v
  simp only [eqToHom_refl, Category.id_comp] at h'
  exact h' 

/-- The restriction along a monotone map of linear orders. -/
def comap (R : FactorData σ) {K : Type v} [LinearOrder K] (f : K →o J) :
    FactorData ((SimplicialThickening.functor f).comp SSet σ) where
  obj k := R.obj (f k)
  hom k := R.hom (f k)
  injective a b d := R.injective (f a) (f b) d
  exists_factor a b d v := R.exists_factor (f a) (f b) d (Chains.push f v)

/-- The lifts commute with the simplicial operators of the coherent nerve. -/
theorem functor_comap (R : FactorData σ) {K : Type v} [LinearOrder K] (f : K →o J) :
    (R.comap f).functor = (SimplicialThickening.functor f).comp SSet R.functor :=
  ((R.comap f).eq_functor ((SimplicialThickening.functor f).comp SSet R.functor) (fun _ => rfl)
    fun a b d v => by
      change sComp (R.lift (f a) (f b) d (Chains.push f v))
          (constSimplex (𝟙 _ ≫ R.hom (f b)) d) =
        sComp (constSimplex (𝟙 _ ≫ R.hom (f a)) d)
          ((σ.map ⟨f a⟩ ⟨f b⟩).app d (Chains.push f v))
      rw [Category.id_comp, Category.id_comp]
      exact R.lift_spec (f a) (f b) d (Chains.push f v)).symm

end FactorData

end CoherentNerve
