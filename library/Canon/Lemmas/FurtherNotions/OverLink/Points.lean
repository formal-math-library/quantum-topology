/-
The functor from framed manifolds to spaces.
-/
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.InfinityCat.SpacesProduct

/-!
# The spaces of points of framed manifolds

Sending a framed manifold to its space of points and a framed embedding to its map of points is a
functor from the infinity-category of framed manifolds to that of spaces.

## Main definitions

* `FurtherNotions.OverLink.singular X`: the singular complex of a space.
* `FurtherNotions.OverLink.familyMap`: a continuous family of maps as a map to a mapping space.
* `FurtherNotions.OverLink.pointsFunctor A`: the points of the pieces, for a class `A` of embeddings.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory Opposite Topology MonoidalCategory
open CartesianMonoidalCategory FactorizationHomology InfinityCat InfinityCat.SpacesProduct

noncomputable section

namespace FurtherNotions.OverLink

/-- The singular complex of a topological space, a Kan complex. -/
def singular (X : Type) [TopologicalSpace X] : Kan.{0} :=
  ⟨TopCat.toSSet.obj (TopCat.of X), inferInstance⟩

variable {X Y P Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {d e : SimplexCategoryᵒᵖ}

/-- The continuous map of a singular simplex. -/
def simplexFun (s : (TopCat.toSSet.obj (TopCat.of X)).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) d s

/-- A singular simplex is determined by its continuous map. -/
theorem simplexFun_injective :
    Function.Injective (simplexFun : (TopCat.toSSet.obj (TopCat.of X)).obj d → _) :=
  (TopCat.toSSetObjEquiv (TopCat.of X) d).injective

/-- The singular simplex of values of a continuous family of maps `a` at a simplex of parameters and
a simplex of points. -/
def act (a : C(X × P, Q)) (x : (TopCat.toSSet.obj (TopCat.of X)).obj d)
    (s : (TopCat.toSSet.obj (TopCat.of P)).obj d) : (TopCat.toSSet.obj (TopCat.of Q)).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of Q) d).symm (a.comp ((simplexFun x).prodMk (simplexFun s)))

/-- The simplex of values of a family of maps is compatible with faces and degeneracies. -/
theorem map_act (a : C(X × P, Q)) (f : d ⟶ e) (x : (TopCat.toSSet.obj (TopCat.of X)).obj d)
    (s : (TopCat.toSSet.obj (TopCat.of P)).obj d) :
    (TopCat.toSSet.obj (TopCat.of Q)).map f (act a x s) =
      act a ((TopCat.toSSet.obj (TopCat.of X)).map f x)
        ((TopCat.toSSet.obj (TopCat.of P)).map f s) :=
  rfl

/-- The simplex of maps of singular complexes of a simplex of a continuous family of maps. -/
def familySimplex (a : C(X × P, Q)) (x : (TopCat.toSSet.obj (TopCat.of X)).obj d) :
    (sHom (singular P) (singular Q)).obj d where
  app _ f := ↾fun s => act a ((TopCat.toSSet.obj (TopCat.of X)).map f x) s
  naturality φ f := by
    ext s
    change d ⟶ _ at f
    change (TopCat.toSSet.obj (TopCat.of P)).obj _ at s
    change act a ((TopCat.toSSet.obj (TopCat.of X)).map (f ≫ φ) x)
      ((TopCat.toSSet.obj (TopCat.of P)).map φ s) = (TopCat.toSSet.obj (TopCat.of Q)).map φ
        (act a ((TopCat.toSSet.obj (TopCat.of X)).map f x) s)
    rw [map_act, Functor.map_comp_apply]

/-- A continuous family of maps from `P` to `Q` as a map from the singular complex of the
parameters to the mapping space of the singular complexes. -/
def familyMap (a : C(X × P, Q)) :
    TopCat.toSSet.obj (TopCat.of X) ⟶ sHom (singular P) (singular Q) where
  app _ := ↾fun x => familySimplex a x
  naturality d e f := by
    ext x
    refine Functor.functorHom_ext fun e' g => ?_
    ext s
    change (TopCat.toSSet.obj (TopCat.of P)).obj _ at s
    change act a ((TopCat.toSSet.obj (TopCat.of X)).map g
      ((TopCat.toSSet.obj (TopCat.of X)).map f x)) s =
        act a ((TopCat.toSSet.obj (TopCat.of X)).map (f ≫ g) x) s
    rw [Functor.map_comp_apply]

/-- The function of a pair of singular simplices is the pair of their functions. -/
theorem simplexFun_μ (x : (TopCat.toSSet.obj (TopCat.of X)).obj d)
    (y : (TopCat.toSSet.obj (TopCat.of Y)).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexFun (X := X × Y) ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of X) (TopCat.of Y)).app d
      (x, y)) t = (simplexFun x t, simplexFun y t) := by
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of X) (TopCat.of Y)).app d (x, y) with hw
  have h1 : (TopCat.toSSet.map (fst (TopCat.of X) (TopCat.of Y))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of X) (TopCat.of Y))
  have h2 : (TopCat.toSSet.map (snd (TopCat.of X) (TopCat.of Y))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of X) (TopCat.of Y))
  rw [← h1, ← h2]
  rfl

variable {n : ℕ} (A : EmbClass n)

/-- The embedding at a point of a simplex of embeddings followed by another. -/
theorem simplexFun_eComp (a b c : EmbClass.Obj.{w} A) (x : (sHom a b).obj d) (y : (sHom b c).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexFun (X := a ⟶ c) ((eComp SSet a b c).app d (x, y)) t =
      simplexFun (X := a ⟶ b) x t ≫ simplexFun (X := b ⟶ c) y t := by
  have h := simplexFun_μ (X := a ⟶ b) (Y := b ⟶ c) x y t
  exact congrArg (fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2) h

/-- The values of the embeddings of a class at the points of a piece. -/
def evaluation (a b : EmbClass.Obj.{w} A) : C((a ⟶ b) × a.down.1.pts, b.down.1.pts) :=
  ⟨fun p => p.1.1.map p.2, ContinuousEval.continuous_eval.comp
    (((Emb1.continuous_map _ _).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)⟩

/-- The map of singular complexes of a continuous map. -/
def singularMap (f : C(P, Q)) : singular P ⟶ singular Q :=
  ObjectProperty.homMk (TopCat.toSSet.map (TopCat.ofHom f))

/-- The simplicial functor that sends a piece to the singular complex of its points. -/
def pointsFunctor : EnrichedFunctor SSet.{0} (EmbClass.Obj.{w} A) Kan.{0} where
  obj a := singular a.down.1.pts
  map a b := familyMap (evaluation A a b)
  map_id a := by
    ext d u
    refine Functor.functorHom_ext fun e g => ?_
    rfl
  map_comp a b c := by
    ext d u
    refine Functor.functorHom_ext fun e g => ?_
    ext s
    refine simplexFun_injective (ContinuousMap.ext fun t => ?_)
    obtain ⟨x, y⟩ := u
    exact congrArg (fun f : a ⟶ c => f.1.map (simplexFun s t))
      (simplexFun_eComp A a b c x y (stdSimplex.map g.unop t))

variable {A}

/-- The morphism of the enriched category of a framed embedding is the vertex of the embedding. -/
theorem homEquiv'_eq {a b : EmbClass.Obj.{w} A} (f : a ⟶ b) :
    homEquiv' a b f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

/-- The functor of points sends an embedding to its map of points. -/
theorem underlying_pointsFunctor_map {a b : EmbClass.Obj.{w} A} (f : a ⟶ b) :
    (CoherentNerve.underlying (pointsFunctor A)).map f = singularMap f.1.map := by
  rw [CoherentNerve.underlying_map, homEquiv'_eq]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  refine Functor.functorHom_ext fun m g => ?_
  ext s
  refine simplexFun_injective (ContinuousMap.ext fun t => ?_)
  rfl

end FurtherNotions.OverLink
