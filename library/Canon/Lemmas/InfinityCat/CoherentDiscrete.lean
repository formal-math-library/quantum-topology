/-
The coherent nerve of a simplicial category with discrete mapping objects.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Canon.InfinityCat.CoherentNerve

/-!
# The discrete case of the coherent nerve

A simplex of the coherent nerve of a simplicial category `C` between whose vertices all
simplices of the mapping objects are constant is the simplex of a chain of composable maps of
`C`: it comes from the nerve of the category underlying `C`.  So for a simplicial category with
discrete mapping objects, the comparison map from the nerve to the coherent nerve is bijective
on simplices of every dimension.  The singular simplices of a discrete space are constant.

* `CoherentNerve.eq_ofOrderFunctor_of_discrete`,
  `CoherentNerve.exists_ofNerve_app_eq_of_discrete`: a simplex with discrete mapping objects
  between its vertices comes from the nerve.
* `CoherentNerve.ofNerve_app_bijective_of_discrete`: the comparison map is bijective in the
  discrete case.
* `TopCat.toSSet_simplex_eq_const`: a singular simplex of a discrete space is constant.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- The map to a path of a simplicial thickening from the path with the same ends that has no
intermediate vertex. -/
def edgePathHom {i j : SimplicialThickening J} (p : i ⟶ j) :
    edgePath i.as j.as (SimplicialThickening.Path.le p) ⟶ p := by
  refine ⟨⟨⟨?_⟩⟩⟩
  intro t ht
  rcases ht with rfl | rfl
  · exact p.left
  · exact p.right

/-- The ends of a constant edge of a mapping object are equal. -/
theorem δ_one_eq_δ_zero_of_eq_constSimplex {P Q : C} {e : (sHom P Q) _⦋1⦌} {f : P ⟶ Q}
    (he : e = constSimplex f (op ⦋1⦌)) : (sHom P Q).δ 1 e = (sHom P Q).δ 0 e := by
  subst he
  exact (map_constSimplex f _).trans (map_constSimplex f _).symm

variable (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
  (hd : ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ)
    (s : (sHom (S.obj i) (S.obj j)).obj d), ∃ f : S.obj i ⟶ S.obj j, s = constSimplex f d)

include hd in
/-- When the mapping objects between the values of a simplicial functor `S` from a simplicial
thickening have only constant simplices, the functor underlying `S` takes the same value at
all paths with the same ends. -/
theorem underlying_map_eq_edgePath_of_discrete {i j : SimplicialThickening J} (p : i ⟶ j) :
    (underlying S).map p =
      (underlying S).map (edgePath i.as j.as (SimplicialThickening.Path.le p)) := by
  obtain ⟨e, h1, h0⟩ := exists_edge_of_hom S (edgePathHom p)
  obtain ⟨f, hf⟩ := hd i j _ e
  rw [← h1, ← h0, δ_one_eq_δ_zero_of_eq_constSimplex hf]

include hd in
/-- The chain of maps of `C` along a simplicial functor `S` from a simplicial thickening whose
mapping objects between the values of `S` have only constant simplices: the map `i ≤ j` goes
to the value of `S` at the path from `i` to `j` without intermediate vertex. -/
noncomputable def chainOfDiscrete : J ⥤ C where
  obj i := S.obj ⟨i⟩
  map {i j} f := (underlying S).map (edgePath i j (leOfHom f))
  map_id i := by
    rw [edgePath_self]
    exact (underlying S).map_id _
  map_comp {i j k} f g :=
    (underlying_map_eq_edgePath_of_discrete S hd
      (edgePath i j (leOfHom f) ≫ edgePath j k (leOfHom g))).symm.trans
        ((underlying S).map_comp _ _)

include hd in
/-- A simplicial functor from a simplicial thickening, between whose values the mapping objects
have only constant simplices, is the simplicial functor of a chain of maps of `C`. -/
theorem eq_ofOrderFunctor_of_discrete : S = ofOrderFunctor (chainOfDiscrete S hd) := by
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => ?_)
  refine (Category.comp_id _).trans ?_
  ext d σ
  obtain ⟨f, hf⟩ := hd i j d ((S.map i j).app d σ)
  have hle : i.as ≤ j.as := SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0)
  have h0 : (sHom (S.obj i) (S.obj j)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op
        ((S.map i j).app d σ) =
      (S.map i j).app _ (homEquiv' i j ((σ : ComposableArrows _ _).obj 0)) :=
    (NatTrans.naturality_apply (S.map i j) (SimplexCategory.const ⦋0⦌ d.unop 0).op σ).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h1 : homEquiv' _ _ f =
      (S.map i j).app _ (homEquiv' i j ((σ : ComposableArrows _ _).obj 0)) := by
    rw [← h0, hf, map_constSimplex, constSimplex_zero]
  have h2 : f = (underlying S).map ((σ : ComposableArrows _ _).obj 0) := by
    rw [underlying_map, ← h1, Equiv.symm_apply_apply]
  have h3 : f = (chainOfDiscrete S hd).map (homOfLE hle) :=
    h2.trans (underlying_map_eq_edgePath_of_discrete S hd _)
  exact hf.trans ((congrArg (fun g => constSimplex g d) h3).trans
    (constMap_app (chainOfDiscrete S hd) i j hle d σ).symm)

end CoherentNerve

/-- A singular simplex of a discrete space is constant: it is the degenerate simplex at a
point. -/
theorem TopCat.toSSet_simplex_eq_const (X : TopCat.{v}) [DiscreteTopology X]
    (d : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj X).obj d) :
    ∃ x : X, s = (TopCat.toSSet.obj X).map (d.unop.const ⦋0⦌ 0).op
      (TopCat.toSSetObj₀Equiv.symm x) := by
  have hp : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  refine ⟨X.toSSetObjEquiv d s (stdSimplex.vertex 0), (X.toSSetObjEquiv d).injective ?_⟩
  ext z
  exact hp.constant (X.toSSetObjEquiv d s).continuous

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The discrete case, for one simplex: a simplex of the coherent nerve of `C` between whose
vertices the mapping objects have only constant simplices comes from the nerve of the category
underlying `C`; it is the simplex of a chain of composable maps. -/
theorem exists_ofNerve_app_eq_of_discrete (d : SimplexCategoryᵒᵖ)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C)
    (hd : ∀ (i j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1))))
      (d' : SimplexCategoryᵒᵖ) (s : (sHom (S.obj i) (S.obj j)).obj d'),
        ∃ f : S.obj i ⟶ S.obj j, s = constSimplex f d') :
    ∃ x : (nerve C).obj d, (ofNerve C).app d x = S := by
  refine ⟨up.{v} d.unop.len ⋙ chainOfDiscrete S hd, ?_⟩
  have h : down.{v} d.unop.len ⋙ up.{v} d.unop.len ⋙ chainOfDiscrete S hd =
      chainOfDiscrete S hd :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
      heq_of_eq (congrArg (chainOfDiscrete S hd).map (Subsingleton.elim _ _))
  exact (congrArg ofOrderFunctor h).trans (eq_ofOrderFunctor_of_discrete S hd).symm

variable (C) in
/-- The discrete case: for a simplicial category all of whose mapping objects have only
constant simplices, the comparison map from the nerve of the underlying category to the
coherent nerve is bijective on simplices of every dimension. -/
theorem ofNerve_app_bijective_of_discrete
    (hd : ∀ (P Q : C) (d : SimplexCategoryᵒᵖ) (s : (sHom P Q).obj d),
      ∃ f : P ⟶ Q, s = constSimplex f d) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((ofNerve C).app d) :=
  ⟨ofNerve_app_injective C d, fun S =>
    exists_ofNerve_app_eq_of_discrete d S fun i j => hd (S.obj i) (S.obj j)⟩

end CoherentNerve
