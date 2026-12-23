/-
One-member families in the operadic nerve of a topological category and of its simplicial operad.
-/
import Canon.CategoryTheory.Enriched.Singular
import Canon.Lemmas.Links2.OperadicNerve.Coloured
import Canon.Lemmas.Links2.OperadicNerve.Comparison
import Canon.Lemmas.Links2.OperadicNerve.FibreOne

/-!
# The coherent nerve of a topological category in the two operadic nerves

Let `C` be a topological category with underlying sets and maps `U`, in which the underlying maps of
the morphisms are injective.  Its simplicial category is the one underlying the simplicial coloured
operad of families of morphisms with disjoint images.  The isomorphism of the operadic nerves is
compatible with the maps from the homotopy coherent nerves of these two simplicial categories.

## Main definitions and results

* `Published2.OperadicNerve.oneMemberFunctor hC hinj`: the simplicial functor from `C` to the
  simplicial category underlying the operad, with `isIso_map_oneMemberFunctor`.
* `Published2.OperadicNerve.map_comp_ofUnderlyingNerve_comp_nerveIso`: the two maps of coherent
  nerves agree.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory InfinityCat
open InfinityCat.OperadicNerve (Fam)
open FurtherNotions.SimplicialOperad (Operators Underlying simplices single singleObj ofUnderlyingNerve)

noncomputable section

namespace Published2.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- A morphism as a family with one member. -/
def oneMember (X Y : C) : C(X ⟶ Y, Embeddings U (fun _ : PUnit => X) Y) where
  toFun f := ⟨fun _ => f, fun _ => hinj f, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _

/-- Simplices of morphisms as simplices of families with one member. -/
def oneMemberMap (X Y : C) : TopCat.toSSet.obj (TopCat.of (X ⟶ Y)) ⟶
    TopCat.toSSet.obj (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) :=
  TopCat.toSSet.map (TopCat.ofHom (oneMember hinj X Y))

/-- The composites of the morphisms of two simplices are those of the simplex of pairs. -/
theorem comp_μ {X Y Z : C} {d : SimplexCategoryᵒᵖ}
    (p : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)) ⊗ TopCat.toSSet.obj (TopCat.of (Y ⟶ Z))).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    (fun q : (X ⟶ Y) × (Y ⟶ Z) => q.1 ≫ q.2) (TopCat.toSSetObjEquiv _ d
      ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d p) t) =
    TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d p.1 t ≫
      TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d p.2 t :=
  congrArg (fun w => (fun q : (X ⟶ Y) × (Y ⟶ Z) => q.1 ≫ q.2)
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y) ⊗ TopCat.of (Y ⟶ Z)) d (ULift.up w) t))
    (TopCat.toSSet_μ_app_down (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)) d p)

variable (hC) in
/-- The simplicial functor from `C` to the simplicial category underlying the operad of families of
morphisms with disjoint images. -/
def oneMemberFunctor : EnrichedFunctor SSet.{u} (Simplicial hC) (Underlying (operad U hC)) where
  obj X := X
  map X Y := oneMemberMap (C := C) hinj X Y
  map_id X := by
    ext d u
    exact family_ext (U := U) (hC := hC) fun t => rfl
  map_comp X Y Z := by
    ext d p
    refine family_ext (U := U) (hC := hC) fun t => Subtype.ext (funext fun _ => ?_)
    exact comp_μ (C := C) p t

/-- Every simplex of families with one member is one of morphisms. -/
theorem bijective_oneMemberMap_app (X Y : C) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((oneMemberMap (U := U) hinj X Y).app d) := by
  have h (f : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))).obj d)
      (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
      (TopCat.toSSetObjEquiv (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) d
        ((oneMemberMap hinj X Y).app d f) t).1 PUnit.unit =
          TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d f t :=
    rfl
  refine ⟨fun f g hfg => (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective
    (ContinuousMap.ext fun t => (h f t).symm.trans ((congrArg (fun w => (TopCat.toSSetObjEquiv
      (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) d w t).1 PUnit.unit) hfg).trans (h g t))),
    fun w => ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm
      ⟨fun t => (TopCat.toSSetObjEquiv (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) d w t).1
        PUnit.unit, (Embeddings.continuous_member PUnit.unit).comp (TopCat.toSSetObjEquiv
          (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) d w).continuous⟩, ?_⟩⟩
  exact (TopCat.toSSetObjEquiv (TopCat.of (Embeddings U (fun _ : PUnit => X) Y)) d).injective
    (ContinuousMap.ext fun t => rfl)

/-- The simplicial category underlying the operad has the homotopy coherent nerve of `C`. -/
theorem isIso_map_oneMemberFunctor :
    IsIso (CoherentNerve.mapOfEnriched (oneMemberFunctor hC hinj)) := by
  have hmap (X Y : Simplicial hC) d :
      Function.Bijective (((oneMemberFunctor hC hinj).map X Y).app d) :=
    bijective_oneMemberMap_app (C := C) hinj X Y d
  have (d : SimplexCategoryᵒᵖ) :
      IsIso ((CoherentNerve.mapOfEnriched (oneMemberFunctor hC hinj)).app d) :=
    (isIso_iff_bijective _).2 ⟨CoherentNerve.comp_injective (G := oneMemberFunctor hC hinj)
      (fun _ _ h => h) fun X Y d => (hmap X Y d).1, fun S => CoherentNerve.exists_comp_eq
        (fun X Y d => (hmap X Y d).1) S (fun a => S.obj ⟨a⟩) (fun _ => rfl)
        fun _ _ d _ => (hmap _ _ d).2 _⟩
  exact NatIso.isIso_of_isIso_app _

/-- A morphism goes to the morphism of families with this one member. -/
theorem toHom_singleMap {X Y : C} {d : SimplexCategoryᵒᵖ}
    (f : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    toHom (evalAt (U := U) (hC := hC) (FurtherNotions.SimplicialOperad.singleMap
      (O := operad U hC) (X := X) (Y := Y) ((oneMemberMap hinj X Y).app d f)) t) =
        (Fam.single hinj).map (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d f t) := by
  refine Subtype.ext (funext fun (i : Fin 1) => ?_)
  exact component_eq_inr (X := Fam.singleObj U hC X) (Y := Fam.singleObj U hC Y) (i := i) (j := i)
    (p := evalAt (U := U) (hC := hC) (FurtherNotions.SimplicialOperad.singleMap
      (O := operad U hC) (X := X) (Y := Y) ((oneMemberMap hinj X Y).app d f)) t) rfl

/-- Simplicial functors with the same objects and the same maps are equal. -/
theorem enrichedFunctor_mk_congr {A B : Type*} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] {o : A → B}
    {m m' : ∀ X Y : A, EnrichedCategory.Hom (V := SSet.{u}) X Y ⟶ EnrichedCategory.Hom (o X) (o Y)}
    (h : m = m') (h₁ h₂ h₁' h₂') :
    (⟨o, m, h₁, h₂⟩ : EnrichedFunctor SSet.{u} A B) = ⟨o, m', h₁', h₂'⟩ := by
  subst h
  rfl

/-- The simplicial functor of one-member families factors through the category of operators of the
simplicial operad. -/
theorem oneMemberFunctor_comp :
    ((oneMemberFunctor hC hinj).comp SSet (single (operad U hC))).comp SSet (functor U hC) =
      singleFunctor hC hinj := by
  have h : (((oneMemberFunctor hC hinj).comp SSet (single (operad U hC))).comp SSet
      (functor U hC)).map = (singleFunctor hC hinj).map := by
    funext X Y
    ext d f
    refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    exact toHom_singleMap (C := C) hinj f t
  exact enrichedFunctor_mk_congr h _ _ _ _

/-- **The isomorphism of the operadic nerves carries the coherent nerve of the category underlying
the operad to the coherent nerve of `C`.** -/
theorem map_comp_ofUnderlyingNerve_comp_nerveIso :
    letI := EnrichedCategory.ofContinuousComp C hC
    CoherentNerve.mapOfEnriched (oneMemberFunctor hC hinj) ≫ ofUnderlyingNerve (operad U hC) ≫
      (nerveIso U hC).hom = ofCoherentNerve hinj :=
  congrArg CoherentNerve.mapOfEnriched (oneMemberFunctor_comp hinj)

end Published2.OperadicNerve
