import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.SSet.SpacesNerve.Components
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Connected components on the infinity-category of spaces

The set of connected components is a functor on Kan complexes that takes the same value on
homotopic maps, so it gives a map from the infinity-category of spaces to the nerve of the
category of sets.  The map to the constant simplicial set of components is natural for all
simplices of the mapping objects, so it gives a homotopy from the identity of spaces to components
followed by the discrete embedding.

## Main definitions and results

* `InfinityCat.componentsMap`, `InfinityCat.discreteMap`: the two maps.
* `InfinityCat.componentsTransformation`, with its two ends and its edge at a space.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
  DerivedGeometry

noncomputable section

namespace InfinityCat

/-- The category of Kan complexes, whose coherent nerve is the infinity-category of spaces. -/
abbrev Kan : Type (u + 1) := ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y

/-- The set of connected components of a Kan complex. -/
def componentsFunctor : Kan.{u} ⥤ Type u :=
  ObjectProperty.ι _ ⋙ SSet.π₀Functor

/-- The components of an image under the first vertex of a simplex of a mapping object. -/
theorem image_eq_mapπ₀ {X Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋0⦌) :
    NerveComponents.image (homEquiv' X Y f) a = π₀.mk (f.app _ a) := by
  refine Eq.trans ?_ (NerveComponents.comp_vertex _)
  change NerveComponents.comp Y (f.app (op ⦋0⦌) (X.map _ a)) = _
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]

/-- The set of components takes one value on the two ends of an edge of a mapping object. -/
theorem isConstantOnEdges_componentsFunctor : IsConstantOnEdges componentsFunctor.{u} := by
  intro X Y e
  have key : ∀ v : (sHom X Y) _⦋0⦌, ∀ a,
      π₀.mk (((homEquiv' X Y).symm v).hom.app (op ⦋0⦌) a) =
        NerveComponents.image (A := X.obj) (Y := Y.obj) v a := fun v a => by
    refine (image_eq_mapπ₀ _ a).symm.trans (congrArg (fun s => NerveComponents.image s a) ?_)
    exact (homEquiv' X Y).apply_symm_apply v
  ext c
  induction c using π₀.rec with
  | mk a =>
    change π₀.mk (((homEquiv' X Y).symm _).hom.app (op ⦋0⦌) a) =
      π₀.mk (((homEquiv' X Y).symm _).hom.app (op ⦋0⦌) a)
    rw [key, key]
    exact (NerveComponents.image_map _ _ a).trans (NerveComponents.image_map _ _ a).symm

/-- The map from the infinity-category of spaces to sets that takes connected components. -/
def componentsMap : SSet.infinityCategoryOfSpaces.{u} ⟶ (nerve (Type u) : SSet.{u + 1}) where
  app d := ↾fun S => toNerveApp isConstantOnEdges_componentsFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact toNerveApp_naturality isConstantOnEdges_componentsFunctor g.unop S

/-- The discrete embedding of sets in spaces. -/
def discreteMap : (nerve (Type u) : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  nerveMap discreteKanComplex ≫ ofNerve Kan.{u}

/-- The components of the discrete space of a set are given by the composite functor. -/
theorem discreteMap_comp_componentsMap :
    discreteMap.{u} ≫ componentsMap = nerveMap (discreteKanComplex ⋙ componentsFunctor) := by
  ext d x
  exact toNerveApp_ofOrderFunctor _ _ _

/-- The components of a constant simplicial set are its points. -/
def componentsConstantIso : discreteKanComplex.{u} ⋙ componentsFunctor ≅ 𝟭 (Type u) :=
  NatIso.ofComponents
    (fun T => Equiv.toIso
      { toFun := π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj T) (fun t => (t : T))
          fun a b ε => ε.src_eq.symm.trans ε.tgt_eq
        invFun := fun t => π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj T) t
        left_inv := fun c => by
          induction c using π₀.rec with
          | mk a => rfl
        right_inv := fun t => rfl })
    (fun f => by
      ext c
      induction c using π₀.rec with
      | mk a => rfl)

/-- The map of a space to the constant space of its components. -/
def componentsUnit (X : Kan.{u}) : X ⟶ discreteKanComplex.obj (componentsFunctor.obj X) :=
  ObjectProperty.homMk
    { app := fun n => ↾fun σ => (NerveComponents.comp X.obj σ :
        (componentsFunctor.obj X : Type u))
      naturality := fun n m φ => by
        ext σ
        exact NerveComponents.comp_map φ σ }

/-- The map of components of the first vertex of a simplex of a mapping object. -/
def vertexComponents {X Y : Kan.{u}} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) :
    componentsFunctor.obj X ⟶ componentsFunctor.obj Y :=
  componentsFunctor.map
    ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s))

/-- The first vertex of a simplex of a mapping object acts on components by the image. -/
theorem vertexComponents_mk {X Y : Kan.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) (a : X.obj _⦋0⦌) :
    (vertexComponents x) (π₀.mk a) = NerveComponents.image (A := X.obj) (Y := Y.obj) x a := by
  refine Eq.trans ((image_eq_mapπ₀ _ a).symm.trans (congrArg (fun s =>
    NerveComponents.image (A := X.obj) (Y := Y.obj) s a) ((homEquiv' X Y).apply_symm_apply _))) ?_
  exact NerveComponents.image_map _ _ a

/-- The map of components is kept by the simplicial operators. -/
theorem vertexComponents_map {X Y : Kan.{u}} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (sHom X Y).obj d) : vertexComponents ((sHom X Y).map θ s) = vertexComponents s := by
  ext c
  induction c using π₀.rec with
  | mk a =>
    exact (vertexComponents_mk _ a).trans ((NerveComponents.image_map θ s a).trans
      (vertexComponents_mk s a).symm)

/-- The map of components of a composite. -/
theorem vertexComponents_sComp {X Y Z : Kan.{u}} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    vertexComponents (sComp x y) = vertexComponents x ≫ vertexComponents y := by
  unfold vertexComponents
  rw [sComp_map, ← Functor.map_comp]
  refine congrArg componentsFunctor.map ((homEquiv' X Z).symm_apply_eq.2 ?_)
  rw [homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The map of components of an identity simplex. -/
theorem vertexComponents_sId (X : Kan.{u}) (d : SimplexCategoryᵒᵖ) :
    vertexComponents (sId X d) = 𝟙 (componentsFunctor.obj X) := by
  unfold vertexComponents
  rw [← constSimplex_id, map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply,
    CategoryTheory.Functor.map_id]

/-- Components followed by the discrete embedding, as a functor on simplicial categories. -/
def discreteComponents : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
  obj X := discreteKanComplex.obj (componentsFunctor.obj X)
  map X Y :=
    { app := fun d => ↾fun s => constSimplex
        (discreteKanComplex.map (vertexComponents s)) d
      naturality := fun d d' θ => by
        ext s
        change constSimplex (discreteKanComplex.map (vertexComponents ((sHom X Y).map θ s))) d' =
          (sHom _ _).map θ (constSimplex (discreteKanComplex.map (vertexComponents s)) d)
        rw [map_constSimplex, vertexComponents_map] }
  map_id X := by
    ext d ⟨⟩
    change constSimplex (discreteKanComplex.map (vertexComponents (sId X d))) d = sId _ d
    rw [vertexComponents_sId, CategoryTheory.Functor.map_id, constSimplex_id]
  map_comp X Y Z := by
    ext d ⟨x, y⟩
    change constSimplex (discreteKanComplex.map (vertexComponents (sComp x y))) d =
      sComp (constSimplex (discreteKanComplex.map (vertexComponents x)) d)
        (constSimplex (discreteKanComplex.map (vertexComponents y)) d)
    rw [vertexComponents_sComp, Functor.map_comp]
    exact (sHomComp_constSimplex _ _ d).symm

/-- The map to the constant space of components commutes with all simplices of mapping objects. -/
theorem isNatural_componentsUnit :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := discreteComponents.{u})
      componentsUnit := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext a
  change (vertexComponents x) (NerveComponents.comp X.obj a) =
    NerveComponents.comp Y.obj (x.app e f a)
  rw [NerveComponents.comp_app (A := X.obj) (Y := Y.obj) x f a
      (SimplexCategory.const ⦋0⦌ e.unop 0).op, ← vertexComponents_mk]
  refine congrArg _ ?_
  rw [← NerveComponents.comp_vertex]
  exact (NerveComponents.comp_map _ a).symm

/-- Composing with the identity simplicial functor changes no simplex of the coherent nerve. -/
theorem mapOfEnriched_id {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] :
    mapOfEnriched (EnrichedFunctor.id SSet.{u} C) = 𝟙 (SimplicialNerve C) := by
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- All paths between two indices of a simplex give the same map of components. -/
theorem components_map_app_vertex {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) Kan.{u}) {i j : J} (hij : i ≤ j)
    (s : (Chains i j).obj (op ⦋0⦌)) :
    componentsFunctor.map ((homEquiv' _ _).symm ((S.map ⟨i⟩ ⟨j⟩).app _ s)) =
      componentsFunctor.map ((CoherentNerve.underlying S).map (edgePath i j hij)) := by
  have h : edgePath i j hij ⟶ s.obj 0 := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    rcases ht with rfl | rfl
    · exact (s.obj 0).left
    · exact (s.obj 0).right
  have key := map_underlying_eq_of_hom isConstantOnEdges_componentsFunctor S h
  rw [Functor.comp_map, Functor.comp_map, CoherentNerve.underlying_map (S := S) (s.obj 0)] at key
  rw [key]
  congr 3
  exact Chains.vertex_eq_homEquiv' s

/-- Components followed by the discrete embedding is the map of a simplicial functor. -/
theorem mapOfEnriched_discreteComponents :
    mapOfEnriched discreteComponents.{u} = componentsMap ≫ discreteMap := by
  ext d S
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      Kan.{u} := S
  let x : ULift.{u} (Fin (d.unop.len + 1)) ⥤ Kan.{u} :=
    down.{u} _ ⋙ toNerveApp isConstantOnEdges_componentsFunctor d.unop.len S' ⋙ discreteKanComplex
  change S'.comp SSet discreteComponents = ofOrderFunctor x
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine congrArg (fun p => (⟨x.obj i.as, x.obj j.as, p⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj e)) ?_
  change constSimplex (discreteKanComplex.map (vertexComponents ((S'.map i j).app e s))) e =
    (constMap x i j).app e s
  rw [constMap_app x i j (Chains.le_of_chain (show (Chains i.as j.as).obj e from s))]
  refine congrArg (fun f => constSimplex (discreteKanComplex.map f) e) ?_
  refine Eq.trans ?_ (components_map_app_vertex S'
    (Chains.le_of_chain (show (Chains i.as j.as).obj e from s))
    (show (Chains i.as j.as).obj (op ⦋0⦌) from
      (i ⟶[SSet] j).map (SimplexCategory.const ⦋0⦌ e.unop 0).op s))
  exact congrArg (fun v => componentsFunctor.map ((homEquiv' _ _).symm v))
    (NatTrans.naturality_apply (S'.map i j) (SimplexCategory.const ⦋0⦌ e.unop 0).op s).symm

/-- The homotopy from the identity of spaces to components followed by the discrete embedding. -/
def componentsTransformation :
    (SimplicialNerve Kan.{u} : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve Kan.{u} :=
  transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := discreteComponents.{u})
    componentsUnit isNatural_componentsUnit

/-- The homotopy starts at the identity. -/
theorem ι₀_componentsTransformation : ι₀ ≫ componentsTransformation.{u} = 𝟙 _ :=
  (ι₀_comp_transformation _ _).trans mapOfEnriched_id

/-- The homotopy ends at components followed by the discrete embedding. -/
theorem ι₁_componentsTransformation :
    ι₁ ≫ componentsTransformation.{u} = componentsMap ≫ discreteMap :=
  (ι₁_comp_transformation _ _).trans mapOfEnriched_discreteComponents

end InfinityCat

end
