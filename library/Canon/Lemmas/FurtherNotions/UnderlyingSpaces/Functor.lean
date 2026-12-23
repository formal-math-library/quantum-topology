import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.FurtherNotions.CoverBar
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Spaces
import Canon.Lemmas.FurtherNotions.OneMember
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalenceRealisation
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal
import Canon.Lemmas.Topology.Conical.Exhaustive
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace
import Canon.Lemmas.Topology.Conical.MemberEdge
import Canon.Topology.Stratified.Conical.Families
import Mathlib.Topology.ContinuousMap.Sigma

/-!
# The functor from manifolds with structures to spaces

A family of open embeddings of singular manifolds is one of continuous maps, so it acts on singular
simplices. The functor that sends a manifold with a structure on its basics to its space, with
values in spaces under disjoint union, is symmetric monoidal. On families with one member it depends
on the space of the manifold only, and it sends the two-sided bar construction of a cover of a space
by two open parts to a colimit.

## Main definitions and results

* `FurtherNotions.UnderlyingSpaces.ofFamily g`: the simplex of maps that a family `g` of maps gives.
* `FurtherNotions.UnderlyingSpaces.ofSnglr`: the functor from singular manifolds to spaces.
* `FurtherNotions.UnderlyingSpaces.ofFam`: the functor on finite families.
* `FurtherNotions.UnderlyingSpaces.ofMfld B P`: the functor on manifolds with structures.
* `FurtherNotions.UnderlyingSpaces.isSymMonFunctor_ofMfld`
* `FurtherNotions.UnderlyingSpaces.nerveMap_single_comp_ofTensorNerve`
* `FurtherNotions.UnderlyingSpaces.isColimitCocone_singleSpace`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

/-! ### Families of continuous maps act on singular simplices -/

namespace FurtherNotions.UnderlyingSpaces

open CoherentNerve InfinityCat

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {d d' : SimplexCategoryᵒᵖ}

/-- The singular simplicial set of a space. -/
abbrev singular (X : Type) [TopologicalSpace X] : Kan.{0} :=
  singularKan.obj (TopCat.of X)

/-- The topological simplex of the dimension of `d`. -/
abbrev Simplex (d : SimplexCategoryᵒᵖ) : Type :=
  stdSimplex ℝ (Fin (d.unop.len + 1))

/-- The affine map of topological simplices. -/
def simplexMap (θ : d ⟶ d') : C(Simplex d', Simplex d) :=
  ⟨_, stdSimplex.continuous_map θ.unop⟩

/-- Singular simplices are continuous maps. -/
def simplexEquiv (X : Type) [TopologicalSpace X] (d : SimplexCategoryᵒᵖ) :
    (singular X).obj.obj d ≃ C(Simplex d, X) :=
  TopCat.toSSetObjEquiv _ d

/-- Simplicial operators compose a singular simplex with the affine maps. -/
theorem simplexEquiv_map (θ : d ⟶ d') (s : (singular X).obj.obj d) :
    simplexEquiv X d' ((singular X).obj.map θ s) = (simplexEquiv X d s).comp (simplexMap θ) :=
  rfl

/-- The affine map of a composition is the composition of the affine maps. -/
theorem simplexMap_comp {d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (η : d' ⟶ d'') :
    simplexMap (θ ≫ η) = (simplexMap θ).comp (simplexMap η) :=
  ContinuousMap.ext fun t => (stdSimplex.map_comp_apply η.unop θ.unop t).symm

/-- A family of continuous maps over the topological simplex, as a simplex of maps. -/
def ofFamily (g : C(Simplex d × X, Y)) : (sHom (singular X) (singular Y)).obj d where
  app c f := ↾fun s => (simplexEquiv Y c).symm (g.comp ((simplexMap f).prodMk (simplexEquiv X c s)))
  naturality {c c'} f a := ConcreteCategory.hom_ext _ _ fun s => by
    refine (simplexEquiv Y c').injective ?_
    refine ((simplexEquiv Y c').apply_symm_apply _).trans (Eq.trans ?_
      (congrArg (fun k => k.comp (simplexMap f)) ((simplexEquiv Y c).apply_symm_apply _)).symm)
    exact congrArg (fun k => g.comp (k.prodMk ((simplexEquiv X c s).comp (simplexMap f))))
      (simplexMap_comp a f)

/-- The value of the simplex of maps on a singular simplex. -/
theorem simplexEquiv_ofFamily (g : C(Simplex d × X, Y)) {c : SimplexCategoryᵒᵖ} (f : d ⟶ c)
    (s : (singular X).obj.obj c) :
    simplexEquiv Y c ((ofFamily g).app c f s) =
      g.comp ((simplexMap f).prodMk (simplexEquiv X c s)) :=
  (simplexEquiv Y c).apply_symm_apply _

/-- Simplices of maps are equal if they agree on singular simplices. -/
theorem sHom_ext {x y : (sHom (singular X) (singular Y)).obj d}
    (h : ∀ (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (s : (singular X).obj.obj c),
      simplexEquiv Y c (x.app c f s) = simplexEquiv Y c (y.app c f s)) : x = y :=
  Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun s =>
    (simplexEquiv Y c).injective (h c f s)

/-- The simplicial operators pull families back. -/
theorem map_ofFamily (θ : d ⟶ d') (g : C(Simplex d × X, Y)) :
    (sHom (singular X) (singular Y)).map θ (ofFamily g) =
      ofFamily (g.comp ((simplexMap θ).prodMap (.id X))) := by
  refine sHom_ext fun c f s => (simplexEquiv_ofFamily g (θ ≫ f) s).trans
    (Eq.trans ?_ (simplexEquiv_ofFamily _ f s).symm)
  exact congrArg (fun k => g.comp (k.prodMk (simplexEquiv X c s))) (simplexMap_comp θ f)

/-- Families compose parameter by parameter. -/
theorem ofFamily_comp (g : C(Simplex d × X, Y)) (h : C(Simplex d × Y, Z)) :
    sComp (ofFamily g) (ofFamily h) = ofFamily (h.comp (.prodMk .fst g)) := by
  refine sHom_ext fun c f s => (simplexEquiv_ofFamily h f _).trans
    (Eq.trans ?_ (simplexEquiv_ofFamily _ f s).symm)
  exact congrArg (fun k => h.comp ((simplexMap f).prodMk k)) (simplexEquiv_ofFamily g f s)

/-- The constant family of identities. -/
theorem ofFamily_id : ofFamily (.snd : C(Simplex d × X, X)) = sId (singular X) d :=
  sHom_ext fun _ f s => simplexEquiv_ofFamily _ f s

/-- The map of singular simplicial sets of a continuous map. -/
abbrev singularMap (g : C(X, Y)) : singular X ⟶ singular Y :=
  singularKan.map (TopCat.ofHom g)

/-- A continuous map acts on singular simplices by composition. -/
theorem simplexEquiv_singularMap (g : C(X, Y)) (s : (singular X).obj.obj d) :
    simplexEquiv Y d ((singularMap g).hom.app d s) = g.comp (simplexEquiv X d s) :=
  rfl

/-- The point of the space of maps that a continuous map gives. -/
theorem homEquiv'_singularMap (g : C(X, Y)) :
    homEquiv' _ _ (singularMap g) = ofFamily (d := op ⦋0⦌) (g.comp .snd) := by
  refine sHom_ext fun c f s => Eq.trans ?_ (simplexEquiv_ofFamily _ f s).symm
  rfl

end FurtherNotions.UnderlyingSpaces

/-! ### Singular manifolds and their families -/

namespace FurtherNotions.UnderlyingSpaces

open Topology CoherentNerve InfinityCat

variable {d d' : SimplexCategoryᵒᵖ}

/-- The coordinates of a point of the topological simplex other than the first. -/
def coordinates (d : SimplexCategoryᵒᵖ) : C(Simplex d, Fin d.unop.len → ℝ) :=
  ⟨fun t i => t.1 i.succ, continuous_pi fun i =>
    (continuous_apply i.succ).comp continuous_subtype_val⟩

/-- A point of the simplex is given by its coordinates other than the first. -/
theorem barycentric_coordinates (t : Simplex d) : barycentric (coordinates d t) = t.1 := by
  funext i
  induction i using Fin.cases with
  | succ i => rfl
  | zero =>
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    exact (eq_sub_of_add_eq h).symm

/-- In these coordinates the affine maps are those in the definition of families of embeddings. -/
theorem coordinates_simplexMap (θ : d ⟶ d') (t : Simplex d') :
    coordinates d (simplexMap θ t) =
      Topology.simplexMap (⇑θ.unop.toOrderHom) (coordinates d' t) := by
  funext i
  change FunOnFinite.linearMap ℝ ℝ (⇑θ.unop.toOrderHom) t.1 i.succ = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Topology.simplexMap,
    barycentric_coordinates]

/-- A family of open embeddings, restricted to the topological simplex. -/
def embeddingFamily {X Y : ConicallySmoothStratifiedSpace} (f : (embeddingSpace X Y).obj d) :
    C(Simplex d × X.carrier, Y.carrier) :=
  ⟨fun z => f.1 (coordinates d z.1, z.2), (continuous_snd.comp f.2.1.continuous).comp
    (((coordinates d).continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The functor from singular manifolds to spaces. -/
def ofSnglr : EnrichedFunctor SSet.{0} SnglrInfty Kan.{0} where
  obj X := singular X.space.carrier
  map X Y :=
    { app := fun d => ↾fun f => ofFamily (embeddingFamily f)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun f => by
        refine Eq.trans ?_ (map_ofFamily θ (embeddingFamily f)).symm
        refine congrArg ofFamily (ContinuousMap.ext fun z => ?_)
        exact congrArg (fun t => f.1 (t, z.2)) (coordinates_simplexMap θ z.1).symm }
  map_id X := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => ofFamily_id)
  map_comp X Y Z := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    (ofFamily_comp (embeddingFamily f.1) (embeddingFamily f.2)).symm)

section Families

variable {X Y Z : SnglrFam}

/-- The members of a family of singular manifolds. -/
abbrev members (X : SnglrFam) : ObjectFam SnglrInfty :=
  ⟨X.card, X.mem⟩

/-- What a morphism of families does with a member. -/
def part (f : SnglrFam.HomSimplex X Y d) (i : Fin X.card) :
    ObjectFam.Part (members X) (members Y) i d :=
  match h : f.index i with
  | none => none
  | some j => some ⟨j, f.map i j h⟩

/-- A morphism of families restricts to a member on which it is defined. -/
theorem part_of_some (f : SnglrFam.HomSimplex X Y d) {i : Fin X.card} {j : Fin Y.card}
    (h : f.index i = some j) : part f i = some ⟨j, f.map i j h⟩ := by
  unfold part
  split
  · next h' => exact nomatch h'.symm.trans h
  · next j' h' =>
    obtain rfl := Option.some_injective _ (h'.symm.trans h)
    rfl

/-- A morphism of families does nothing with a member on which it is not defined. -/
theorem part_of_none (f : SnglrFam.HomSimplex X Y d) {i : Fin X.card} (h : f.index i = none) :
    part f i = none := by
  unfold part
  split
  · rfl
  · next h' => exact nomatch h'.symm.trans h

/-- Simplicial operators act on a morphism of families member by member. -/
theorem part_map (θ : d ⟶ d') (f : SnglrFam.HomSimplex X Y d) (i : Fin X.card) :
    part ((SnglrFam.homSpace X Y).map θ f) i = (part f i).map θ := by
  let g : SnglrFam.HomSimplex X Y d' := (SnglrFam.homSpace X Y).map θ f
  rcases h : f.index i with _ | j
  · exact (part_of_none g h).trans (congrArg (ObjectFam.Part.map θ) (part_of_none f h)).symm
  · exact (part_of_some g h).trans (congrArg (ObjectFam.Part.map θ) (part_of_some f h)).symm

/-- Morphisms of families compose member by member. -/
theorem part_comp (f : SnglrFam.HomSimplex X Y d) (g : SnglrFam.HomSimplex Y Z d)
    (i : Fin X.card) : part (SnglrFam.compSimplex f g) i = (part f i).comp (part g) := by
  rcases h : f.index i with _ | j
  · rw [part_of_none f h, part_of_none _ (congrArg (fun o => o.bind g.index) h)]
    rfl
  · rw [part_of_some f h]
    rcases h' : g.index j with _ | k
    · rw [part_of_none _ ((congrArg (fun o => o.bind g.index) h).trans h')]
      exact (congrArg (Option.map _) (part_of_none g h')).symm
    · rw [part_of_some _ ((congrArg (fun o => o.bind g.index) h).trans h')]
      refine Eq.trans ?_ (congrArg (Option.map _) (part_of_some g h')).symm
      exact congrArg (fun x => some (⟨k, x⟩ :
        Σ k, (embeddingSpace (X.mem i).space (Z.mem k).space).obj d))
        (SnglrFam.compMap_eq f g _ h h')

/-- The functor from families of singular manifolds under disjoint embeddings to all families. -/
def toObjectFam : EnrichedFunctor SSet.{0} SnglrFam (ObjectFam SnglrInfty) where
  obj := members
  map _ _ :=
    { app := fun _ => ↾fun f => part f
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
        part_map θ f i }
  map_id X := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    part_of_some (SnglrFam.idSimplex X d) rfl)
  map_comp _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => part_comp f.1 f.2 i)

/-- The functor from finite families of singular manifolds to finite families of spaces. -/
def ofFam : EnrichedFunctor SSet.{0} SnglrFam (ObjectFam Kan.{0}) :=
  toObjectFam.comp SSet (ObjectFam.mapFunctor ofSnglr)

end Families

end FurtherNotions.UnderlyingSpaces

/-! ### Exhaustive morphisms give disjoint unions -/

namespace FurtherNotions.UnderlyingSpaces

open Topology CoherentNerve InfinityCat
open Topology.SnglrFam (HomSimplex IsExhaustive)

/-- A simplex of a space that is the disjoint union of open parts lies in one of them. -/
theorem bijective_sigma_comp {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {Y : Type}
    [TopologicalSpace Y] (f : ∀ i, C(X i, Y)) (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : ∀ i i' x x', f i x = f i' x' → i = i') (hs : ∀ y, ∃ i x, f i x = y)
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun k : Σ i, C(Simplex d, X i) => (f k.1).comp k.2 := by
  let g : (Σ i, X i) → Y := fun x => f x.1 x.2
  have hg : Function.Bijective g := by
    refine ⟨fun ⟨i, x⟩ ⟨i', x'⟩ h => ?_, fun y => ?_⟩
    · obtain rfl := hd i i' x x' h
      exact congrArg (Sigma.mk i) ((hf i).injective h)
    · obtain ⟨i, x, h⟩ := hs y
      exact ⟨⟨i, x⟩, h⟩
  let e : (Σ i, X i) ≃ₜ Y := (Equiv.ofBijective g hg).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => (f i).continuous) (isOpenMap_sigma.2 fun i => (hf i).isOpenMap)
  have t₀ : Simplex d := stdSimplex.vertex 0
  refine ⟨fun ⟨i, k⟩ ⟨i', k'⟩ h => ?_, fun k => ?_⟩
  · obtain rfl := hd i i' (k t₀) (k' t₀) (DFunLike.congr_fun h t₀)
    exact congrArg (Sigma.mk i) (ContinuousMap.ext fun t =>
      (hf i).injective (DFunLike.congr_fun h t))
  · obtain ⟨i, k', hk⟩ := ((e.symm : C(Y, Σ i, X i)).comp k).exists_lift_sigma
    refine ⟨⟨i, k'⟩, ContinuousMap.ext fun t => ?_⟩
    have h := DFunLike.congr_fun hk t
    exact ((congrArg e h).symm.trans (e.apply_symm_apply (k t)))

variable {X Y : SnglrFam}

/-- The map of spaces that a morphism gives on a member. -/
def memberMap (g : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card} (h : HomSimplex.index g i = some j) :
    C((X.mem i).space.carrier, (Y.mem j).space.carrier) :=
  ⟨fun x => (HomSimplex.map g i j h).1 (0, x),
    ((HomSimplex.map g i j h).2.isOpenEmbedding 0).continuous⟩

/-- The morphism of families of spaces that a morphism of families of manifolds gives. -/
abbrev spacesMap (g : X ⟶ Y) : ofFam.obj X ⟶ ofFam.obj Y :=
  (underlying ofFam).map g

/-- It acts member by member. -/
theorem spacesMap_eq_mapPart (g : X ⟶ Y) (i : Fin X.card) :
    (show (ObjectFam.homSpace (ofFam.obj X) (ofFam.obj Y)) _⦋0⦌ from spacesMap g) i =
      ObjectFam.mapPart ofSnglr (part (X := X) (Y := Y) g i) :=
  congrFun ((underlying_map _ g).trans ((ObjectFam.homEquiv'_symm_eq _).trans
    (congrArg ((ofFam.map X Y).app (op ⦋0⦌)) (SnglrFam.homEquiv'_eq g)))) i

/-- The morphism of spaces on a member that is sent to a member. -/
theorem spacesMap_apply (g : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : HomSimplex.index g i = some j) :
    (show (ObjectFam.homSpace (ofFam.obj X) (ofFam.obj Y)) _⦋0⦌ from spacesMap g) i =
      some ⟨j, homEquiv' _ _ (singularMap (memberMap g h))⟩ := by
  refine (spacesMap_eq_mapPart g i).trans ?_
  refine (congrArg (ObjectFam.mapPart ofSnglr) (part_of_some (X := X) (Y := Y) g h)).trans ?_
  refine congrArg (fun x => some (⟨j, x⟩ : Σ j, (sHom (singular (X.mem i).space.carrier)
    (singular (Y.mem j).space.carrier)) _⦋0⦌)) ?_
  refine Eq.trans ?_ (homEquiv'_singularMap _).symm
  refine congrArg ofFamily (ContinuousMap.ext fun z => ?_)
  exact congrArg (fun t => (HomSimplex.map g i j h).1 (t, z.2)) (Subsingleton.elim _ _)

/-- The index map of the morphism of spaces. -/
theorem index_spacesMap (g : X ⟶ Y) :
    ObjectFam.index (d := op ⦋0⦌) (spacesMap g) = HomSimplex.index g := by
  funext i
  rcases h : HomSimplex.index g i with _ | j
  · exact congrArg (Option.map Sigma.fst) ((spacesMap_eq_mapPart g i).trans
      (congrArg (ObjectFam.mapPart ofSnglr) (part_of_none (X := X) (Y := Y) g h)))
  · exact congrArg (Option.map Sigma.fst) (spacesMap_apply g h)

/-- An exhaustive morphism of families of manifolds gives a coCartesian edge of families of
spaces. -/
theorem isCoCartesianEdge_of_isExhaustive (g : X ⟶ Y) (hg : IsExhaustive g) :
    IsCoCartesianEdge (objectFamNerve.proj Kan.{0}) (ObjectFam.edge (spacesMap g)) := by
  refine ObjectFam.isCoCartesianEdge_of_isCoproduct (spacesMap g) (index_spacesMap g)
    (fun j i => singularMap (memberMap g i.2)) (fun j i => spacesMap_apply g i.2) fun j => ?_
  refine ObjectFam.isCoproduct_of_bijective _ fun d => ?_
  have h := bijective_sigma_comp (fun i : {i // HomSimplex.index g i = some j} => memberMap g i.2)
    (fun i => (HomSimplex.map g i.1 j i.2).2.isOpenEmbedding 0) (fun i i' x x' h => ?_)
    (fun y => ?_) d
  · exact (simplexEquiv _ d).symm.bijective.comp
      (h.comp (Equiv.sigmaCongrRight fun i => simplexEquiv _ d).bijective)
  · by_contra hne
    exact Set.disjoint_left.1 (HomSimplex.disjoint g i.1 i'.1 j i.2 i'.2
      (fun h' => hne (Subtype.ext h')) 0) ⟨x, rfl⟩ ⟨x', h.symm⟩
  · obtain ⟨⟨i, x⟩, hi, hx⟩ := hg ⟨j, y⟩
    exact ⟨⟨i, hi⟩, x, hx⟩

end FurtherNotions.UnderlyingSpaces

/-! ### The functor -/

namespace FurtherNotions.UnderlyingSpaces

open Topology CoherentNerve InfinityCat BManifold
open Topology.SnglrFam (HomSimplex IsExhaustive)

/-- The map from families of manifolds to families of spaces. -/
def ofTensorNerve : snglrTensorNerve ⟶ objectFamNerve Kan.{0} :=
  mapOfEnriched ofFam

/-- It lies over pointed finite sets. -/
theorem ofTensorNerve_proj : ofTensorNerve ≫ objectFamNerve.proj _ = snglrTensorNerve.proj := by
  ext d S
  change up _ ⋙ orderFunctor _ (S.comp SSet ofFam) = up _ ⋙ orderFunctor _ S
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (congrArg ObjectFam.indexFunctor.map (underlying_comp_map S ofFam _)).trans
    (index_spacesMap _)

/-- It sends the edge of a morphism to that of the morphism of spaces. -/
theorem ofTensorNerve_app_edge {X Y : SnglrFam} (g : X ⟶ Y) :
    ofTensorNerve.app (op ⦋1⦌) ((ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ObjectFam.edge (spacesMap g) :=
  (congrArg (fun φ : nerve SnglrFam ⟶ SimplicialNerve (ObjectFam Kan.{0}) =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) (ofNerve_comp_mapOfEnriched ofFam)).trans
    (congrArg ((ofNerve (ObjectFam Kan.{0})).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (CoherentNerve.underlying ofFam) g))

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤)

/-- The functor that sends a manifold with a structure on its basics to its space. -/
def ofMfld : mfldTensor B P ⟶ objectFamNerve Kan.{0} :=
  alongMembers.toBase _ _ _ ≫ ofTensorNerve

variable [IsManifoldProperty P]

/-- Maps of index sets lift to disjoint unions, which are exhaustive. -/
theorem exists_isExhaustive_lift (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (mfldTensor.proj B P).app _ x) :
    ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
      IsCoCartesianEdge (mfldTensor.proj B P) e ∧ ∃ (X Y : SnglrFam) (g : X ⟶ Y),
        IsExhaustive g ∧ e.base = (ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨X, hX⟩ : ∃ X : SnglrFam, (toFamilies B P).app _ x = SnglrFam.famVertex X :=
    ⟨_, SnglrFam.eq_ofNerve_mk₀ _⟩
  have hf' : NFin.δ 1 f = NFin.pt X.card :=
    hf.trans ((congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  let e : snglrTensorNerve _⦋1⦌ :=
    (ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (SnglrFam.pushHom X α))
  have he : IsExhaustive (edgeHom e) := isExhaustive_pushHom X α
  have h01 : (nerve SnglrFam).δ (1 : Fin 2) (ComposableArrows.mk₁ (SnglrFam.pushHom X α)) =
      ComposableArrows.mk₀ X := ComposableArrows.ext₀ rfl
  have he₁ : snglrTensorNerve.δ 1 e = (toFamilies B P).app _ x :=
    ((SSet.δ_naturality_apply (ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ h01)).trans hX.symm
  obtain ⟨e', h₁, h₂⟩ := exists_lift_of_isExhaustiveEdge x e
    (isExhaustiveEdge_of_isExhaustive he) he₁
  exact ⟨e', h₁, (congrArg (snglrTensorNerve.proj.app _) h₂).trans
    (toNerveApp_ofNerve_mk₁ _ (SnglrFam.pushHom X α)),
    BManifold.isCoCartesianEdge_of_isExhaustive e' ((show e'.base = e from h₂) ▸ he),
    _, _, SnglrFam.pushHom X α, isExhaustive_pushHom X α, h₂⟩

/-- **The functor that sends a manifold to its space is symmetric monoidal.** -/
theorem isSymMonFunctor_ofMfld :
    IsSymMonFunctor (mfldTensor.proj B P) (objectFamNerve.proj Kan.{0}) (ofMfld B P) := by
  have hq : IsSymmetricMonoidal (objectFamNerve.proj Kan.{0}) := inferInstance
  refine ⟨(Category.assoc _ _ _).trans (congrArg (fun t => alongMembers.toBase _ _ _ ≫ t)
    ofTensorNerve_proj), fun e he => ?_⟩
  obtain ⟨w, hs, hw, hwc, X, Y, g, hg, hwg⟩ := exists_isExhaustive_lift B P
    ((mfldTensor B P).δ 1 e) ((mfldTensor.proj B P).app _ e) (SSet.δ_naturality_apply _ 1 e).symm
  refine isCoCartesianEdge_app_of_same_source (isCoCartesianFibration_mfldTensor B P)
    hq.isCoCartesianFibration.1 he hwc hs.symm hw ?_
  have h : (ofMfld B P).app _ w = ObjectFam.edge (spacesMap g) :=
    (congrArg (ofTensorNerve.app (op ⦋1⦌)) hwg).trans (ofTensorNerve_app_edge g)
  exact h ▸ isCoCartesianEdge_of_isExhaustive g hg

end FurtherNotions.UnderlyingSpaces

/-! ### Families with one member -/

namespace FurtherNotions.UnderlyingSpaces

open Topology CoherentNerve InfinityCat
open Topology.SnglrFam (HomSimplex)

/-- The family with one member of a map. -/
theorem underlying_single_map_apply {C : Type 1} [Category.{0} C] [SimplicialCategory C] {A B : C}
    (f : A ⟶ B) (i : Fin 1) :
    (show (ObjectFam.homSpace (ObjectFam.single.obj A) (ObjectFam.single.obj B)) _⦋0⦌ from
      (CoherentNerve.underlying ObjectFam.single).map f) i = some ⟨i, homEquiv' A B f⟩ :=
  congrFun ((underlying_map (ObjectFam.single (C := C)) f).trans
    (ObjectFam.homEquiv'_symm_eq _)) i

/-- The family of spaces of a singular manifold is its space. -/
theorem single_comp_underlying_ofFam :
    OneMember.single ⋙ CoherentNerve.underlying ofFam =
      (OneMember.space ⋙ singularKan) ⋙ CoherentNerve.underlying ObjectFam.single := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y a => heq_of_eq (funext fun i => ?_)
  refine (spacesMap_apply (OneMember.single.map a) (i := i) (j := i) rfl).trans ?_
  exact (underlying_single_map_apply ((OneMember.space ⋙ singularKan).map a) i).symm

/-- On families with one member the functor to families of spaces is the space. -/
theorem nerveMap_single_comp_ofTensorNerve :
    nerveMap OneMember.single ≫ ofNerve SnglrFam ≫ ofTensorNerve =
      nerveMap (OneMember.space ⋙ singularKan) ≫ ofNerve Kan.{0} ≫
        (objectFamNerve.underlyingIso Kan.{0}).hom ≫
          (underlying (objectFamNerve.proj Kan.{0})).ι := by
  refine (congrArg (fun t => nerveMap OneMember.single ≫ t)
    (ofNerve_comp_mapOfEnriched ofFam)).trans ?_
  refine (congrArg (fun F => nerveMap F ≫ ofNerve (ObjectFam Kan.{0}))
    single_comp_underlying_ofFam).trans ?_
  have h : ofNerve Kan.{0} ≫ mapOfEnriched ObjectFam.single =
      nerveMap (CoherentNerve.underlying ObjectFam.single) ≫ ofNerve (ObjectFam Kan.{0}) :=
    ofNerve_comp_mapOfEnriched (ObjectFam.single (C := Kan.{0}))
  exact (congrArg (fun t => nerveMap (OneMember.space ⋙ singularKan) ≫ t)
    ((congrArg (fun t => ofNerve Kan.{0} ≫ t)
      (objectFamNerve.underlyingIso_hom_ι Kan.{0})).trans h)).symm

end FurtherNotions.UnderlyingSpaces

/-! ### The bar construction of a cover -/

namespace FurtherNotions.UnderlyingSpaces

open SSet InfinityCat Limits

/-- The families with one space. -/
def singleSpace : nerve TopCat.{0} ⟶ (underlying (objectFamNerve.proj Kan.{0}) : SSet.{1}) :=
  (nerveMap singularKan ≫ CoherentNerve.ofNerve Kan.{0}) ≫
    (objectFamNerve.underlyingIso Kan.{0}).hom

/-- A homotopy equivalence is invertible in the infinity-category of spaces. -/
theorem isInvertibleEdge_singularKan {A B : TopCat.{0}} (g : A ⟶ B) (hg : g.hom.IsHomotopyEquiv) :
    IsInvertibleEdge (Edge.mk' ((nerveMap singularKan ≫ CoherentNerve.ofNerve Kan.{0}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))) := by
  obtain ⟨I⟩ := isInvertibleEdge_ofNerve (singularKan.map g)
    (SatakeTheory.HomotopyEquivalence.isHomotopyEquivalence_toSSet_map hg)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact congrArg ((CoherentNerve.ofNerve Kan.{0}).app _) (nerveMap_app_mk₁ singularKan g).symm

/-- Homotopy equivalences of spaces are invertible among families of spaces. -/
theorem isInvertibleEdge_singleSpace {A B : TopCat.{0}} (g : A ⟶ B) (hg : g.hom.IsHomotopyEquiv) :
    IsInvertibleEdge (Edge.mk' (singleSpace.app (op ⦋1⦌) (ComposableArrows.mk₁ g))) :=
  isInvertibleEdge_of_edge_eq (f := Edge.map _ _) rfl
    ((isInvertibleEdge_singularKan g hg).map (objectFamNerve.underlyingIso Kan.{0}).hom)

/-- **A space is the colimit of the bar construction of a cover by two open parts.** -/
theorem isColimitCocone_singleSpace {X : Type} [TopologicalSpace X] (U : Fin 2 → Set X)
    (hU : ∀ i, IsOpen (U i)) (hX : ⋃ i, U i = Set.univ) : IsColimitCocone
      (nerveCocone ((CoverBar.choicesCocone U).whisker CoverBar.ofDelta) ≫ singleSpace)
      (singleSpace.app _ (nerveEquiv.symm (TopCat.of X))) := by
  have h := (CoverBar.isColimitCocone_bar U hU hX).comp_iso (objectFamNerve.underlyingIso Kan.{0})
  exact (congrArg (fun k => IsColimitCocone ((k ≫ CoherentNerve.ofNerve Kan.{0}) ≫
    (objectFamNerve.underlyingIso Kan.{0}).hom) _) (nerveCocone_comp_nerveMap _ singularKan)).mpr h

end FurtherNotions.UnderlyingSpaces

end
