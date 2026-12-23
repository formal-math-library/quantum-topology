import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Canon.Lemmas.InfinityCat.CoherentBottomMap
import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Finite families of objects of a simplicial category

The category of operators of the coproduct of a simplicial category: an object is a finite family
of objects, and a simplex of morphisms discards some members and sends each of the others to a
member of the target, by a simplex of morphisms. If the mapping objects are Kan complexes and
coproducts exist for the enrichment, it is a coCartesian fibration over pointed finite sets: a
morphism that exhibits each member of its target as the coproduct of the members sent to it is
strictly coCartesian.

## Main definitions and results

* `FurtherNotions.ObjectFam C`: the simplicial category of finite families.
* `FurtherNotions.ObjectFam.indexFunctor`: the functor to pointed finite sets.
* `FurtherNotions.objectFamNerve C` and `FurtherNotions.objectFamNerve.proj C`: the coherent nerve and
  its map to the nerve of pointed finite sets.
* `FurtherNotions.ObjectFam.mapFunctor G`: the action of a simplicial functor `G`, member by member.
* `FurtherNotions.ObjectFam.kanComplex_sHom`
* `FurtherNotions.ObjectFam.IsCoproduct`: coproducts for the enrichment.
* `FurtherNotions.ObjectFam.isCoCartesianFibration_proj`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

/-! ### The simplicial category of families -/

namespace FurtherNotions

open InfinityCat

/-- A finite family of objects of a simplicial category. -/
structure ObjectFam (C : Type 1) : Type 1 where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  mem : Fin card → C

namespace ObjectFam

open CoherentNerve

variable {C : Type 1} [Category.{0} C] [SimplicialCategory C] {W X Y Z : ObjectFam C}
  {d d' : SimplexCategoryᵒᵖ}

/-- What a simplex of morphisms of families does with a member: nothing, or a simplex of
morphisms to a member of the target. -/
abbrev Part (X Y : ObjectFam C) (i : Fin X.card) (d : SimplexCategoryᵒᵖ) : Type :=
  Option (Σ j : Fin Y.card, (sHom (X.mem i) (Y.mem j)).obj d)

/-- The simplicial operators on a part. -/
def Part.map {i : Fin X.card} (θ : d ⟶ d') (p : Part X Y i d) : Part X Y i d' :=
  Option.map (fun p => ⟨p.1, (sHom (X.mem i) (Y.mem p.1)).map θ p.2⟩) p

/-- A part followed by a simplex of morphisms of families. -/
def Part.comp {i : Fin X.card} (p : Part X Y i d) (g : ∀ j, Part Y Z j d) : Part X Z i d :=
  Option.bind p fun p => Option.map (fun q => ⟨q.1, sComp p.2 q.2⟩) (g p.1)

/-- The simplicial set of morphisms of families. -/
def homSpace (X Y : ObjectFam C) : SSet.{0} where
  obj d := ∀ i, Part X Y i d
  map θ := ↾fun f i => Part.map θ (f i)
  map_id d := ConcreteCategory.hom_ext _ _ fun f => funext fun i => by
    rcases h : f i with _ | ⟨j, x⟩ <;> simp [h, Part.map]
  map_comp θ η := ConcreteCategory.hom_ext _ _ fun f => funext fun i => by
    rcases h : f i with _ | ⟨j, x⟩ <;> simp [h, Part.map]

/-- The identity of a family. -/
def idSimplex (X : ObjectFam C) (d : SimplexCategoryᵒᵖ) (i : Fin X.card) : Part X X i d :=
  some ⟨i, sId (X.mem i) d⟩

/-- Composition is compatible with the simplicial operators. -/
theorem Part.map_comp {i : Fin X.card} (θ : d ⟶ d') (p : Part X Y i d) (g : ∀ j, Part Y Z j d) :
    (Part.map θ p).comp (fun j => Part.map θ (g j)) = Part.map θ (p.comp g) := by
  rcases p with _ | ⟨j, x⟩
  · rfl
  rcases h : g j with _ | ⟨k, y⟩ <;> simp [Part.comp, Part.map, h, sComp_map]

/-- The identity is a left unit. -/
theorem idSimplex_comp (f : ∀ i, Part X Y i d) (i : Fin X.card) :
    Part.comp (idSimplex X d i) f = f i := by
  rcases h : f i with _ | ⟨k, y⟩ <;> simp [Part.comp, idSimplex, h, sId_comp]

/-- The identity is a right unit. -/
theorem Part.comp_idSimplex {i : Fin X.card} (p : Part X Y i d) : p.comp (idSimplex Y d) = p := by
  rcases p with _ | ⟨k, y⟩ <;> simp [Part.comp, idSimplex, sComp_id]

/-- Composition is associative. -/
theorem Part.comp_assoc {i : Fin W.card} (p : Part W X i d) (g : ∀ j, Part X Y j d)
    (h : ∀ j, Part Y Z j d) : (p.comp g).comp h = p.comp fun j => Part.comp (g j) h := by
  rcases p with _ | ⟨j, x⟩
  · rfl
  rcases hg : g j with _ | ⟨k, y⟩
  · simp [Part.comp, hg]
  rcases hh : h k with _ | ⟨l, z⟩ <;> simp [Part.comp, hg, hh, sComp_assoc]

instance : EnrichedCategory SSet.{0} (ObjectFam C) where
  Hom := homSpace
  id X :=
    { app := fun d => ↾fun _ => idSimplex X d
      naturality := fun _ d' θ => ConcreteCategory.hom_ext _ _ fun _ => funext fun i =>
        congrArg (fun x => some (⟨i, x⟩ : Σ j : Fin X.card, (sHom (X.mem i) (X.mem j)).obj d'))
          (NatTrans.naturality_apply (eId SSet (X.mem i)) θ PUnit.unit) }
  comp _ _ _ :=
    { app := fun _ => ↾fun f => fun i => Part.comp (f.1 i) f.2
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
        Part.map_comp θ (f.1 i) f.2 }
  id_comp _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => idSimplex_comp f i)
  comp_id _ Y := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f =>
    (funext fun i => Part.comp_idSimplex (f i) : (fun i => Part.comp (f i) (idSimplex Y d)) = f))
  assoc _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => Part.comp_assoc (f.1 i) f.2.1 f.2.2)

instance : Category (ObjectFam C) where
  Hom X Y := (homSpace X Y) _⦋0⦌
  id X := idSimplex X _
  comp f g := fun i => Part.comp (f i) g
  id_comp f := funext fun i => idSimplex_comp f i
  comp_id f := funext fun i => Part.comp_idSimplex (f i)
  assoc f g h := funext fun i => Part.comp_assoc (f i) g h

instance : SimplicialCategory (ObjectFam C) where
  toEnrichedCategory := inferInstance
  homEquiv {X Y} := (SSet.unitHomEquiv (homSpace X Y)).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp {X Y Z} f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun (a : (homSpace X Y) _⦋0⦌) (b : (homSpace Y Z) _⦋0⦌) i => Part.comp (a i) b)
      ((SSet.unitHomEquiv (homSpace X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (homSpace Y Z)).apply_symm_apply g).symm)

/-- The map of pointed index sets of a simplex of morphisms. -/
def index (f : (sHom X Y).obj d) (i : Fin X.card) : Option (Fin Y.card) :=
  Option.map Sigma.fst ((show (homSpace X Y).obj d from f) i)

/-- The index map of a face or degeneracy is that of the simplex. -/
theorem index_map (θ : d ⟶ d') (f : (sHom X Y).obj d) : index ((sHom X Y).map θ f) = index f := by
  funext i
  change Option.map _ (Option.map _ _) = Option.map _ _
  rw [Option.map_map]
  rfl

/-- The index map of a composite. -/
theorem index_sComp (f : (sHom X Y).obj d) (g : (sHom Y Z).obj d) (i : Fin X.card) :
    index (sComp f g) i = (index f i).bind (index g) := by
  change Option.map _ (Part.comp ((show (homSpace X Y).obj d from f) i) _) = _
  unfold index Part.comp
  rcases (show (homSpace X Y).obj d from f) i with _ | ⟨j, x⟩
  · rfl
  change Option.map _ (Option.map _ _) = Option.map _ _
  rw [Option.map_map]
  rfl

/-- The functor to pointed finite sets. -/
def indexFunctor : ObjectFam C ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := index (d := op ⦋0⦌) f
  map_comp f g := funext fun i => index_sComp (d := op ⦋0⦌) f g i

/-- The vertex of the space of morphisms that belongs to a morphism of families is this morphism. -/
theorem homEquiv'_eq (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv (homSpace X Y)).apply_symm_apply f

/-- The morphism of families that belongs to a vertex of the space of morphisms is this vertex. -/
theorem homEquiv'_symm_eq (f : (sHom X Y) _⦋0⦌) : (homEquiv' X Y).symm f = f :=
  (homEquiv' X Y).symm_apply_eq.2 (homEquiv'_eq _).symm

/-- The functor to pointed finite sets has the same value at both ends of an edge of morphisms. -/
theorem isConstantOnEdges_indexFunctor :
    IsConstantOnEdges (indexFunctor (C := C)) := fun X Y e => by
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  exact (index_map (SimplexCategory.δ 1).op e).trans (index_map (SimplexCategory.δ 0).op e).symm

/-- Lying over a map of pointed sets is having it as index map. -/
theorem over_iff (γ : indexFunctor.obj X ⟶ indexFunctor.obj Y) (x : (sHom X Y).obj d) :
    Over indexFunctor γ x ↔ index x = γ := by
  have h : ∀ i : Fin (d.unop.len + 1), indexFunctor.map ((homEquiv' X Y).symm
      ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) = index x := fun i => by
    rw [homEquiv'_symm_eq]
    exact index_map _ x
  exact ⟨fun hx => (h 0).symm.trans (hx 0), fun hx i => (h i).trans hx⟩

end ObjectFam

variable (C : Type 1) [Category.{0} C] [SimplicialCategory C]

/-- The coherent nerve of the category of finite families. -/
def objectFamNerve : SSet.{1} :=
  SimplicialNerve (ObjectFam C)

/-- The map to the nerve of pointed finite sets. -/
def objectFamNerve.proj : objectFamNerve C ⟶ NFin.{1} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp ObjectFam.isConstantOnEdges_indexFunctor d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality ObjectFam.isConstantOnEdges_indexFunctor θ.unop S

end FurtherNotions

/-! ### Simplicial functors -/

namespace FurtherNotions.ObjectFam

open CoherentNerve InfinityCat

variable {C D : Type 1} [Category.{0} C] [SimplicialCategory C] [Category.{0} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{0} C D) {d d' : SimplexCategoryᵒᵖ}

/-- The images of the members of a family. -/
def mapObj (X : ObjectFam C) : ObjectFam D :=
  ⟨X.card, fun i => G.obj (X.mem i)⟩

/-- A functor acts on what a morphism does with a member. -/
def mapPart {X Y : ObjectFam C} {i : Fin X.card} (p : Part X Y i d) :
    Part (mapObj G X) (mapObj G Y) i d :=
  Option.map (fun p => (⟨p.1, (G.map (X.mem i) (Y.mem p.1)).app d p.2⟩ :
    Σ j : Fin Y.card, (sHom (G.obj (X.mem i)) (G.obj (Y.mem j))).obj d)) p

/-- The action of a functor on parts commutes with the simplicial operators. -/
theorem mapPart_map {X Y : ObjectFam C} {i : Fin X.card} (θ : d ⟶ d') (p : Part X Y i d) :
    mapPart G (Part.map θ p) = Part.map θ (mapPart G p) := by
  rcases p with _ | ⟨j, x⟩
  · rfl
  · exact congrArg (fun y => some (⟨j, y⟩ : Σ j, (sHom (G.obj (X.mem i)) (G.obj (Y.mem j))).obj d'))
      (NatTrans.naturality_apply (G.map (X.mem i) (Y.mem j)) θ x)

/-- The action of a functor on parts is compatible with composition. -/
theorem mapPart_comp {X Y Z : ObjectFam C} {i : Fin X.card} (p : Part X Y i d)
    (g : ∀ j, Part Y Z j d) :
    mapPart G (p.comp g) = (mapPart G p).comp fun j => mapPart G (g j) := by
  rcases p with _ | ⟨j, x⟩
  · rfl
  change Option.map _ (Option.map _ (g j)) = Option.map _ (Option.map _ (g j))
  rcases g j with _ | ⟨k, y⟩
  · rfl
  · exact congrArg (fun z => some (⟨k, z⟩ : Σ k, (sHom (G.obj (X.mem i)) (G.obj (Z.mem k))).obj d))
      (enriched_map_sComp G x y)

/-- The action of a simplicial functor on finite families, member by member. -/
def mapFunctor : EnrichedFunctor SSet.{0} (ObjectFam C) (ObjectFam D) where
  obj := mapObj G
  map X Y :=
    { app := fun d => ↾fun f i => mapPart G ((show (homSpace X Y).obj d from f) i)
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f => funext fun i =>
        mapPart_map G θ ((show (homSpace X Y).obj _ from f) i) }
  map_id X := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => funext fun i =>
    congrArg (fun x => some (⟨i, x⟩ : Σ j, (sHom (G.obj (X.mem i)) (G.obj (X.mem j))).obj d))
      (enriched_map_sId G (X.mem i) d))
  map_comp X Y _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    funext fun i => mapPart_comp G ((show (homSpace X Y).obj _ from f.1) i) f.2)

end FurtherNotions.ObjectFam

/-! ### Morphisms of families form Kan complexes -/

namespace FurtherNotions.ObjectFam

variable {C : Type 1} [Category.{0} C] [SimplicialCategory C] {X Y : ObjectFam C}
  {d d' : SimplexCategoryᵒᵖ}

/-- The space of maps to a member of the target, or a point. -/
def partSpace (X Y : ObjectFam C) (i : Fin X.card) (o : Option (Fin Y.card)) : SSet.{0} :=
  o.elim (HigherCat.discrete.obj PUnit) fun j => sHom (X.mem i) (Y.mem j)

/-- A part is a simplex of the disjoint union of these spaces. -/
def Part.toSigma {i : Fin X.card} (p : Part X Y i d) :
    (HigherFusion.sigmaSpace (partSpace X Y i)).obj d :=
  Option.elim p ⟨none, PUnit.unit⟩ fun q => ⟨some q.1, q.2⟩

/-- A simplex of the disjoint union of these spaces is a part. -/
def Part.ofSigma {i : Fin X.card} (p : (HigherFusion.sigmaSpace (partSpace X Y i)).obj d) :
    Part X Y i d :=
  match p with
  | ⟨none, _⟩ => none
  | ⟨some j, x⟩ => some ⟨j, x⟩

/-- The part of the simplex that belongs to a part is this part. -/
theorem Part.ofSigma_toSigma {i : Fin X.card} (p : Part X Y i d) : ofSigma p.toSigma = p := by
  rcases p with _ | _ <;> rfl

/-- The passage from parts to simplices of the disjoint union commutes with the simplicial
operators. -/
theorem Part.toSigma_map {i : Fin X.card} (θ : d ⟶ d') (p : Part X Y i d) :
    (Part.map θ p).toSigma = (HigherFusion.sigmaSpace (partSpace X Y i)).map θ p.toSigma := by
  rcases p with _ | _ <;> rfl

/-- The passage from simplices of the disjoint union to parts commutes with the simplicial
operators. -/
theorem Part.ofSigma_map {i : Fin X.card} (θ : d ⟶ d')
    (p : (HigherFusion.sigmaSpace (partSpace X Y i)).obj d) :
    ofSigma ((HigherFusion.sigmaSpace (partSpace X Y i)).map θ p) = Part.map θ (ofSigma p) := by
  rcases p with ⟨_ | _, _⟩ <;> rfl

/-- Morphisms of families form Kan complexes if morphisms do. -/
instance kanComplex_sHom [∀ A B : C, SSet.KanComplex (sHom A B)] (X Y : ObjectFam C) :
    SSet.KanComplex (sHom X Y) := by
  have : ∀ i o, SSet.KanComplex (partSpace X Y i o) := fun i o => by
    rcases o with _ | j
    · exact HigherCat.discrete_kanComplex _
    · exact inferInstanceAs (SSet.KanComplex (sHom (X.mem i) (Y.mem j)))
  let f : ∀ i, sHom X Y ⟶ HigherFusion.sigmaSpace (partSpace X Y i) := fun i =>
    { app := fun d => ↾fun f => ((show (homSpace X Y).obj d from f) i).toSigma
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun f =>
        Part.toSigma_map θ ((show (homSpace X Y).obj _ from f) i) }
  refine SSet.KanComplex.iff.2 fun n k a ha => ?_
  choose σ hσ using fun i => SSet.KanComplex.hornFilling (ha.desc ≫ f i)
  let φ : Δ[n + 1] ⟶ sHom X Y :=
    { app := fun d => ↾fun x => (fun i => Part.ofSigma ((σ i).app d x) : (homSpace X Y).obj d)
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
        (congrArg Part.ofSigma (NatTrans.naturality_apply (σ i) θ x)).trans
          (Part.ofSigma_map θ _) }
  have hφ : (SSet.horn (n + 1) k).ι ≫ φ = ha.desc := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_)
    refine Eq.trans ?_ (Part.ofSigma_toSigma ((show (homSpace X Y).obj d from ha.desc.app d x) i))
    exact congrArg (fun g => Part.ofSigma (g.app d x)) (hσ i).symm
  exact ⟨φ, fun l hl => by rw [← SSet.horn.ι_ι k l hl, Category.assoc, hφ, ha.ι_desc]⟩

end FurtherNotions.ObjectFam

/-! ### Coproducts -/

namespace FurtherNotions.ObjectFam

open SSet CoherentNerve InfinityCat

variable {C : Type 1} [Category.{0} C] [SimplicialCategory C] {X Y Z : ObjectFam C}
  {d d' : SimplexCategoryᵒᵖ}

/-- The morphisms `inc` exhibit `S` as a coproduct for the enrichment in simplicial sets. -/
def IsCoproduct {ι : Type} {M : ι → C} {S : C} (inc : ∀ i, M i ⟶ S) : Prop :=
  ∀ (Z : C) (d : SimplexCategoryᵒᵖ),
    Function.Bijective fun (x : (sHom S Z).obj d) i => sComp (constSimplex (inc i) d) x

/-- A constant simplex on a member that is sent to a member. -/
theorem constSimplex_apply {e : X ⟶ Y} {i : Fin X.card} {j : Fin Y.card} {f : X.mem i ⟶ Y.mem j}
    (hf : (show (homSpace X Y) _⦋0⦌ from e) i = some ⟨j, homEquiv' _ _ f⟩)
    (d : SimplexCategoryᵒᵖ) :
    (show (homSpace X Y).obj d from constSimplex e d) i = some ⟨j, constSimplex f d⟩ := by
  change Part.map (d.unop.const ⦋0⦌ 0).op ((show (homSpace X Y) _⦋0⦌ from homEquiv' X Y e) i) = _
  rw [homEquiv'_eq]
  rw [hf]
  rfl

/-- A constant simplex on a member that is discarded. -/
theorem constSimplex_apply_none {e : X ⟶ Y} {i : Fin X.card}
    (hf : (show (homSpace X Y) _⦋0⦌ from e) i = none) (d : SimplexCategoryᵒᵖ) :
    (show (homSpace X Y).obj d from constSimplex e d) i = none := by
  change Part.map (d.unop.const ⦋0⦌ 0).op ((show (homSpace X Y) _⦋0⦌ from homEquiv' X Y e) i) = _
  rw [homEquiv'_eq]
  rw [hf]
  rfl

/-- A composite on a member that is sent to a member. -/
theorem sComp_apply {x : (sHom X Y).obj d} (y : (sHom Y Z).obj d) {i : Fin X.card}
    {j : Fin Y.card} {f : (sHom (X.mem i) (Y.mem j)).obj d}
    (hf : (show (homSpace X Y).obj d from x) i = some ⟨j, f⟩) :
    (show (homSpace X Z).obj d from sComp x y) i =
      Option.map (fun q => ⟨q.1, sComp f q.2⟩) ((show (homSpace Y Z).obj d from y) j) := by
  change Part.comp ((show (homSpace X Y).obj d from x) i) (show (homSpace Y Z).obj d from y) = _
  rw [hf]
  rfl

/-- A composite on a member that is discarded. -/
theorem sComp_apply_none {x : (sHom X Y).obj d} (y : (sHom Y Z).obj d) {i : Fin X.card}
    (hf : (show (homSpace X Y).obj d from x) i = none) :
    (show (homSpace X Z).obj d from sComp x y) i = none := by
  change Part.comp ((show (homSpace X Y).obj d from x) i) (show (homSpace Y Z).obj d from y) = _
  rw [hf]
  rfl

/-- A morphism of families that exhibits each member of its target as the coproduct of the
members sent to it is strictly coCartesian. -/
theorem isStrictlyCoCartesian_of_isCoproduct (e : X ⟶ Y) {α : Fin X.card → Option (Fin Y.card)}
    (hα : index (d := op ⦋0⦌) e = α)
    (inc : ∀ (j : Fin Y.card) (i : {i // α i = some j}), X.mem i ⟶ Y.mem j)
    (he : ∀ j i, (show (homSpace X Y) _⦋0⦌ from e) i.1 = some ⟨j, homEquiv' _ _ (inc j i)⟩)
    (h : ∀ j, IsCoproduct (inc j)) : IsStrictlyCoCartesian indexFunctor e := by
  subst hα
  intro Z β d x hx
  rw [over_iff] at hx
  let x' : ∀ i, Part X Z i d := x
  have hx' : ∀ i, Option.map Sigma.fst (x' i) = (index (d := op ⦋0⦌) e i).bind β :=
    fun i => congrFun hx i
  have key : ∀ j, ∃! p : Part Y Z j d, Option.map Sigma.fst p = β j ∧
      ∀ i : {i // index (d := op ⦋0⦌) e i = some j},
        Option.map (fun q => (⟨q.1, sComp (constSimplex (inc j i) d) q.2⟩ :
          Σ k : Fin Z.card, (sHom (X.mem i.1) (Z.mem k)).obj d)) p = x' i := by
    intro j
    have hi : ∀ i : {i // index (d := op ⦋0⦌) e i = some j},
        Option.map Sigma.fst (x' i) = β j := fun i => (hx' i).trans (by rw [i.2]; rfl)
    rcases hk : β j with _ | k
    · refine ⟨none, ⟨rfl, fun i => ?_⟩, fun p hp => Option.map_eq_none_iff.1 hp.1⟩
      exact (Option.map_eq_none_iff.1 ((hi i).trans hk)).symm
    · have hex : ∀ i : {i // index (d := op ⦋0⦌) e i = some j},
          ∃ z : (sHom (X.mem i.1) (Z.mem k)).obj d, x' i = some ⟨k, z⟩ := fun i => by
        obtain ⟨⟨k', z⟩, h1, h2⟩ := Option.map_eq_some_iff.1 ((hi i).trans hk)
        obtain rfl : k' = k := h2
        exact ⟨z, h1⟩
      choose z hz using hex
      obtain ⟨y, hy⟩ := (h j (Z.mem k) d).2 z
      refine ⟨some ⟨k, y⟩, ⟨rfl, fun i => ?_⟩, fun p hp => ?_⟩
      · rw [hz]
        exact congrArg (fun w => some (⟨k, w⟩ : Σ k, (sHom (X.mem i.1) (Z.mem k)).obj d))
          (congrFun hy i)
      · obtain ⟨⟨k', y'⟩, rfl, h2⟩ := Option.map_eq_some_iff.1 hp.1
        obtain rfl : k' = k := h2
        refine congrArg (fun w => some (⟨k', w⟩ : Σ k, (sHom (Y.mem j) (Z.mem k)).obj d))
          ((h j (Z.mem k') d).1 (funext fun i => ?_))
        have h3 := (hp.2 i).trans (hz i)
        exact (eq_of_heq (Sigma.mk.inj (Option.some.inj h3)).2).trans (congrFun hy i).symm
  choose y hy hyu using key
  have hcase : ∀ i, (show (homSpace X Y) _⦋0⦌ from e) i = none ∨
      ∃ j, index (d := op ⦋0⦌) e i = some j := fun i => by
    rcases hi : (show (homSpace X Y) _⦋0⦌ from e) i with _ | ⟨j, f⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, congrArg (Option.map Sigma.fst) hi⟩
  refine ⟨y, ⟨(over_iff β _).2 (funext fun j => (hy j).1), ?_⟩, fun y' ⟨hy', hxy⟩ => ?_⟩
  · refine funext fun i => ?_
    rcases hcase i with hi | ⟨j, hj⟩
    · refine (sComp_apply_none y (constSimplex_apply_none hi d)).trans ?_
      have h1 := hx' i
      rw [show index (d := op ⦋0⦌) e i = none from congrArg (Option.map Sigma.fst) hi] at h1
      exact (Option.map_eq_none_iff.1 h1).symm
    · exact (sComp_apply y (constSimplex_apply (he j ⟨i, hj⟩) d)).trans ((hy j).2 ⟨i, hj⟩)
  · rw [over_iff] at hy'
    refine funext fun j => hyu j _ ⟨congrFun hy' j, fun i => ?_⟩
    exact (sComp_apply y' (constSimplex_apply (he j i) d)).symm.trans (congrFun hxy i.1)

/-- The edge of a morphism of families. -/
def edge (f : X ⟶ Y) : (objectFamNerve C) _⦋1⦌ :=
  (ofNerve (ObjectFam C)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The edge of a morphism starts at its source. -/
theorem δ_one_edge (f : X ⟶ Y) : (objectFamNerve C).δ 1 (edge f) = CoherentNerve.vertexOf X :=
  (SSet.δ_naturality_apply (ofNerve (ObjectFam C)) (n := 0) 1 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg ((ofNerve (ObjectFam C)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The edge of a morphism ends at its target. -/
theorem δ_zero_edge (f : X ⟶ Y) : (objectFamNerve C).δ 0 (edge f) = CoherentNerve.vertexOf Y :=
  (SSet.δ_naturality_apply (ofNerve (ObjectFam C)) (n := 0) 0 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg ((ofNerve (ObjectFam C)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The edge of a morphism that exhibits each member of its target as the coproduct of the
members sent to it is coCartesian. -/
theorem isCoCartesianEdge_of_isCoproduct [∀ A B : C, KanComplex (sHom A B)] (e : X ⟶ Y)
    {α : Fin X.card → Option (Fin Y.card)} (hα : index (d := op ⦋0⦌) e = α)
    (inc : ∀ (j : Fin Y.card) (i : {i // α i = some j}), X.mem i ⟶ Y.mem j)
    (he : ∀ j i, (show (homSpace X Y) _⦋0⦌ from e) i.1 = some ⟨j, homEquiv' _ _ (inc j i)⟩)
    (h : ∀ j, IsCoproduct (inc j)) :
    IsCoCartesianEdge (objectFamNerve.proj C) (edge e) :=
  isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor isConstantOnEdges_indexFunctor
    (objectFamNerve.proj C) (fun _ _ => rfl) _ (isStrictlyCoCartesian_of_isCoproduct e hα inc he h)

/-- The edge of a morphism lies over its index map. -/
theorem proj_app_edge (e : X ⟶ Y) {α : Fin X.card → Option (Fin Y.card)}
    (hα : index (d := op ⦋0⦌) e = α) : (objectFamNerve.proj C).app _ (edge e) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.card) (X₁ := FinPtd.of Y.card) α :=
  (toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor e).trans
    (congrArg (ComposableArrows.mk₁ (X₀ := FinPtd.of X.card) (X₁ := FinPtd.of Y.card)) hα)

/-- Morphisms of the members over a map of index sets are a morphism of families. -/
theorem exists_hom (X Y : ObjectFam C) (α : Fin X.card → Option (Fin Y.card))
    (f : ∀ (j : Fin Y.card) (i : {i // α i = some j}), X.mem i ⟶ Y.mem j) :
    ∃ e : X ⟶ Y, index (d := op ⦋0⦌) e = α ∧ ∀ j i,
      (show (homSpace X Y) _⦋0⦌ from e) i.1 = some ⟨j, homEquiv' _ _ (f j i)⟩ := by
  have hex : ∀ i, ∃ p : Part X Y i (op ⦋0⦌), Option.map Sigma.fst p = α i ∧
      ∀ j (h : α i = some j), p = some ⟨j, homEquiv' _ _ (f j ⟨i, h⟩)⟩ := fun i => by
    obtain h | ⟨j, h⟩ := Option.eq_none_or_eq_some (α i)
    · exact ⟨none, h.symm, fun j h' => nomatch h.symm.trans h'⟩
    · refine ⟨some ⟨j, homEquiv' _ _ (f j ⟨i, h⟩)⟩, h.symm, fun k hk => ?_⟩
      obtain rfl : j = k := Option.some.inj (h.symm.trans hk)
      rfl
  choose e he₁ he₂ using hex
  exact ⟨e, funext he₁, fun j i => he₂ i.1 j i.2⟩

variable (C) in
/-- Every finite family of objects has a coproduct for the enrichment in simplicial sets. -/
def HasFiniteCoproducts : Prop :=
  ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S), IsCoproduct inc

/-- Finite families of objects are a coCartesian fibration over pointed finite sets, when finite
coproducts exist for the enrichment and the mapping objects are Kan complexes. -/
theorem isCoCartesianFibration_proj [∀ A B : C, KanComplex (sHom A B)]
    (hC : HasFiniteCoproducts C) : IsCoCartesianFibration (objectFamNerve.proj C) := by
  have : Quasicategory (objectFamNerve C) :=
    inferInstanceAs (Quasicategory (SimplicialNerve (ObjectFam C)))
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  have hf' : NFin.δ 1 f = NFin.pt X.card := hf.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose S inc hinc using fun j : Fin l =>
    hC {i // α i = some j} fun i => X.mem i.1
  obtain ⟨e, he, hj⟩ := exists_hom X ⟨l, S⟩ α inc
  exact ⟨edge e, δ_one_edge e, proj_app_edge e he,
    isCoCartesianEdge_of_isCoproduct e he inc hj hinc⟩

end FurtherNotions.ObjectFam

end
