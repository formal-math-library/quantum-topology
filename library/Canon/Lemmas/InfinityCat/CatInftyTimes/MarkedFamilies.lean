import Canon.Lemmas.Checks.InfinityCat.NaturalMarking
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentBottomMap

/-!
# The Cartesian operad is the operadic nerve of marked simplicial sets

Lurie defines the Cartesian symmetric monoidal infinity-category of infinity-categories with
marked simplicial sets: an object of the simplicial category of operators is a finite family of
fibrant marked simplicial sets, that is of infinity-categories marked at their equivalences, and a
simplex of the mapping space from `(X_i)` to `(Y_j)` is a map `α` of pointed finite sets together
with, for every `j`, a simplex of the mapping space of marked simplicial sets from the product of
the `X_i` with `α i = j` to `Y_j`.  Its homotopy coherent nerve is isomorphic to
`InfinityCat.CatInftyTimes`, where the mapping spaces are cores of infinity-categories of functors.

## Main definitions

* `InfinityCat.MarkedCatFamily`: the simplicial category of operators of marked simplicial sets,
  with `InfinityCat.MarkedCatFamily.proj` from its coherent nerve to `N(Fin_*)`.

## Main results

* `InfinityCat.CatInftyTimes.exists_iso_markedCatFamily`: the two coherent nerves are isomorphic
  over `N(Fin_*)`, by an isomorphism that keeps the objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet Checks.NaturalMarking

namespace InfinityCat

/-- The product of infinity-categories, marked at its equivalences, is their product as marked
simplicial sets: an edge is marked exactly when its components are. -/
theorem mem_marked_natural_piSSet_iff {ι : Type} {X : ι → SSet.{u}} {e : piSSet X _⦋1⦌} :
    e ∈ (natural (piSSet X)).marked ↔ ∀ i, e i ∈ (natural (X i)).marked :=
  ⟨fun h i => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (IsInvertibleEdge.map (show IsInvertibleEdge (Edge.mk' e) from h) (piSSetProj i)),
    fun h => IsInvertibleEdge.of_pi fun i => isInvertibleEdge_of_edge_eq rfl
      (show IsInvertibleEdge (Edge.mk' (e i)) from h i)⟩

section SigmaPi

variable {A J : Type} {F G : A → J → SSet.{u}}

/-- The disjoint union over `a` of the products over `j` of simplicial sets `F a j`. -/
def sigmaPi (F : A → J → SSet.{u}) : SSet.{u} where
  obj d := Σ a, ∀ j, (F a j).obj d
  map g := ↾fun s => ⟨s.1, fun j => (F s.1 j).map g (s.2 j)⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j => (F s.1 j).map_id_apply d (s.2 j))
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j => (F s.1 j).map_comp_apply g h (s.2 j))

/-- Isomorphisms of the members give one of the disjoint unions of products. -/
def sigmaPiIso (e : ∀ a j, F a j ≅ G a j) : sigmaPi F ≅ sigmaPi G where
  hom :=
    { app d := ↾fun s => ⟨s.1, fun j => (e s.1 j).hom.app d (s.2 j)⟩
      naturality d d' g := by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine Sigma.ext rfl ?_
        exact heq_of_eq (funext fun j => NatTrans.naturality_apply (e s.1 j).hom g (s.2 j)) }
  inv :=
    { app d := ↾fun s => ⟨s.1, fun j => (e s.1 j).inv.app d (s.2 j)⟩
      naturality d d' g := by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine Sigma.ext rfl ?_
        exact heq_of_eq (funext fun j => NatTrans.naturality_apply (e s.1 j).inv g (s.2 j)) }
  hom_inv_id := by
    ext d s
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j => ((e s.1 j).app d).toEquiv.symm_apply_apply (s.2 j))
  inv_hom_id := by
    ext d s
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j => ((e s.1 j).app d).toEquiv.apply_symm_apply (s.2 j))

end SigmaPi

/-- The finite families of infinity-categories, each marked at its equivalences: these are the
fibrant objects of the category of operators of marked simplicial sets. -/
def MarkedCatFamily : Type (u + 1) :=
  CatFamily.{u}

namespace MarkedCatFamily

/-- The mapping space of two families of marked simplicial sets: a map `α` of pointed finite sets
together with, for every `j`, a simplex of the mapping space of marked simplicial sets from the
product of the members that `α` sends to `j` to the member `j`. -/
def mapObj (X Y : CatFamily.{u}) : SSet.{u} :=
  sigmaPi fun (α : Fin X.card → Option (Fin Y.card)) j =>
    Marked.mapSharp (natural (X.inputs α j)) (natural (Y.member j))

/-- The mapping spaces of marked simplicial sets are the cores of the infinity-categories of
functors. -/
noncomputable def mapIso (X Y : CatFamily.{u}) : mapObj X Y ≅ CatFamily.mapObj X Y :=
  sigmaPiIso fun α j => mapSharpIso (X.inputs α j) (Y.member j)

variable {X Y Z : CatFamily.{u}} {n : SimplexCategoryᵒᵖ}

/-- The composite of two simplices of mapping spaces, with index `k`: the first maps are applied to
the members and a point of the simplex, and the second one to their values and the same point. -/
def compHom (s : (mapObj X Y).obj n) (t : (mapObj Y Z).obj n) (k : Fin Z.card) :
    X.inputs (CatFamily.compIndex s.1 t.1) k ⊗ SSet.stdSimplex.obj n.unop ⟶ Z.member k :=
  lift (piSSetLift fun p : {j : Fin Y.card // t.1 j = some k} =>
    (CatFamily.restrictInputs X s.1 t.1 k p ▷ SSet.stdSimplex.obj n.unop) ≫ (s.2 p.1).1.hom)
    (snd _ _) ≫ (t.2 k).1.hom

/-- A map out of a product with a simplex that takes marked edges, paired with any edges of the
simplex, to marked edges is a simplex of the mapping space. -/
def ofHom {A B : SSet.{u}} (h : A ⊗ SSet.stdSimplex.obj n.unop ⟶ B)
    (hh : ∀ e, e.1 ∈ (natural A).marked → h.app (op ⦋1⦌) e ∈ (natural B).marked) :
    (Marked.mapSharp (natural A) (natural B)).obj n :=
  ⟨⟨h, fun e he => hh e he.1⟩, fun _ e he => hh (e.1, _) he⟩

/-- The edges of a simplex of a mapping space of infinity-categories take equivalences to
equivalences. -/
theorem apply_mem_marked {A B : SSet.{u}} [Quasicategory B]
    (σ : (Marked.mapSharp (natural A) (natural B)).obj n)
    (e : (A ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) _⦋1⦌) (he : e.1 ∈ (natural A).marked) :
    σ.1.hom.app (op ⦋1⦌) e ∈ (natural B).marked :=
  (simplexEquiv_mem_core_iff _).1 (simplexEquiv_mem_core σ) e he

/-- Composites take marked edges to marked edges. -/
theorem compHom_mem_marked (s : (mapObj X Y).obj n) (t : (mapObj Y Z).obj n) (k : Fin Z.card)
    (e : (X.inputs (CatFamily.compIndex s.1 t.1) k ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) _⦋1⦌)
    (he : e.1 ∈ (natural (X.inputs (CatFamily.compIndex s.1 t.1) k)).marked) :
    (compHom s t k).app (op ⦋1⦌) e ∈ (natural (Z.member k)).marked :=
  apply_mem_marked (t.2 k) _ (mem_marked_natural_piSSet_iff.2 fun p => apply_mem_marked (s.2 p.1)
    ((CatFamily.restrictInputs X s.1 t.1 k p).app _ e.1, e.2)
    (mem_marked_natural_piSSet_iff.2 fun _ => mem_marked_natural_piSSet_iff.1 he _))

/-- The composition of the simplicial category of operators of marked simplicial sets. -/
def mapComp (X Y Z : CatFamily.{u}) : mapObj X Y ⊗ mapObj Y Z ⟶ mapObj X Z where
  app d := ↾fun st => ⟨CatFamily.compIndex st.1.1 st.2.1, fun k =>
    ofHom (compHom st.1 st.2 k) (compHom_mem_marked st.1 st.2 k)⟩
  naturality d d' g := by
    ext ⟨s, t⟩
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun k => Subtype.ext (Marked.Hom.ext rfl))

/-- The identities of the simplicial category of operators of marked simplicial sets: the
projections. -/
def mapId (X : CatFamily.{u}) : 𝟙_ SSet.{u} ⟶ mapObj X X :=
  (SSet.unitHomEquiv _).symm ⟨fun i => some i, fun j => ofHom (fst _ _ ≫
    piSSetProj (X := fun i : {i : Fin X.card // some i = some j} => X.member i.1) ⟨j, rfl⟩)
      fun _ he => mem_marked_natural_piSSet_iff.1 he ⟨j, rfl⟩⟩

/-- The comparison with cores is compatible with composition. -/
theorem mapComp_mapIso (X Y Z : CatFamily.{u}) :
    mapComp X Y Z ≫ (mapIso X Z).hom =
      ((mapIso X Y).hom ⊗ₘ (mapIso Y Z).hom) ≫ CatFamily.mapComp X Y Z := by
  ext d ⟨s, t⟩
  exact CatFamily.mapObj_ext rfl fun k c f x => rfl

/-- The comparison with cores is compatible with identities. -/
theorem mapId_mapIso (X : CatFamily.{u}) :
    mapId X ≫ (mapIso X X).hom = CatFamily.mapId X := by
  ext d ⟨s, t⟩
  exact CatFamily.mapObj_ext rfl fun k c f x => rfl

/-- The simplicial sets of marked maps of families, with their composition. -/
noncomputable instance enrichedCategory : EnrichedCategory SSet.{u} MarkedCatFamily.{u} where
  Hom := mapObj
  id := mapId
  comp := mapComp
  id_comp X Y := by
    ext d s
    exact ((mapIso X Y).app d).toEquiv.injective (CatFamily.mapObj_ext rfl fun _ _ _ _ => rfl)
  comp_id X Y := by
    ext d s
    exact ((mapIso X Y).app d).toEquiv.injective
      (CatFamily.mapObj_ext (funext fun i => Option.bind_fun_some (s.1 i)) fun _ _ _ _ => rfl)
  assoc W X Y Z := by
    ext d ⟨r, s, t⟩
    exact ((mapIso W Z).app d).toEquiv.injective
      (CatFamily.mapObj_ext (CatFamily.compIndex_assoc r.1 s.1 t.1) fun _ _ _ _ => rfl)

/-- The category of operators of marked simplicial sets: a morphism is a vertex of the mapping
space. -/
noncomputable instance category : Category.{u} MarkedCatFamily.{u} where
  Hom X Y := (mapObj X Y) _⦋0⦌
  id X := (mapId X).app (op ⦋0⦌) PUnit.unit
  comp f g := (mapComp _ _ _).app (op ⦋0⦌) (f, g)
  id_comp {X Y} f := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.id_comp (V := SSet.{u}) X Y) (op ⦋0⦌)) f
  comp_id {X Y} f := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.comp_id (V := SSet.{u}) X Y) (op ⦋0⦌)) f
  assoc {W X Y Z} f g h := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.assoc (V := SSet.{u}) W X Y Z) (op ⦋0⦌))
      (show (mapObj W X ⊗ (mapObj X Y ⊗ mapObj Y Z) : SSet.{u}).obj (op ⦋0⦌) from (f, g, h))

/-- The mapping spaces make the category of operators a simplicial category. -/
noncomputable instance simplicialCategory : SimplicialCategory MarkedCatFamily.{u} where
  toEnrichedCategory := enrichedCategory
  homEquiv {X Y} := (SSet.unitHomEquiv (mapObj X Y)).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).injective rfl
  homEquiv_comp _ _ := (SSet.unitHomEquiv _).injective rfl

/-- The comparison with cores as a simplicial functor. -/
noncomputable def toCat : EnrichedFunctor SSet.{u} MarkedCatFamily.{u} CatFamily.{u} where
  obj X := X
  map X Y := (mapIso X Y).hom
  map_id X := mapId_mapIso X
  map_comp X Y Z := mapComp_mapIso X Y Z

/-- The inverse of the comparison with cores, a simplicial functor. -/
noncomputable def ofCat : EnrichedFunctor SSet.{u} CatFamily.{u} MarkedCatFamily.{u} where
  obj X := X
  map X Y := (mapIso X Y).inv
  map_id X := (Iso.comp_inv_eq _).2 (mapId_mapIso X).symm
  map_comp X Y Z := by
    change CatFamily.mapComp X Y Z ≫ (mapIso X Z).inv =
      ((mapIso X Y).inv ⊗ₘ (mapIso Y Z).inv) ≫ mapComp X Y Z
    rw [Iso.comp_inv_eq, Category.assoc, mapComp_mapIso, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The isomorphism of coherent nerves given by the comparison with cores. -/
noncomputable def nerveIso : SimplicialNerve MarkedCatFamily.{u} ≅ CatInftyTimes.{u} where
  hom := CoherentNerve.mapOfEnriched toCat
  inv := CoherentNerve.mapOfEnriched ofCat
  hom_inv_id := by
    refine (CoherentNerve.mapOfEnriched_comp toCat ofCat).symm.trans
      (Eq.trans (congrArg _ ?_) CoherentNerve.mapOfEnriched_id)
    refine CoherentNerve.enrichedFunctor_ext_of_sigma fun X Y d s => ?_
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (((mapIso X Y).app d).toEquiv.symm_apply_apply s))))
  inv_hom_id := by
    refine (CoherentNerve.mapOfEnriched_comp ofCat toCat).symm.trans
      (Eq.trans (congrArg _ ?_) CoherentNerve.mapOfEnriched_id)
    refine CoherentNerve.enrichedFunctor_ext_of_sigma fun X Y d s => ?_
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (((mapIso X Y).app d).toEquiv.apply_symm_apply s))))

/-- The functor to pointed finite sets that keeps the index sets and the maps between them. -/
def indexFunctor : MarkedCatFamily.{u} ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of (CatFamily.card X)
  map f := f.1

/-- The two ends of an edge of a mapping space have the same map of pointed finite sets. -/
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges indexFunctor.{u} := fun X Y e => by
  have h (i : Fin 2) : indexFunctor.map ((homEquiv' X Y).symm ((sHom X Y).δ i e)) = e.1 := rfl
  exact (h 1).trans (h 0).symm

/-- The operadic nerve of marked simplicial sets lies over the nerve of pointed finite sets. -/
noncomputable def proj : SimplicialNerve MarkedCatFamily.{u} ⟶ NFin.{u + 1} where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_indexFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_indexFunctor g.unop S

end MarkedCatFamily

/-- **The Cartesian operad is the operadic nerve of marked simplicial sets**: the coherent nerve of
the simplicial category of finite families of infinity-categories, marked at their equivalences,
whose mapping spaces are those of marked simplicial sets, is isomorphic to it over `N(Fin_*)`, by an
isomorphism that keeps the objects. -/
theorem CatInftyTimes.exists_iso_markedCatFamily :
    ∃ e : SimplicialNerve MarkedCatFamily.{u} ≅ CatInftyTimes.{u},
      e.hom ≫ CatInftyTimes.proj = MarkedCatFamily.proj ∧ ∀ X : MarkedCatFamily.{u},
        e.hom.app _ (CoherentNerve.vertexOf X) =
          CoherentNerve.vertexOf (MarkedCatFamily.toCat.obj X) := by
  refine ⟨MarkedCatFamily.nerveIso, ?_,
    fun X => CoherentNerve.mapOfEnriched_vertexOf MarkedCatFamily.toCat X⟩
  ext d S
  rfl

end InfinityCat
