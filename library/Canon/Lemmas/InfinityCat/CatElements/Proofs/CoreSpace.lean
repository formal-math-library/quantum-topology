import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.CatElements.TransportValues
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentUniversalMorphisms
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The space of objects of an infinity-category

The core of an infinity-category is the space of its objects.  It is a functor from the
infinity-category of infinity-categories to that of spaces, and the point corepresents it.

See more: Lurie, *Higher topos theory*, Proposition 1.2.5.3.

## Main definitions and results

* `InfinityCat.CatObj.coreSpace`, `InfinityCat.CatInfty.coreSpace`: the functor.
* `InfinityCat.CatObj.isUniversalHom_toPoint`: the point corepresents it.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

namespace CatObj

variable {X Y : CatObj.{u}} {d c : SimplexCategoryᵒᵖ}

/-- A simplex of a mapping space carries the core to the core. -/
theorem app_mem_core (w : (sHom X Y).obj d) (θ : d ⟶ c) {x : X.carrier.obj c}
    (hx : x ∈ (core X.carrier).obj c) : w.1.app c θ x ∈ (core Y.carrier).obj c := fun e => by
  refine (isInvertibleEdge_iff_edge _).2 ?_
  have h := isInvertibleEdge_act ((sHom X Y).map (θ ≫ e.op) w)
    ((isInvertibleEdge_iff_edge _).1 (hx e))
  refine cast (congrArg Y.carrier.IsInvertibleEdge ?_) h
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (w.1.naturality e.op θ) x)
  change w.1.app _ ((θ ≫ e.op) ≫ 𝟙 _) _ = _
  rw [Category.comp_id]
  rfl

/-- The core of an infinity-category, as a simplicial functor to spaces. -/
def coreSpace : EnrichedFunctor SSet.{u} CatObj.{u}
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) where
  obj X := ⟨core X.carrier, kanComplex_core X.carrier⟩
  map X Y :=
    { app := fun d => ↾fun w =>
        { app := fun c θ => ↾fun x => ⟨w.1.app c θ x.1, app_mem_core w θ x.2⟩
          naturality := fun φ θ => by
            ext x
            refine Subtype.ext ?_
            exact ConcreteCategory.congr_hom (w.1.naturality φ θ) x.1 }
      naturality := fun _ _ _ => rfl }
  map_id X := by
    ext d ⟨⟩
    exact Functor.functorHom_ext fun c f => rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    exact Functor.functorHom_ext fun c f => rfl

/-- The map from a space with one point to the core of an infinity-category with one point. -/
def toPoint (P : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))
    (X : CatObj.{u}) [∀ c, Unique (X.carrier.obj c)] : P ⟶ coreSpace.obj X :=
  ObjectProperty.homMk
    { app := fun c => ↾fun _ => ⟨default, fun e => by
        refine isInvertibleEdge_of_edge_eq (f := Edge.id (default : X.carrier _⦋0⦌))
          (Subsingleton.elim _ _) (isInvertibleEdge_id _)⟩
      naturality := fun _ _ _ => by
        ext x
        exact Subtype.ext (Subsingleton.elim _ _) }

/-- **The point corepresents the core.** -/
theorem isUniversalHom_toPoint
    {P : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})}
    [∀ c, Unique (P.obj.obj c)] {X : CatObj.{u}} [∀ c, Unique (X.carrier.obj c)] :
    IsUniversalHom coreSpace (toPoint P X) := fun Z d => by
  have key (s : (sHom X Z).obj d) (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (x : P.obj.obj c) :
      ((sComp (constSimplex (toPoint P X) d) ((coreSpace.map X Z).app d s)).app c θ x).1 =
        s.1.app c θ default := rfl
  refine ⟨fun s t h => ?_, fun w => ?_⟩
  · refine Subtype.ext (Functor.functorHom_ext fun c θ => ?_)
    ext x
    obtain rfl := Subsingleton.elim x default
    exact ((key s c θ default).symm.trans (congrArg (fun w => (w.app c θ default).1) h)).trans
      (key t c θ default)
  · let φ : sHom P.obj (core Z.carrier : SSet.{u}) ⟶ sHom X.carrier Z.carrier :=
      { app := fun d => ↾fun w =>
          { app := fun c θ => ↾fun _ => (w.app c θ default).1
            naturality := fun φ θ => by
              ext x
              refine Eq.trans ?_ (congrArg Subtype.val
                (ConcreteCategory.congr_hom (w.naturality φ θ) default))
              refine congrArg (fun x => (w.app _ _ x).1) (Subsingleton.elim _ _) }
        naturality := fun _ _ _ => rfl }
    have := kanComplex_core Z.carrier
    have : KanComplex (sHom P.obj (core Z.carrier : SSet.{u})) :=
      inferInstanceAs (KanComplex ((ihom P.obj).obj (core Z.carrier : SSet.{u})))
    refine ⟨⟨φ.app d w, range_le_core_of_kanComplex φ _ ⟨w, rfl⟩⟩,
      Functor.functorHom_ext fun c θ => ?_⟩
    ext x
    obtain rfl := Subsingleton.elim x default
    exact Subtype.ext rfl

end CatObj

/-- The map that takes infinity-categories to the spaces of their objects. -/
def CatInfty.coreSpace : CatInfty.{u} ⟶ infinityCategoryOfSpaces.{u} :=
  mapOfEnriched CatObj.coreSpace

end InfinityCat

end
