import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Colimits of spaces are colimits of infinity-categories

The inclusion of spaces in infinity-categories has a right adjoint, the core. So it preserves
colimits.

## Main definitions and results

* `FurtherNotions.SpacesInCat.kanToCat`, `FurtherNotions.SpacesInCat.catToKan`: the adjoint simplicial
  functors.
* `FurtherNotions.SpacesInCat.isColimitCocone_comp`
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory SSet

noncomputable section

namespace FurtherNotions.SpacesInCat

open CoherentNerve InfinityCat

instance (X Y : Kan.{u}) : KanComplex (sHom X.obj Y.obj) :=
  have := Y.property
  inferInstanceAs (KanComplex ((ihom X.obj).obj Y.obj))

/-- The inclusion of spaces in infinity-categories. -/
def kanToCat : EnrichedFunctor SSet.{u} Kan.{u} CatObj.{u} where
  obj X := (⟨X.obj, have := X.property; inferInstance⟩ : SSet.QCat.{u})
  map _ Y := Subcomplex.lift (𝟙 (sHom _ Y.obj)) (range_le_core_of_kanComplex _)
  map_id _ := (SSet.unitHomEquiv _).injective rfl
  map_comp _ _ _ := rfl

/-- The core of an infinity-category, as a space. -/
def coreKan (C : CatObj.{u}) : Kan.{u} :=
  ⟨core C.carrier, kanComplex_core_of_innerHorns C.carrier⟩

/-- The evaluation of maps. -/
def evaluation (A B : SSet.{u}) : A ⊗ sHom A B ⟶ B where
  app c := ↾fun z => CatFamily.evalSimplex z.2 c (𝟙 c) z.1
  naturality c _ g := ConcreteCategory.hom_ext _ _ fun ⟨a, s⟩ =>
    ConcreteCategory.congr_hom (Functor.HomObj.naturality s g (𝟙 c)) a

/-- A simplex of the core of the maps acts on cores. -/
theorem evalSimplex_mem_core {A B : SSet.{u}} {d c : SimplexCategoryᵒᵖ} {s : (sHom A B).obj d}
    (hs : s ∈ (core (sHom A B)).obj d) (φ : d ⟶ c) {x : A.obj c} (hx : x ∈ (core A).obj c) :
    CatFamily.evalSimplex s c φ x ∈ (core B).obj c := fun e => by
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (A ⊗ sHom A B : SSet.{u}))
      (A.map e.op x, (sHom A B).map e.op ((sHom A B).map φ s)))
    (isInvertibleEdge_of_edge_eq rfl (hx e))
    (isInvertibleEdge_of_edge_eq rfl ((core (sHom A B)).map φ hs e))).map (evaluation A B))
  exact (NatTrans.naturality_apply (evaluation A B) e.op
    (show (A ⊗ sHom A B : SSet.{u}).obj c from (x, (sHom A B).map φ s))).trans
      (congrArg (fun ψ => B.map e.op (CatFamily.evalSimplex s c ψ x)) (Category.comp_id φ))

/-- The core, as a functor from infinity-categories to spaces. -/
def catToKan : EnrichedFunctor SSet.{u} CatObj.{u} Kan.{u} where
  obj := coreKan
  map _ _ :=
    { app := fun _ => ↾fun s =>
        { app := fun c φ => ↾fun x => ⟨CatFamily.evalSimplex s.1 c φ x.1,
            evalSimplex_mem_core s.2 φ x.2⟩
          naturality := fun g φ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
            (ConcreteCategory.congr_hom (Functor.HomObj.naturality s.1 g φ) x.1) }
      naturality := fun _ _ _ => rfl }
  map_id _ := (SSet.unitHomEquiv _).injective rfl
  map_comp _ _ _ := rfl

/-- A space is its core. -/
def unit (X : Kan.{u}) : X ⟶ catToKan.obj (kanToCat.obj X) :=
  have := X.property
  ObjectProperty.homMk (Subcomplex.lift (𝟙 X.obj) (range_le_core_of_kanComplex _))

/-- The inclusion of the core. -/
def counit (C : CatObj.{u}) : kanToCat.obj (catToKan.obj C) ⟶ C :=
  (core C.carrier).ι

instance (C D : CatObj.{u}) : KanComplex (sHom C D) :=
  have : Quasicategory (sHom C.carrier D.carrier) :=
    inferInstanceAs (Quasicategory ((ihom C.carrier).obj D.carrier))
  kanComplex_core_of_innerHorns (sHom C.carrier D.carrier)

/-- The inclusion of spaces in infinity-categories is left adjoint to the core. -/
theorem nonempty_adjunction : Nonempty (InfinityCat.Adjunction (C := qcat Kan.{u})
    (D := qcat CatObj.{u}) (ObjectProperty.homMk (mapOfEnriched kanToCat))
      (ObjectProperty.homMk (mapOfEnriched catToKan))) :=
  exists_adjunction kanToCat catToKan unit (fun _ _ _ _ => rfl) counit (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- **Colimits of spaces are colimits of infinity-categories.** -/
theorem isColimitCocone_comp {K : SSet.{u + 1}} {h : K ⊗ Δ[1] ⟶ SimplicialNerve Kan.{u}}
    {x : (SimplicialNerve Kan.{u}) _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ mapOfEnriched kanToCat) ((mapOfEnriched kanToCat).app _ x) :=
  nonempty_adjunction.elim fun adj => adj.isColimitCocone_comp hh

end FurtherNotions.SpacesInCat

end
