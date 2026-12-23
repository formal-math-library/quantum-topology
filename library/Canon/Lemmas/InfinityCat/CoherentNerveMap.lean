/-
Maps of operadic nerves given by continuous functors.
-/
import Canon.FactorizationHomology.SurfaceOperad

/-!
# Maps of operadic nerves

A simplicial functor gives a map of coherent nerves by composition, and a functor between
topological categories with underlying sets that is continuous on the spaces of morphisms and
compatible with the underlying sets gives such a simplicial functor on families.

## Main definitions

* `CoherentNerve.mapOfEnriched F`: the map of coherent nerves given by a simplicial functor.
* `InfinityCat.OperadicNerve.famFunctor`: the functor on families of objects.
* `InfinityCat.OperadicNerve.nerveMap`: the map of operadic nerves.
-/

universe v u u'

open CategoryTheory Simplicial MonoidalCategory

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- The map of coherent nerves that composes a simplex with a simplicial functor. -/
def mapOfEnriched (F : EnrichedFunctor SSet.{v} C D) : SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun S => S.comp SSet F
  naturality _ _ _ := rfl

end CoherentNerve

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (G : C ⥤ C') {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The image of what a morphism of families does with a member. -/
def mapComponent {X Y : Fam (G ⋙ U') hC} {i : Fin X.1} (c : Fam.Component X Y i) :
    Fam.Component (hC := hC') (U := U') ⟨X.1, fun i => G.obj (X.2 i)⟩
      ⟨Y.1, fun i => G.obj (Y.2 i)⟩ i :=
  Sum.elim (fun _ => Sum.inl PUnit.unit) (fun p => Sum.inr ⟨p.1, G.map p.2⟩) c

theorem mapComponent_eq_inr {X Y : Fam (G ⋙ U') hC} {i : Fin X.1} {c : Fam.Component X Y i}
    {j : Fin Y.1} {g : G.obj (X.2 i) ⟶ G.obj (Y.2 j)}
    (h : mapComponent (hC' := hC') G c = Sum.inr ⟨j, g⟩) :
    ∃ f : X.2 i ⟶ Y.2 j, c = Sum.inr ⟨j, f⟩ ∧ G.map f = g := by
  rcases c with c | ⟨j', f⟩
  · simp [mapComponent] at h
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, eq_of_heq hg⟩

theorem isHom_mapComponent {X Y : Fam (G ⋙ U') hC} (F : X ⟶ Y) :
    Fam.IsHom fun i => mapComponent (hC' := hC') G (F.1 i) := by
  refine ⟨fun i j g h => ?_, fun i i' j g g' hii' h h' => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mapComponent_eq_inr G h
    exact F.2.1 i j f hf
  · obtain ⟨f, hf, rfl⟩ := mapComponent_eq_inr G h
    obtain ⟨f', hf', rfl⟩ := mapComponent_eq_inr G h'
    exact F.2.2 i i' j f f' hii' hf hf'

/-- The functor on families given by a functor on objects. -/
def famFunctor : Fam (G ⋙ U') hC ⥤ Fam U' hC' where
  obj X := ⟨X.1, fun i => G.obj (X.2 i)⟩
  map F := ⟨fun i => mapComponent G (F.1 i), isHom_mapComponent G F⟩
  map_id X := Subtype.ext <| funext fun i =>
    congrArg (fun f => (Sum.inr ⟨i, f⟩ : Fam.Component (hC := hC') (U := U')
      ⟨X.1, fun i => G.obj (X.2 i)⟩ ⟨X.1, fun i => G.obj (X.2 i)⟩ i)) (G.map_id (X.2 i))
  map_comp {X Y Z} F H := Subtype.ext <| funext fun i => by
    change mapComponent G (Fam.compComponent (F.1 i) H.1) =
      Fam.compComponent (mapComponent G (F.1 i)) fun j => mapComponent G (H.1 j)
    rcases F.1 i with c | ⟨j, f⟩
    · rfl
    · simp only [Fam.compComponent, mapComponent, Sum.elim_inr]
      rcases H.1 j with c | ⟨m, g⟩
      · rfl
      · exact congrArg (fun f' => (Sum.inr ⟨m, f'⟩ : Fam.Component (hC := hC') (U := U')
          ⟨X.1, fun i => G.obj (X.2 i)⟩ ⟨Z.1, fun i => G.obj (Z.2 i)⟩ i)) (G.map_comp f g)

variable (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)

include hcont in
theorem continuous_famFunctor_map (X Y : Fam (G ⋙ U') hC) :
    Continuous fun F : X ⟶ Y => (famFunctor (hC' := hC') G).map F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp ?_ ((continuous_apply i).comp continuous_subtype_val)
  refine continuous_const.sumElim (continuous_inr.comp (continuous_sigma fun j => ?_))
  exact continuous_sigmaMk.comp (hcont _ _)

theorem toSSetMap_id (X : Fam (G ⋙ U') hC) :
    (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont X X⟩) =
    Functor.LaxMonoidal.ε TopCat.toSSet ≫
      TopCat.toSSet.map (eId TopCat ((famFunctor (hC' := hC') G).obj X)) := by
  rw [Category.assoc, ← Functor.map_comp]
  congr 2
  ext
  exact (famFunctor (hC' := hC') G).map_id X

theorem toSSetMap_comp (X Y Z : Fam (G ⋙ U') hC) :
    (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont X Z⟩) =
    (TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont X Y⟩) ⊗ₘ
        TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont Y Z⟩)) ≫
      Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
        TopCat.toSSet.map (eComp TopCat ((famFunctor (hC' := hC') G).obj X)
          ((famFunctor G).obj Y) ((famFunctor G).obj Z)) := by
  rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.map_comp]
  congr 2
  ext p
  exact (famFunctor (hC' := hC') G).map_comp p.1 p.2

/-- The map of operadic nerves given by a continuous functor compatible with the underlying
sets: a simplex is composed with the simplicial functor on families. -/
def nerveMap : OperadicNerve (G ⋙ U') hC ⟶ OperadicNerve U' hC' :=
  CoherentNerve.mapOfEnriched
    { obj := (famFunctor G).obj
      map := fun X Y => TopCat.toSSet.map
        (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont X Y⟩)
      map_id := toSSetMap_id G hcont
      map_comp := toSSetMap_comp G hcont }

end InfinityCat.OperadicNerve
