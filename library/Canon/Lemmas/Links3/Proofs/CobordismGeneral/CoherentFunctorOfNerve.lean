import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.CoherentFunctorOfNerve
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentFunctor
import Canon.Published3.HomotopyCoherent.Nerve

/-!
# Coherent functors from maps into a coherent nerve

In the proofs a map from the nerve of a category to the coherent nerve of the diagrams of simplicial
sets on `I` gives a coherent functor.  It is the official homotopy coherent diagram of this map,
when diagrams of simplicial sets are read as simplicial objects in the functors from `I` to sets.

## Main results

* `Published3.Links.CoherentFunctor.equiv_ofNerve`: the two constructions agree.
-/

open CategoryTheory SimplicialCategory

namespace Published3.Links.CoherentFunctor

open CobordismGeneral.Localisation (bigNerve)
open CobordismGeneral.CoherentLimits (castHom)
open CobordismGeneral.Models (SpaceDiagram evalSimplex evalSimplex_map evalSimplex_natural)

variable {P I : Type} [SmallCategory P] [SmallCategory I]

/-- Diagrams of simplicial sets on `I` as simplicial objects in the functors from `I` to sets: a
simplex of a mapping space acts on the simplices of the values. -/
noncomputable def diagramFunctor :
    EnrichedFunctor SSet.{0} (SpaceDiagram I) (SimplicialObject (I ⥤ Type)) where
  obj X := X.diagram.flip
  map X Y := (Functor.functorHomEquiv X.diagram.flip Y.diagram.flip (sHom X Y)).symm
    { app := fun q φ =>
        { app := fun d => ↾fun a => evalSimplex φ d a
          naturality := fun d d' f => by
            ext a
            exact evalSimplex_natural φ f a }
      naturality := fun f φ => by
        ext d a
        exact evalSimplex_map φ d f a }
  map_id X := hom_ext fun _ _ _ _ _ _ => rfl
  map_comp X Y Z := hom_ext fun _ _ _ _ _ _ => rfl

/-- The value of a map to a mapping space of diagrams, when the diagrams are replaced by equal
ones. -/
theorem diagramFunctor_map_app {A : SSet.{0}} {X Y X' Y' : SpaceDiagram I} (hX : X = X')
    (hY : Y = Y') (g : A ⟶ sHom X Y) {q q' : SimplexCategoryᵒᵖ} (x : A.obj q) (φ : q ⟶ q') (d : I)
    (a : (X'.diagram.obj d).obj q') (h : sHom (diagramFunctor.obj X) (diagramFunctor.obj Y) =
      sHom (diagramFunctor.obj X') (diagramFunctor.obj Y')) :
    (Functor.HomObj.app (((g ≫ diagramFunctor.map X Y) ≫ eqToHom h).app q x) q' φ).app d a =
      evalSimplex (castHom hX hY (g.app q' (A.map φ x))) d a := by
  subst hX hY
  exact congrArg (fun φ => evalSimplex φ d a) (NatTrans.naturality_apply g φ x).symm

/-- A map from the nerve of `P` to the coherent nerve of the diagrams of simplicial sets, as a map
to the coherent nerve of the simplicial objects. -/
noncomputable def officialMap (f : bigNerve.{0} P ⟶ SimplicialNerve (SpaceDiagram I)) :
    SSet.uliftFunctor.{1}.obj (nerve P) ⟶
      SSet.uliftFunctor.{0}.obj (SimplicialNerve (SimplicialObject (I ⥤ Type))) where
  app q := ↾fun σ => ⟨EnrichedFunctor.comp SSet (f.app q (σ.down ⋙ AsSmall.up)) diagramFunctor⟩
  naturality q q' θ := by
    ext σ
    exact congrArg (fun F => ULift.up (EnrichedFunctor.comp SSet F diagramFunctor))
      (NatTrans.naturality_apply f θ (σ.down ⋙ AsSmall.up))

/-- **The coherent functor of a map of nerves** is the official homotopy coherent diagram of this
map. -/
theorem equiv_ofNerve (f : bigNerve.{0} P ⟶ SimplicialNerve (SpaceDiagram I)) :
    equiv (CobordismGeneral.CoherentLimits.CoherentFunctor.ofNerve f) =
      Published3.CoherentFunctor.ofNerve (officialMap f) := by
  refine (Published3.CoherentFunctor.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq ?_⟩
  funext n σ i j
  exact hom_ext fun q x q' φ d a => (diagramFunctor_map_app _ _ _ x φ d a _).symm

end Published3.Links.CoherentFunctor
