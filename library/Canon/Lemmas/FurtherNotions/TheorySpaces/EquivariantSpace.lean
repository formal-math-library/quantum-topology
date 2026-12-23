import Canon.Lemmas.FurtherNotions.TheorySpaces.FamilyAction
import Canon.Lemmas.FurtherNotions.TheorySpaces.FixedPoints
import Canon.Lemmas.FurtherNotions.TheorySpaces.SingularAction

/-!
# Equivariant coherent maps of spectra of simplicial sets

The homotopy fixed points of the space of coherent maps between two spectra of simplicial sets with
an action, on which the group acts by conjugation. For the singular complexes of naive spectra this
is the space of equivariant maps. Maps into it are equivariant strict maps into a spectrum of
families.

## Main definitions

* `CobordismProgram.equivariantSpace E F`: the homotopy fixed points.
* `CobordismProgram.equivariantSpace.homEquiv K E F`: the maps into it.
-/

open CategoryTheory HigherCat FurtherNotions.TheorySpaces

noncomputable section

namespace CobordismProgram

open coherentMapsSpace

variable {G : Type} [Group G] {E E' E'' F F' F'' : Action SSet.Spectrum.{0} G}

theorem conjugationAction.map_id : map (𝟙 E) (𝟙 F) = 𝟙 _ :=
  Action.hom_ext _ _ (restriction_map_id E.V F.V)

theorem conjugationAction.map_comp (f : E' ⟶ E) (h : F ⟶ F') (f' : E'' ⟶ E') (h' : F' ⟶ F'') :
    map (f' ≫ f) (h ≫ h') = map f h ≫ map f' h' :=
  Action.hom_ext _ _ (restriction_map_comp f.hom f'.hom h.hom h'.hom)

/-- The homotopy fixed points of the space of coherent maps. -/
def equivariantSpace (E F : Action SSet.Spectrum.{0} G) : SSet.{0} :=
  (fixedPoints G).obj (conjugationAction E F)

namespace equivariantSpace

/-- The map of homotopy fixed points that equivariant maps induce. -/
def map (f : E' ⟶ E) (h : F ⟶ F') : equivariantSpace E F ⟶ equivariantSpace E' F' :=
  (fixedPoints G).map (conjugationAction.map f h)

theorem map_id : map (𝟙 E) (𝟙 F) = 𝟙 _ :=
  (congrArg (fixedPoints G).map conjugationAction.map_id).trans ((fixedPoints G).map_id _)

theorem map_comp (f : E' ⟶ E) (h : F ⟶ F') (f' : E'' ⟶ E') (h' : F' ⟶ F'') :
    map (f' ≫ f) (h ≫ h') = map f h ≫ map f' h' :=
  (congrArg (fixedPoints G).map (conjugationAction.map_comp f h f' h')).trans
    ((fixedPoints G).map_comp _ _)

/-- **Maps to the homotopy fixed points** are the equivariant strict maps to a spectrum of
families. -/
def homEquiv (K : SSet.{0}) (E F : Action SSet.Spectrum.{0} G) :
    (E ⟶ familyAction F ((universalAction G).obj K)) ≃ (K ⟶ equivariantSpace E F) :=
  familyAction.homEquiv.trans ((fixedPointsAdjunction G).homEquiv K (conjugationAction E F))

/-- The bijection is natural in the source. -/
theorem homEquiv_comp (K : SSet.{0}) (f : E' ⟶ E)
    (g : E ⟶ familyAction F ((universalAction G).obj K)) :
    homEquiv K E' F (f ≫ g) = homEquiv K E F g ≫ map f (𝟙 F) :=
  (congrArg ((fixedPointsAdjunction G).homEquiv K (conjugationAction E' F))
    (familyAction.homEquiv_comp f g)).trans
      ((fixedPointsAdjunction G).homEquiv_naturality_right _ _)

/-- The bijection is natural in the parameters. -/
theorem homEquiv_comp_map {K K' : SSet.{0}} (k : K' ⟶ K)
    (g : E ⟶ familyAction F ((universalAction G).obj K)) :
    homEquiv K' E F (g ≫ familyAction.map F ((universalAction G).map k)) = k ≫ homEquiv K E F g :=
  (congrArg ((fixedPointsAdjunction G).homEquiv K' (conjugationAction E F))
    (familyAction.homEquiv_comp_map g _)).trans
      ((fixedPointsAdjunction G).homEquiv_naturality_left _ _)

end equivariantSpace

/-- The Ω-spectra of naive spectra, with their actions. -/
def stabilisedAction (G : Type) [Group G] [TopologicalSpace G] :
    GSpectrum.{0} G ⥤ Action SSet.Spectrum.{0} G :=
  GSpectrum.toAction G ⋙ simplicialStabilisation.mapAction G

end CobordismProgram
