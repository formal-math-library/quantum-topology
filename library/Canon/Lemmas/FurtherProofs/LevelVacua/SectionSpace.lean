/-
The spaces of covariantly constant sections on labelled marked surfaces.
-/
import Canon.Bordism.ModularFunctor
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections

/-!
# Section spaces of labelled marked surfaces

The labels of a labelled marked surface are weights, and with them it has the space of covariantly
constant sections of the twisted vacua, with which the spaces of a modular functor are compared.

## Main definitions

* `LevelVacua.sectionSpace`: the flat sections of a labelled marked surface.
* `LevelVacua.SectionIdentification`: identifications of the spaces of a modular
  functor with them.
-/

noncomputable section

open BordismB FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData}

/-- The covariantly constant sections of the vacua of a labelled marked surface. -/
abbrev sectionSpace (X : MarkedSurface.Labeled D.Label) :
    Submodule ℂ (FormFamily D X.label) :=
  flatSections D X.label X.toMarkedSurface.lagrangian

/-- A family of linear equivalences, one for each labelled marked surface, of the spaces of a
modular functor with the covariantly constant sections. -/
abbrev SectionIdentification (V : BordismB.ModularFunctor D.Label) : Type _ :=
  ∀ X : MarkedSurface.Labeled D.Label, V.obj X ≃ₗ[ℂ] sectionSpace X

end LevelVacua

end
