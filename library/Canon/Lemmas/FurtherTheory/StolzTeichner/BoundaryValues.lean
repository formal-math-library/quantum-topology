import Canon.FurtherTheory.StolzTeichner.HarmonicSpinor
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermPullback

/-!
# Boundary values of harmonic spinors

## Main definitions

* `FurtherTheory.Collar.boundaryValues`: the span of the boundary values on the core of a collar of
  the harmonic spinors near the core.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{u}}

/-- The span of the boundary values of harmonic spinors near the core of a collar. -/
def Collar.boundaryValues (Y : Collar S) : Submodule ℂ (Y.core.oddFunctions ⊤) :=
  .span ℂ {b | ∃ U : Opens (Bordism.refl Y).surface.total.space, (Bordism.refl Y).core ⊆ U ∧
    ∃ a ∈ harmonicSpinors (Bordism.refl Y).surface U,
      ((Bordism.refl Y).incoming.comp Y.inclGerm).IsPullback a b.1}

end FurtherTheory

end
