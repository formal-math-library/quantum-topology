/-
Configurations with paths from their values, and the mapping path fibration.
-/
import Canon.Published2.SimplicialPathFibration
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations

/-!
# Configurations with a path are a mapping path space

The proofs enlarge configurations with values in a Kan complex by a path that starts at the value.
Officially this is the mapping path space of the map that sends a configuration to its value.

## Main results

* `Published2.Links.TangleGeneral.withPaths_eq`: the spaces agree;
* `Published2.Links.TangleGeneral.pathEndValue_eq`: so do the maps to the end of the path;
* `Published2.Links.TangleGeneral.withConstPaths_eq`: so do the inclusions by constant paths.
-/

noncomputable section

open CategoryTheory
open TangleGeneral.Glued (pathEndValue withConstPaths withPaths)

namespace Published2.Links.TangleGeneral

variable {Y M : SSet.{0}} (β : Y ⟶ M)

/-- **Configurations with a path are the mapping path space of the value**, for every map of
simplicial sets as value. -/
theorem withPaths_eq : withPaths β = SimplicialPathFibration.space β :=
  rfl

/-- **The end of the path is the official path fibration.** -/
theorem pathEndValue_eq : pathEndValue β = SimplicialPathFibration.endPoint β :=
  rfl

/-- **Configurations with their constant paths are the official inclusion.** -/
theorem withConstPaths_eq : withConstPaths β = SimplicialPathFibration.constPaths β :=
  rfl

end Published2.Links.TangleGeneral
