/-
The unit as a half-braided object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws

/-!
# The unit as a half-braided object

* `FurtherProofs.EmergentFermions.unitBraided`: the unit with its half-braiding.
-/

universe w v u

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

/-- The unit with its half-braiding. -/
abbrev unitBraided (U : CentreUnit MD) : HalfBraided MD :=
  ⟨MD.tensorUnit.unit, U.braiding⟩

end FurtherProofs.EmergentFermions
