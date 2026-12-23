import Canon.Lemmas.CobordismProgram.Realization.Cylinder
import Canon.Published3.SimplicialSet.MappingCylinder

/-!
# The mapping cylinder of a map of simplicial sets

The mapping cylinder of a map of simplicial sets in the proofs is the official one, and so is the
inclusion of its free end.

## Main results

* `Published2.Links.Realization.cylinder_eq_mappingCylinder`
* `Published2.Links.Realization.start_eq_start`
-/

open CobordismProgram.Realization Published3
open CategoryTheory

namespace Published2.Links.Realization

variable {A X : SSet.{0}} (j : A ⟶ X)

/-- **Mapping cylinders.**  For every map of simplicial sets, the mapping cylinder of the proofs is
the official one. -/
theorem cylinder_eq_mappingCylinder : cylinder j = SimplicialMappingCylinder j :=
  rfl

/-- **The free end.**  For every map of simplicial sets, the inclusion of the source as the free end
of the mapping cylinder is in the proofs the official one. -/
theorem start_eq_start : cylinder.start j = SimplicialMappingCylinder.start j :=
  rfl

end Published2.Links.Realization
