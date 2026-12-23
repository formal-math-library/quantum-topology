/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Triangulation.Simplex

/-!
# The boundary of signs

Signs on the top simplices of a triangulation give each face a coefficient: that of the face in
the boundary of the sum of the simplices with these signs.

## Main definitions

* `FurtherTheory.SurfaceDual.faceCoefficient`: the coefficient.
-/

noncomputable section

namespace FurtherTheory.SurfaceDual

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The coefficient of a face in the boundary of the signs. -/
def faceCoefficient (ε : T.Simplex (d + 1) → ℤˣ) (t : T.Simplex d) : ℤ :=
  ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
    if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0

end FurtherTheory.SurfaceDual

end
