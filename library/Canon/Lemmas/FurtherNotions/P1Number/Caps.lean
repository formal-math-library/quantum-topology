/-
Surfaces with p₁-structure bound.
-/
import Canon.Lemmas.FurtherTheory.SurfaceBounds
import Canon.Lemmas.FurtherNotions.P1Number.GivenEnds

/-!
# Surfaces with p₁-structure bound

Every closed oriented surface bounds, and a p₁-structure extends from the ends of a bordism, so
every surface with p₁-structure bounds on either side.

## Main results

* `FurtherNotions.P1.nonempty_p1Cobordism_of_isEmpty`: the surface as an outgoing end.
* `FurtherNotions.P1.nonempty_p1Cobordism_to_isEmpty`: the surface as an incoming end.
-/

open BordismB

namespace FurtherNotions.P1

/-- **Every surface with p₁-structure bounds**, as an outgoing end. -/
theorem nonempty_p1Cobordism_of_isEmpty {O S : P1Surface}
    (hO : O.manifold = ClosedOrientedManifold.empty 2) : Nonempty (P1Cobordism O S) := by
  obtain ⟨W⟩ := FurtherTheory.SurfaceBounds.nonempty_bordism S.manifold
  obtain ⟨X, -⟩ := exists_p1Cobordism (M := O) (N := S) (hO ▸ W)
  exact ⟨X⟩

/-- **Every surface with p₁-structure bounds**, as an incoming end. -/
theorem nonempty_p1Cobordism_to_isEmpty {O S : P1Surface}
    (hO : O.manifold = ClosedOrientedManifold.empty 2) : Nonempty (P1Cobordism S O) := by
  obtain ⟨W⟩ := nonempty_bordism_symm
    (FurtherTheory.SurfaceBounds.nonempty_bordism S.manifold)
  obtain ⟨X, -⟩ := exists_p1Cobordism (M := S) (N := O) (hO ▸ W)
  exact ⟨X⟩

end FurtherNotions.P1
