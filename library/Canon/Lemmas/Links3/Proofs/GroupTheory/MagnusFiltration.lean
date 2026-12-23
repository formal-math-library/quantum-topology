import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Level
import Canon.Published3.GroupTheory.MagnusFiltration

/-!
# Units that are `1` up to a degree

In the tower of truncated units of power series in noncommuting variables, the units that are `1` up
to degree `n` are the term of index `n + 1` of the Magnus filtration.
-/

namespace Published3.Links.MagnusFiltration

/-- The units that are `1` up to degree `n` form the term of index `n + 1` of the Magnus
filtration. -/
theorem truncKer_eq_magnusFiltration (Λ : Type*) (n : ℕ) :
    Manifold3.CyclicSurgery.Tower.truncKer Λ n =
      magnusFiltration (FreeAlgebra.gradedPart ℚ Λ) (n + 1) :=
  rfl

end Published3.Links.MagnusFiltration
