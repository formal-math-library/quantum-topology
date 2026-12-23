/-
The rest of the boundary of a manifold.
-/
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts
import Canon.StatementNotions.PLCollar

/-!
# The rest of the boundary

The closure of the complement of a part of the boundary of a compact piecewise-linear manifold is
again a manifold; every manifold embedded onto it is homeomorphic to it.

## Main results

* `FurtherNotions.BoundaryParts.exists_homeo_rest`
-/

open PLBlob PLTopology Set

namespace FurtherNotions.BoundaryParts

variable {k : ℕ} {M : Manifold (k + 1)} {Y R : Manifold k}

/-- An embedding onto the closure of the complement of a part of the boundary is the inclusion of
the rest of the boundary, up to a homeomorphism. -/
theorem exists_homeo_rest (p : BoundaryPart M Y) {r : R → M.boundary} (hr : IsPL r)
    (hri : Function.Injective r) (h : range r = closure (range p.incl)ᶜ) :
    ∃ e : R.Homeo p.rest, ∀ x, p.restIncl (e x) = r x := by
  rw [← p.range_restIncl] at h
  obtain ⟨g, hg, hgr⟩ := exists_lift p.isPL_restIncl p.restIncl_injective hr fun x =>
    h.subset ⟨x, rfl⟩
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hg ⟨fun x y hxy => hri
    ((hgr x).symm.trans ((congrArg _ hxy).trans (hgr y))), fun y =>
      (h.superset ⟨y, rfl⟩).imp fun x hx => p.restIncl_injective ((hgr x).trans hx)⟩
  exact ⟨e, hgr⟩

end FurtherNotions.BoundaryParts
