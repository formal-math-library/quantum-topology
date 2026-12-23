import Canon.Bordism.Category
import Canon.Bordism.Empty
import Canon.Bordism.Ends
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.SeamDiffeomorph

/-!
# Lemmas for extended 3-manifolds

* `FurtherProofs.DInvariant.BordismB.boundary_eq_range_outEnd`: the boundary of a bordism from the
  empty manifold is the image of its outgoing end. -/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

variable {m : ℕ}

/-- The boundary of a bordism from the empty manifold is the image of its outgoing end. -/
theorem boundary_eq_range_outEnd {N : ClosedOrientedManifold m}
    (W : BordismB (ClosedOrientedManifold.empty m) N) :
    (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.outEnd := by
  rw [W.boundary_eq]
  ext x
  constructor
  · rintro (⟨p, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact isEmptyElim p.2
    · exact ⟨y, congrArg W.outCollar (Manifold.eq_halfLineMk_zero_prod ht).symm⟩
  · rintro ⟨y, rfl⟩
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩

end FurtherProofs.DInvariant.BordismB
