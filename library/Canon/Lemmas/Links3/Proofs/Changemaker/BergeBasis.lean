import Canon.Lemmas.Links3.Changemaker.BergeLattice
import Canon.Lemmas.FurtherProofs.VertexBasis.LinearChangemaker

/-!
# Changemakers of Berge type: two versions that agree

The proof of the lens space realisation theorem asks for a vertex basis of a changemaker whose pair
is on the Berge list (`Greene.HasBergeBasis`). This says that the lattice of the changemaker is of
Berge type in the official sense `Published3.IsBergeLattice`, where only the class modulo the order
of the lens space counts.

## Main results

* `Published3.Links.hasBergeBasis_iff_isBergeLattice`
-/

namespace Published3.Links

open Greene

/-- **Changemakers of Berge type.** A changemaker has a vertex basis with a pair on the Berge list
exactly when the lattice of the integer vectors orthogonal to it is of Berge type. -/
theorem hasBergeBasis_iff_isBergeLattice {n : ℕ} {σ : Fin (n + 1) → ℤ}
    (h : Greene.IsChangemaker σ) :
    HasBergeBasis σ ↔ IsBergeLattice (perp σ) := by
  refine ⟨isBergeLattice_perp h, fun ⟨_, _, _, x, hx, _⟩ => ?_⟩
  obtain ⟨e, he⟩ := ((isVertexBasis_perp_iff h x).1 hx).exists_isometry h
  refine FurtherProofs.VertexBasis.hasBergeBasis ⟨_, e, he⟩ h ?_
  rintro p hp hp' (rfl | rfl)
  · exact hp.false
  · exact hp'.false

end Published3.Links
