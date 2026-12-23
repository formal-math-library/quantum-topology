import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Faces in base `512`

The faces of the triangulations of this folder are written with their vertices as digits.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

/-- The mask of an edge, with its vertices as digits in base `512`. -/
def edgeMask (x : ℕ) : ℕ :=
  Nat.lor (Nat.pow 2 (Nat.mod x 512)) (Nat.pow 2 (Nat.div x 512))

/-- The mask of a facet, with its vertices as digits in base `512`. -/
def facetMask (x : ℕ) : ℕ :=
  Nat.lor (edgeMask (Nat.mod x 262144)) (edgeMask (Nat.div x 262144))

end FurtherProofs.HaydenSundberg.RingDrilling
