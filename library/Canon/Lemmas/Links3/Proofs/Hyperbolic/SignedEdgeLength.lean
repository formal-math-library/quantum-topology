import Canon.Lemmas.Links3.Proofs.Hyperbolic.TetrahedronEdges
import Canon.Lemmas.VolumeConjecture.SixjPhaseEdge
import Canon.Published3.Hyperbolic.SignedEdgeLength

/-!
# The signed lengths of the edges of a hyperbolic tetrahedron

The proofs and the official version compute the signed length of an edge by the same formula, from
the cofactors of equal Gram matrices.

## Main result

* `Published3.Links.SignedEdgeLength.signedEdgeLog_eq`
-/

namespace Published3.Links.SignedEdgeLength

/-- **The signed lengths** of the edge `k` of the tetrahedron with the angles `α` are equal. -/
theorem signedEdgeLog_eq (α : Fin 6 → ℝ) (k : Fin 6) :
    VolumeConjecture.signedEdgeLog α k = signedEdgeLength α k := by
  rw [VolumeConjecture.signedEdgeLog, signedEdgeLength, TetrahedronEdges.gramMatrix_eq]
  fin_cases k <;> rfl

end Published3.Links.SignedEdgeLength
