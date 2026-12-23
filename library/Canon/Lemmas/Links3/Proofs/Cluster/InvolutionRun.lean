import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Run
import Canon.Lemmas.Links3.Proofs.Cluster.TriangleInvolution

/-!
# The mutations that dualize three flags

The proofs about the involution of three flags make its mutations at the vertices of the face of a
triangulation.  They are the official ones of `Published3.TriangleInvolution.mutations`, in the same
order, with the triangle turned by one corner.

## Main result

* `Published3.Links.InvolutionRun.involutionRun_eq`
-/

open GarsideBaxter.DonaldsonThomas

namespace Published3.Links.InvolutionRun

variable {m : ℕ}

/-- **The mutations of the involution of a face** are the official ones, at the vertices turned by
one corner. -/
theorem involutionRun_eq (hm : 2 ≤ m) :
    Involution.involutionRun hm =
      (TriangleInvolution.mutations m).map Cluster.TriangleVertex.fromBCA := by
  rw [Involution.involutionRun, TriangleInvolution.triangleRun_eq]
  refine List.map_congr_left fun p _ => ?_
  have := p.valid
  rw [Involution.placeVertex, dif_pos (by omega)]
  exact Cluster.TriangleVertex.ext rfl rfl (by show m - p.x - p.z = p.y; omega)

end Published3.Links.InvolutionRun
