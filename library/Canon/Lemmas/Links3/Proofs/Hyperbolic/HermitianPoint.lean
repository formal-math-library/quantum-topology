import Canon.Lemmas.Hyperbolic.SiteCells.HalfSpace
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# The Hermitian matrix of a point of the upper half-space

The proofs write a Hermitian `2 × 2` matrix as a triple, its two diagonal entries and the entry in
the corner, and send a point of the upper half-space to a triple.  This is the official isometry
from the half-space to the hyperboloid, with Minkowski space written as the Hermitian matrices.

## Main result

* `ofPoint_eq`
-/

namespace Published3.Links.HermitianPoint

open _root_.Hyperbolic HyperboloidModel

/-- The triple of the Hermitian matrix of a vector in Minkowski space. -/
theorem ofMatrix_hermitian (x : Fin 4 → ℝ) :
    SiteCells.ofMatrix (hermitian x).1 = (x 0 + x 3, x 0 - x 3, ⟨x 1, x 2⟩) := by
  change (((hermitian x).1 0 0).re, ((hermitian x).1 1 1).re, (hermitian x).1 0 1) = _
  simp [hermitian, Complex.ext_iff]

/-- **The isometry to the hyperboloid.**  The triple of a point of the upper half-space is that of
the Hermitian matrix of its vector on the hyperboloid. -/
theorem ofPoint_eq (p : _root_.Hyperbolic.UpperHalfSpace) :
    SiteCells.ofPoint p = SiteCells.ofMatrix (hermitian (ofHalfSpace p)).1 := by
  have ht := p.t_pos
  rw [ofMatrix_hermitian]
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
    simp [SiteCells.ofPoint, ofHalfSpace] <;> field_simp <;> ring

end Published3.Links.HermitianPoint
