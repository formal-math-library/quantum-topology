import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightData
import Canon.Published2.HermitianModel

/-!
# The point of a ray of the future cone

The proofs write a Hermitian matrix of size two as a triple of two diagonal entries and one entry
off the diagonal.  The triples of the positive definite matrices form the future cone, whose rays
are the points of hyperbolic 3-space.

## Main results

* `Published2.Links.HermitianModel.posDef_toMatrix_iff`: the future cone consists of the positive
  definite matrices.
* `Published2.Links.HermitianModel.rayCoords_eq_coords_ofHermitian`: the coordinates of the point of
  a ray are those of the point that its matrices represent.
-/

open Hyperbolic SiteCells Matrix
open scoped ComplexOrder

namespace Published2.Links.HermitianModel

/-- The determinant of the Hermitian matrix of a triple. -/
private theorem det_toMatrix (x : Space) : (toMatrix x).det = quad x := by
  simp [toMatrix, det_fin_two, quad, Complex.mul_conj]

/-- A triple lies in the future cone exactly when its Hermitian matrix is positive definite. -/
theorem posDef_toMatrix_iff {x : Space} : (toMatrix x).PosDef ↔ x ∈ future := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · simpa [toMatrix] using h.diag_pos (i := 0)
  · simpa [det_toMatrix] using h.det_pos
  · have hx := isHermitian_toMatrix x
    have hd : quad x = hx.eigenvalues 0 * hx.eigenvalues 1 := by
      simpa [det_toMatrix, Complex.ext_iff] using hx.det_eq_prod_eigenvalues
    have ht : x.1 + x.2.1 = hx.eigenvalues 0 + hx.eigenvalues 1 := by
      simpa [toMatrix, trace_fin_two, Complex.ext_iff] using hx.trace_eq_sum_eigenvalues
    have hq := hd ▸ h.2
    have hs := ht ▸ add_pos h.1 (snd_pos_of_mem_future h)
    rw [hx.posDef_iff_eigenvalues_pos, Fin.forall_fin_two]
    constructor <;> nlinarith

/-- **The two points of a Hermitian matrix agree**: for every triple of the future cone, the
coordinates of the point of its ray in the proofs are those of the official point that its positive
definite Hermitian matrix represents. -/
theorem rayCoords_eq_coords_ofHermitian {x : Space} (hx : x ∈ future) :
    rayCoords x =
      (HermitianModel.ofHermitian (toMatrix x) (posDef_toMatrix_iff.2 hx)).coords := by
  refine Prod.ext ?_ ?_
  · simp [rayCoords, HermitianModel.ofHermitian, toMatrix, div_eq_inv_mul]
  · simp [rayCoords, HermitianModel.ofHermitian, toMatrix, quad, Complex.normSq_apply]

end Published2.Links.HermitianModel
