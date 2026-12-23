/-
The diagonal factors of monodromies of framed local systems and the shear matrices.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.Strands
import Canon.Published2.ShearMonodromy

/-!
# The diagonal factor of an edge

The proofs of duality use monodromies in `PGL₂`, where a matrix counts up to a scalar, and take for
an edge with the coordinate `x` the diagonal matrix with the entries `1` and `x⁻¹`.  For a square
root `z` of `x` it is, up to the scalar `z`, the official shear matrix of the edge.

## Main result

* `Published2.Links.ShearMonodromy.shearMatrix_eq_smul_diagStep`.
-/

namespace Published2.Links.ShearMonodromy

/-- The official shear matrix `Published2.ShearMonodromy.shearMatrix z` is `z` times the diagonal
factor `diagStep x d` of the proofs, for every square root `z` of the coordinate of the edge of `d`.
-/
theorem shearMatrix_eq_smul_diagStep {E K : Type*} [Field K] (x : E → K) (d : E × Bool) (z : Kˣ)
    (hz : (z : K) ^ 2 = x d.1) : Published2.ShearMonodromy.shearMatrix z =
      (z : K) • ConjectureProofs.FGDuality.IA.diagStep x d := by
  have h := z.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Published2.ShearMonodromy.shearMatrix, ConjectureProofs.FGDuality.IA.diagStep, ← hz]
  field_simp

end Published2.Links.ShearMonodromy
