/-
Gluing matrices of lens spaces in the proofs.
-/
import Canon.Other.Proofs.Manifold.LensSpace.Manifold
import Canon.Published2.LensSpace.GluingMatrix

/-!
# Gluing matrices of lens spaces

The gluing data of a lens space in the proofs, `Canon.LensGluing`, are four integers `a`, `p`, `b`
and `q` with `a q - b p = -1`.  They are the entries of a gluing matrix
`Published2.LensSpace.GluingMatrix`, and the lens space of the proofs glues the boundary tori of the
two solid tori along the gluing map of this matrix.

## Main statements

* `Published2.Links.LensSpace.gluingMatrixEquiv`: the two kinds of gluing data correspond.
* `Published2.Links.LensSpace.left_eq_right_iff`: they glue the boundary tori in the same way.
-/

namespace Published2.Links.LensSpace

open Published2.LensSpace

/-- The gluing data of the proofs are the gluing matrices, given by their four entries. -/
def gluingMatrixEquiv : Canon.LensGluing ≃ GluingMatrix where
  toFun G := ⟨!![G.a, G.p; G.b, G.q], by
    rw [Matrix.det_fin_two_of, mul_comm G.p]
    exact G.det_eq⟩
  invFun g := ⟨g.toMatrix 0 0, g.toMatrix 0 1, g.toMatrix 1 0, g.toMatrix 1 1, by
    rw [← g.det_toMatrix, Matrix.det_fin_two, mul_comm (g.toMatrix 1 0)]⟩
  left_inv _ := rfl
  right_inv g := GluingMatrix.ext (Matrix.eta_fin_two g.toMatrix).symm

/-- On the boundary tori, the change of solid tori in the proofs is the gluing map of the matrix. -/
theorem torusChange_coe (G : Canon.LensGluing) (x : Circle × Circle) :
    G.torusChange (x.1, x.2) =
      (((gluingMatrixEquiv G).gluingMap x).1, (((gluingMatrixEquiv G).gluingMap x).2 : ℂ)) := by
  have h : Canon.LensGluing.phase x.2 = x.2 := Circle.exp_arg x.2
  rw [Canon.LensGluing.torusChange, h, Circle.norm_coe, inv_one, Complex.ofReal_one, one_mul]
  rfl

/-- In the lens space of the proofs, a point of the boundary torus of the first solid torus is glued
to its image under the gluing map of the matrix, and to no other point of the boundary torus of the
second. -/
theorem left_eq_right_iff (G : Canon.LensGluing) (x y : Circle × Circle) :
    Canon.LensSpace.left G (x.1, x.2) = Canon.LensSpace.right G (y.1, y.2) ↔
      (gluingMatrixEquiv G).gluingMap x = y := by
  rw [Canon.LensSpace.left_eq_right_iff, torusChange_coe]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨x.2.coe_ne_zero, by rw [h]⟩⟩
  rw [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Circle.ext h.2)

end Published2.Links.LensSpace
