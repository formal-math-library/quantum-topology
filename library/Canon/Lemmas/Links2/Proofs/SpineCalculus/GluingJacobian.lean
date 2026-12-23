/-
The Jacobian of the gluing equations in the shapes and in their logarithms.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.GluingJacobian
import Canon.Published2.OneLoopFactors

/-!
# The Jacobian of the gluing equations in the logarithms of the shapes

`SpineCalculus.OneLoop.gluingJacobian` has the derivatives of the logarithmic gluing equations with
respect to the logarithms of the shapes, and the official Jacobian matrix has those with respect to
the shapes.

## Main results

* `Published2.Links.SpineCalculus.gluingJacobian_eq_mul_diagonal`.
-/

namespace Published2.Links.SpineCalculus

open Matrix TuraevViro

open Classical in
/-- For all shapes other than `0` and `1`, the Jacobian matrix of the gluing equations with respect
to the logarithms of the shapes is the official Jacobian matrix, which is that with respect to the
shapes, with each column multiplied by its shape, as the chain rule says. -/
theorem gluingJacobian_eq_mul_diagonal {M ι : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) {z : T.Tet → ℂ}
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    SpineCalculus.OneLoop.gluingJacobian T e r L z =
      OneLoopFactors.gluingJacobian T e r L z * diagonal z := by
  ext i t
  have h0 := (hz t).1
  have h1 : 1 - z t ≠ 0 := sub_ne_zero.2 (hz t).2.symm
  have h2 : z t - 1 ≠ 0 := sub_ne_zero.2 (hz t).2
  rw [mul_diagonal]
  simp only [SpineCalculus.OneLoop.gluingJacobian, OneLoopFactors.gluingJacobian, of_apply,
    Fin.sum_univ_three, SpineCalculus.OneLoop.shapeRatio, SpineCalculus.OneLoop.sideVector,
    cons_val_zero, cons_val_one, cons_val]
  rw [← neg_sub (z t) 1] at h1 ⊢
  field_simp

end Published2.Links.SpineCalculus
