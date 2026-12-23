/-
The index density of a normal section given by a normal field and a function on a surface.
-/
import Canon.Lemmas.Knot.GordonLitherland.EdgeChart

/-!
# The index density

A section of the normal bundle of a pushed-in surface is given on the surface `F` in space by a
field `U` normal to `F` and a function `b`.  In a half-plane parametrisation with unit normal `N`
the derivatives of `⟪U, N⟫` and of `b` have a Jacobian, the index density; under a change of
parameters it is multiplied by the absolute value of the Jacobian of the change, whatever the
orientations.

## Main definitions

* `Knot.EdgeParam.jac`: the index density.

## Main results

* `Knot.EdgeParam.jac_change`: the rule under a change of parameters.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot.EdgeParam

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} (c d : EdgeParam F C)
  (U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- The Jacobian of the pair formed by the normal component of `U` and by `b`, in the parameters
of the chart. -/
def jac (q : ℝ × ℝ) : ℝ :=
  ⟪fderiv ℝ U (c.param q) (fderiv ℝ c.param q (1, 0)), c.normal q⟫_ℝ *
      fderiv ℝ b (c.param q) (fderiv ℝ c.param q (0, 1)) -
    ⟪fderiv ℝ U (c.param q) (fderiv ℝ c.param q (0, 1)), c.normal q⟫_ℝ *
      fderiv ℝ b (c.param q) (fderiv ℝ c.param q (1, 0))

/-- The index density is multiplied by the absolute value of the Jacobian of a change of
parameters. -/
theorem jac_change {q : ℝ × ℝ} (hq : q ∈ c.common d) (h0 : 0 < q.2) :
    c.jac U b q = |(fderiv ℝ (c.change d) q).det| * d.jac U b (c.change d q) := by
  have hne := abs_ne_zero.2 (c.det_change_ne_zero d hq h0)
  refine mul_left_cancel₀ hne ?_
  rw [← mul_assoc, abs_mul_abs_self]
  unfold jac
  rw [c.fderiv_param_comp_change d hq h0, c.fderiv_param_comp_change d hq h0,
    (c.param_change d hq h0.le).2.2]
  set A := fderiv ℝ (c.change d) q
  set D := fderiv ℝ d.param (c.change d q)
  have hN : ∀ w, |A.det| * ⟪w, c.normal q⟫_ℝ = A.det * ⟪w, d.normal (c.change d q)⟫_ℝ :=
    fun w => by
      rw [← inner_smul_right, c.normal_change d hq h0, inner_smul_right]
  have hlin : ∀ ξ : ℝ × ℝ, D ξ = ξ.1 • D (1, 0) + ξ.2 • D (0, 1) := fun ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hN, hN, hlin (A (1, 0)), hlin (A (0, 1))]
  simp only [map_add, map_smul, inner_add_left, inner_smul_left, smul_eq_mul, conj_trivial]
  rw [det_plane]
  ring

end Knot.EdgeParam
