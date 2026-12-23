/-
The regular tetrahedron on the unit sphere, a model for tests about tetrahedral points of foams.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Web

/-!
# The regular tetrahedron on the unit sphere

Its vertices, their inner products and the middles of its arcs.
-/

noncomputable section

namespace InstantonWeb

namespace Tetrahedron

/-- The vertices of a regular tetrahedron on the unit sphere. -/
def corner : Fin 4 → Space := fun i =>
  (Real.sqrt 3)⁻¹ • ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1], WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-1, -1, 1]] i

/-- Two vertices have inner product `1` or `-1/3`. -/
theorem inner_corner (i j : Fin 4) :
    inner ℝ (corner i) (corner j) = if i = j then (1 : ℝ) else -1 / 3 := by
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [corner, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h3]
  fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three,
    EuclideanSpace.norm_sq_eq] <;> norm_num

/-- The vertices lie on the unit sphere. -/
theorem norm_corner (i : Fin 4) : ‖corner i‖ = 1 := by
  have h : ‖corner i‖ * ‖corner i‖ = 1 := by
    rw [← real_inner_self_eq_norm_mul_norm, inner_corner, if_pos rfl]
  nlinarith [norm_nonneg (corner i)]

/-- The middles of the edges of the regular tetrahedron, pushed to the sphere. -/
def middleArc (j k : Fin 4) : Space :=
  if j < k then (Real.sqrt 3 / 2) • (corner j + corner k) else 0

end Tetrahedron

end InstantonWeb

end
