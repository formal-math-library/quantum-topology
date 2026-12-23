import Canon.Models.TetrahedralCone

/-!
# The unbounded cones behind the local models of simple polyhedra

A simple polyhedron looks near a vertex like the cone over the edges of a tetrahedron, and near a
triple point like three half discs with a common diameter. The proofs use the unbounded cones of the
same shapes. The models are their parts in the unit box, and the unbounded cones consist of the
multiples of the points of the models.

## Main results

* `Published2.Links.SpecialPolyhedron.vertexCone_eq_and_space_eq`
* `Published2.Links.SpecialPolyhedron.tripleLine_eq_and_tripleSpace_eq`
-/

open Set SpineModel

namespace Published2.Links.SpecialPolyhedron

/-- The cone behind a model that is cut off by the unit box consists of the multiples of the points
of the model. -/
theorem eq_multiples {m C : Set (Fin 3 → ℝ)} (h : m = C ∩ Metric.closedBall 0 1)
    (hC : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C) :
    C = {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ m, x = r • y} := by
  ext x
  constructor
  · intro hx
    have hr : (0 : ℝ) < ‖x‖ + 1 := by positivity
    refine ⟨‖x‖ + 1, hr.le, (‖x‖ + 1)⁻¹ • x, ?_, (smul_inv_smul₀ hr.ne' x).symm⟩
    rw [h, mem_inter_iff, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_one₀ hr]
    exact ⟨hC _ (inv_nonneg.2 hr.le) x hx, by linarith⟩
  · rintro ⟨r, hr, y, hy, rfl⟩
    exact hC r hr y (h ▸ hy : y ∈ C ∩ _).1

/-- **The cones at a vertex agree.** The model of a vertex of a simple polyhedron is the part in the
unit box of the cone over the edges of the tetrahedron that the proofs use, and this cone consists
of the multiples of the points of the model. -/
theorem vertexCone_eq_and_space_eq :
    vertexCone = TetrahedralCone.space ∩ Metric.closedBall 0 1 ∧
      TetrahedralCone.space = {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ vertexCone, x = r • y} :=
  ⟨TetrahedralCone.vertexCone_eq,
    eq_multiples TetrahedralCone.vertexCone_eq fun _ hr _ => TetrahedralCone.smul_mem hr⟩

/-- **The cones at a triple point agree.** The model of a triple point of a simple polyhedron is the
part in the unit box of the product of a line with the cone over three points, and this product
consists of the multiples of the points of the model. -/
theorem tripleLine_eq_and_tripleSpace_eq :
    tripleLine = TetrahedralCone.tripleSpace ∩ Metric.closedBall 0 1 ∧
      TetrahedralCone.tripleSpace = {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ tripleLine, x = r • y} := by
  refine ⟨TetrahedralCone.tripleLine_eq, eq_multiples TetrahedralCone.tripleLine_eq ?_⟩
  rintro r hr x ⟨t, k, s, hs, rfl⟩
  exact ⟨r * t, k, r * s, mul_nonneg hr hs, by rw [smul_add, smul_smul, smul_smul]⟩

end Published2.Links.SpecialPolyhedron
