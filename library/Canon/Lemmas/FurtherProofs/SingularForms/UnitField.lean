/-
The vector field of length one on the complement of a link.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherProofs.SingularForms.Hessian

/-!
# The vector field of length one

The complex structure of the singular instanton complex belongs to a vector field which is tangent
to the link, divided by its length.  Away from the link this field is smooth.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.posDef`: the metric is positive definite.
* `FurtherProofs.InstantonKnot.IsReading.smoothOn_unitField`: the field of length one is smooth.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- The metric is positive definite. -/
theorem posDef (h : IsReading V G A₀ R F p) {x : ℍ[ℝ]} (hx : x ∈ V) : (G x).PosDef := by
  have h1 : IsUnit (R x) := (Matrix.isUnit_iff_isUnit_det _).2 (h.det_pos hx).ne'.isUnit
  refine (Matrix.IsUnit.posDef_star_right_conjugate_iff h1).1 ?_
  have h2 := h.mul_mul_transpose hx
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, h2]
  exact Matrix.PosDef.one

/-- **The field of length one** is smooth away from the link. -/
theorem smoothOn_unitField (h : IsReading V G A₀ R F p) (hV : V ⊆ Metric.sphere 0 1) {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (J : TangentField K)
    (a : Fin 3) : SmoothOn (unitField G J.toFun a) V := by
  have hJ (a : Fin 3) : SmoothOn (J.toFun a) V := (J.smoothOn a).mono fun x hx => hV hx
  have h0 {x : ℍ[ℝ]} (hx : x ∈ V) : 0 < ∑ b, ∑ c, G x b c * J.toFun b x * J.toFun c x := by
    obtain ⟨b, hb⟩ := J.exists_ne_zero x (mem_sphere_zero_iff_norm.1 (hV hx))
    have h1 := (h.posDef hx).dotProduct_mulVec_pos (x := fun b => J.toFun b x)
      fun h1 => hb (congrFun h1 b)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_assoc] using h1
  exact (hJ a).div (ContDiffOn.sqrt (ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
    ((h.smoothOn_gram b c).mul (hJ b)).mul (hJ c)) fun x hx => (h0 hx).ne') fun x hx =>
      (Real.sqrt_pos.2 (h0 hx)).ne'

end FurtherProofs.InstantonKnot.IsReading
