/-
The pointwise norms of forms over a cobordism of the 3-sphere as quadratic forms.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.PointwiseNorms

/-!
# Pointwise norms over a cobordism as quadratic forms

The pointwise norms of 1-forms and of pairs of a function and a self-dual 2-form over a cobordism
are square roots of quadratic forms in the value at the point.

## Main results

* `SingularInstanton.exists_formNorm_eq`, `SingularInstanton.exists_selfDualNorm_eq`
-/

open scoped Quaternion

namespace SingularInstanton

/-- The norm of 1-forms over a cobordism. -/
theorem exists_formNorm_eq (G : Gram4) : IsPointwiseNorm (formNorm G) := by
  choose q hq using fun t x => exists_quadraticForm_eq ((G t x)⁻¹ 0 0)
    (fun i => 2 * (G t x)⁻¹ 0 i.succ) fun i j => (G t x)⁻¹ i.succ j.succ
  exact ⟨q, fun u t x => by simp [formNorm, hq, mul_assoc, Finset.mul_sum]⟩

/-- The norm of pairs of a function and a self-dual 2-form over a cobordism. -/
theorem exists_selfDualNorm_eq (G : Gram4) : IsPointwiseNorm (selfDualNorm G) := by
  choose q hq using fun t x => exists_quadraticForm_eq 1 0
    fun i j => 2 * (G t x)⁻¹ i.succ j.succ / G t x 0 0
  refine ⟨q, fun w t x => ?_⟩
  simp [selfDualNorm, hq, Finset.mul_sum, Finset.sum_div, mul_div_right_comm, mul_assoc]

end SingularInstanton
