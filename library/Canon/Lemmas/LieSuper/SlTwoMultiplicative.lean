/-
The weight system of `sl_2` carries disjoint unions of graphs to products of series.
-/
import Canon.Lemmas.LieSuper.SlTwoEpsilon

/-!
# The weight system of `sl_2` is multiplicative

The state sum of a disjoint union is the product of the state sums, so the weight system of the
cross product, and with it that of `sl_2` on series of trivalent graphs, respects products.

## Main results

* `Jacobi.Space.epsilonWeight_mul`
* `Jacobi.slWeightSeries_two_prod`
-/

noncomputable section

namespace Jacobi

open Finset

namespace Space

variable {R : Type*} [CommRing R]

/-- The weight system of the cross product is multiplicative on graphs without legs. -/
theorem epsilonWeight_mul (x y : Space R Empty) :
    epsilonWeight R Empty.elim (x * y) =
      epsilonWeight R Empty.elim x * epsilonWeight R Empty.elim y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, ha, hb]
  | hsmul r a ha => simp [ha, mul_assoc]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [mul_add, ha, hb]
    | hsmul r a ha => simp [ha, mul_left_comm]
    | hof m E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin, cls_mul_cls, epsilonWeight, weight_cls, weight_cls,
        weight_cls, Diagram.closedSum, Diagram.stateSum_relabelLegs, ← Diagram.stateSum_sum]
      exact congrArg _ (funext fun l => isEmptyElim l)

/-- The weight system of the cross product is `1` on the empty graph. -/
theorem epsilonWeight_one : epsilonWeight R Empty.elim (1 : Space R Empty) = 1 := by
  rw [one_def, epsilonWeight, weight_cls, Diagram.stateSum, Fintype.sum_unique]
  simp [Diagram.IsColoring, Diagram.vertexProd]

end Space

/-- The weight system of `sl_2` sends a product of series to the product of their images. -/
theorem slWeightSeries_two_mul (x y : Space.Completed ℂ) :
    slWeightSeries ℂ 2 (x * y) = slWeightSeries ℂ 2 x * slWeightSeries ℂ 2 y := by
  ext d
  rw [coeff_slWeightSeries_two, GradedCompletion.component_mul, map_sum, mul_sum,
    PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [coeff_slWeightSeries_two, coeff_slWeightSeries_two, Space.epsilonWeight_mul,
    ← mem_antidiagonal.1 hp, pow_add]
  ring

/-- The weight system of `sl_2` sends `1` to `1`. -/
theorem slWeightSeries_two_one : slWeightSeries ℂ 2 (1 : Space.Completed ℂ) = 1 := by
  ext d
  rw [coeff_slWeightSeries_two, GradedCompletion.component_one, PowerSeries.coeff_one]
  split_ifs with h
  · rw [h, pow_zero, one_mul, Space.epsilonWeight_one]
  · rw [map_zero, mul_zero]

/-- The weight system of `sl_2` sends a finite product to the product of the images. -/
theorem slWeightSeries_two_prod {α : Type*} (s : Finset α) (f : α → Space.Completed ℂ) :
    slWeightSeries ℂ 2 (∏ i ∈ s, f i) = ∏ i ∈ s, slWeightSeries ℂ 2 (f i) :=
  map_prod (⟨⟨slWeightSeries ℂ 2, slWeightSeries_two_one⟩, slWeightSeries_two_mul⟩ :
    Space.Completed ℂ →* PowerSeries ℂ) f s

end Jacobi

end
