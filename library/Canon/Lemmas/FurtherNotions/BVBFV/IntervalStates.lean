/-
The effective action of abelian BF theory on the intervals.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses

/-!
# The effective action on the intervals

The values of the effective action of abelian BF theory on the interval, with its ends in each of
the representations.

## Main results

* `FurtherNotions.BVBFV.effectiveAction_mixedGauge`: the product `𝔹 (1) 𝔸 (0)`.
* `FurtherNotions.BVBFV.effectiveAction_gauge`: `𝔹 (1) - 𝔹 (0)` for the residual constant.
* `FurtherNotions.BVBFV.effectiveAction_gaugeA`: `𝔸 (0) - 𝔸 (1)` for the residual constant.
-/

open Set Module Manifold BVBFV BVBFV.IntervalModel BVBFV.IntervalBoundary BVBFV.IntervalPropagator
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

/-- A function of the ends is determined by its two values. -/
theorem eq_endFun (η : (p : Ends) → TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ) :
    η = endFun (η (Sum.inl 0) ![]) (η (Sum.inr 0) ![]) := by
  funext p
  ext v
  rcases p with p | p <;> obtain rfl := Subsingleton.elim p 0 <;>
    exact congrArg _ (Subsingleton.elim v ![])

/-- **On the interval with the left end in the `A`-representation the action is `𝔹 (1) 𝔸 (0)`.** -/
theorem effectiveAction_mixedGauge (β : (boundaryFields (interval leftEnd)).space (Sum.inr 0))
    (α : (boundaryFields (interval leftEnd)).space (Sum.inl 0)) :
    effectiveAction mixedGauge [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      β.1 (Sum.inr 0 : Ends) ![] * α.1 (Sum.inl 0 : Ends) ![] := by
  have hβ : β.1 = endFun 0 (β.1 (Sum.inr 0 : Ends) ![]) := by
    have h := eq_endFun β.1
    rwa [show β.1 (Sum.inl 0 : Ends) = 0 from β.2.2 _ fun h => h ⟨0, rfl⟩] at h
  have hα : α.1 = endFun (α.1 (Sum.inl 0 : Ends) ![]) 0 := by
    have h := eq_endFun α.1
    rwa [show α.1 (Sum.inr 0 : Ends) = 0 from α.2.2 _ fun ⟨_, h⟩ => Sum.inl_ne_inr h] at h
  simp only [effectiveAction, orderedAction]
  rw [mul_zero, add_zero]
  refine (congrArg ((-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) * ·)
    ((congrArg₂ (boundaryKernelIntegral mixedGauge.propagator) hβ hα).trans
      (integral_kernel leftEnd mixedGauge.propagator _ _))).trans ?_
  show (-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) *
    -(IntervalForms.stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) * (_ * _)) = _
  simp [IntervalForms.stepAffine]

/-- The basis of the residual fields of two `B`-ends made of the constant one and its dual class. -/
abbrev basisB : GradedBasis (ResidualFields free) :=
  IntervalEdge.gradedBasisNone (one_ne_zero (α := ℝ)) (neg_ne_zero.2 (inv_ne_zero one_ne_zero))

/-- The residual constant of two `B`-ends, as a field of a state. -/
def constantB : (stateFields free).Point :=
  leftPoint (boundaryFields free) (residualA free 0 (free.classA 0 constantOne))

/-- **With two `B`-ends the residual constant pairs with `𝔹 (1) - 𝔹 (0)`.** -/
theorem effectiveAction_gauge (β : (boundaryFields free).space (Sum.inr 0)) :
    effectiveAction gauge [⟨Sum.inr (Sum.inr 0), β⟩, constantB] =
      β.1 (Sum.inr 0 : Ends) ![] - β.1 (Sum.inl 0 : Ends) ![] := by
  simp only [effectiveAction, orderedAction, constantB, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualA free 0 (free.classA 0 constantOne)).1 ⟨0, by norm_num⟩ =
      free.classA 0 constantOne := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} =>
      free.cohomologyA k.1) ⟨0, by norm_num⟩ _
  rw [hx]
  refine (congrArg ((-1 : ℝ) ^ 0 * (-1) ^ (0 * (1 + 0)) * ·) (integral_wedge _ _)).trans ?_
  rw [gauge_repA_one]
  exact (fun x y => by ring : ∀ x y : ℝ,
    (-1 : ℝ) ^ 0 * (-1) ^ (0 * (1 + 0)) * (x * 1 - y * 1) = x - y) _ _

/-- The basis of the residual fields of two `A`-ends made of the class of `dt` and its dual. -/
abbrev basisA : GradedBasis (ResidualFields (interval (univ : Set Ends))) :=
  IntervalEdge.gradedBasisBoth (one_ne_zero (α := ℝ))

/-- The residual constant of two `A`-ends, as a field of a state. -/
def constantA : (stateFields (interval (univ : Set Ends))).Point :=
  leftPoint (boundaryFields (interval (univ : Set Ends)))
    (residualB (interval univ) 0 ((interval univ).classB 0
      (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ)))

/-- **With two `A`-ends the residual constant pairs with `𝔸 (0) - 𝔸 (1)`.** -/
theorem effectiveAction_gaugeA (α : (boundaryFields (interval (univ : Set Ends))).space (Sum.inl 0)) :
    effectiveAction gaugeA [constantA, ⟨Sum.inr (Sum.inl 0), α⟩] =
      α.1 (Sum.inl 0 : Ends) ![] - α.1 (Sum.inr 0 : Ends) ![] := by
  simp only [effectiveAction, orderedAction, constantA, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) =
      ((0 : ℕ) : ℤ) - 1 - (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualB (interval univ) 0 ((interval univ).classB 0
      (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ))).2 ⟨0, by norm_num⟩ =
      (interval univ).classB 0 (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ) := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 -
      (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))} => (interval univ).cohomologyB k.1) ⟨0, by norm_num⟩ _
  rw [hx]
  refine (congrArg ((-1 : ℝ) ^ (0 + 1) * (-1) ^ (0 * (1 + 0)) * ·) (integral_wedge _ _)).trans ?_
  rw [gaugeA_repB_one]
  exact (fun x y => by ring : ∀ x y : ℝ,
    (-1 : ℝ) ^ (0 + 1) * (-1) ^ (0 * (1 + 0)) * (1 * y - 1 * x) = x - y) _ _

end FurtherNotions.BVBFV
