/-
Terms which go slowly from one constant to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Passages between constant terms

A term which goes slowly from one constant to another one is an example of a term with two limits.
Turns of the values carry passages to passages.

## Main definition

* `FurtherProofs.InstantonKnot.passage k x y`: the passage from `x` to `y` with the speed `k`.

## Main results

* `FurtherProofs.InstantonKnot.comp_passage`: turned passages.
* `FurtherProofs.InstantonKnot.greenOperator_passage_mem`: operators with given limits.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter
open AffineMap (lineMap lineMap_apply_module)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Passage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}

/-- **The passage** from `x` to `y` with the speed `k`. -/
def passage (k : ℝ) (x y : E) : ℝ →ᵇ E :=
  .ofNormedAddCommGroup (fun t => lineMap x y (Real.sigmoid (k * t)))
    (AffineMap.lineMap_continuous.comp
      (continuous_sigmoid.comp (continuous_const.mul continuous_id)))
    (max ‖x‖ ‖y‖) fun t => by
      rw [← mem_closedBall_zero_iff]
      exact (convex_closedBall 0 _).lineMap_mem (mem_closedBall_zero_iff.2 (le_max_left _ _))
        (mem_closedBall_zero_iff.2 (le_max_right _ _))
          ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

theorem passage_apply (k : ℝ) (x y : E) (t : ℝ) :
    passage k x y t = lineMap x y (Real.sigmoid (k * t)) := rfl

variable {σ κ : ℝ} (hσ : σ * σ = 1) (hκ : 0 < κ)
include hσ

private theorem passage_mul (t : ℝ) :
    passage (σ * κ) x y (σ * t) = lineMap x y (Real.sigmoid (κ * t)) := by
  rw [passage_apply, show σ * κ * (σ * t) = κ * t by linear_combination κ * t * hσ]

include hκ

/-- A passage begins near its first constant. -/
theorem tendsto_passage_atBot :
    Tendsto (fun t => passage (σ * κ) x y (σ * t)) atBot (𝓝 x) := by
  have h1 : Tendsto (lineMap x y : ℝ → E) (𝓝 0) (𝓝 (lineMap x y (0 : ℝ))) :=
    AffineMap.lineMap_continuous.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at h1
  simpa only [passage_mul hσ] using!
    h1.comp (Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atBot hκ))

/-- A passage ends near its second constant. -/
theorem tendsto_passage_atTop :
    Tendsto (fun t => passage (σ * κ) x y (σ * t)) atTop (𝓝 y) := by
  have h1 : Tendsto (lineMap x y : ℝ → E) (𝓝 1) (𝓝 (lineMap x y (1 : ℝ))) :=
    AffineMap.lineMap_continuous.tendsto 1
  rw [AffineMap.lineMap_apply_one] at h1
  simpa only [passage_mul hσ] using!
    h1.comp (Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop hκ))

end Passage

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Turned passages are passages between the turned ends. -/
theorem comp_passage {g c : H →L[ℝ] H} {x y x' y' : H →L[ℝ] H} {k : ℝ} (hx : g ∘L x = c + x' ∘L g)
    (hy : g ∘L y = c + y' ∘L g) (t : ℝ) :
    g ∘L passage k x y t = c + passage k x' y' t ∘L g := by
  rw [passage_apply, passage_apply, lineMap_apply_module, lineMap_apply_module,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, hx,
    hy, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]
  module

/-- Operators with passages have the limits of the passages. -/
theorem greenOperator_passage_mem {σ κ : ℝ} (hσ : σ * σ = 1) (hκ : 0 < κ)
    (R : SquarePaths H →L[ℝ] SquarePaths H) (x y : H →L[ℝ] H) :
    greenOperator R (passage (σ * κ) x y) ∈ greenHull σ R x y :=
  subset_hull _ ⟨_, tendsto_passage_atBot hσ hκ, tendsto_passage_atTop hσ hκ, rfl⟩

end Operators

end FurtherProofs.InstantonKnot
