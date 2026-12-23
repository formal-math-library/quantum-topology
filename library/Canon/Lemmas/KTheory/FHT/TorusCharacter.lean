/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Weights
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Characters of the torus `ℝ^ι / ℤ^ι`

A continuous homomorphism from `ℝ^ι` to the circle that is trivial on `ℤ^ι` is the character of
exactly one weight, and a weight whose character stays at distance less than one from the trivial
character is zero, so that a continuous family of weights is locally constant.

## Main results

* `KTheory.weightExp`: the character of a weight.
* `KTheory.existsUnique_weightExp_eq`: every character is one.
* `KTheory.eq_zero_of_dist_weightExp_lt_one`: weights are discrete.
-/

open LieStrata
open scoped Real

noncomputable section

namespace KTheory

variable {ι : Type*} [Fintype ι]

/-- The character `y ↦ exp (2 π i ∑ y j μ j)` of a weight `μ`. -/
def weightExp (μ : ι → ℤ) (y : ι → ℝ) : Circle :=
  Circle.exp (2 * π * weightForm μ y)

/-- The character of zero is trivial. -/
@[simp]
theorem weightExp_zero (y : ι → ℝ) : weightExp 0 y = 1 := by
  simp [weightExp, weightForm_zero]

/-- The character of a sum is the product. -/
theorem weightExp_add_weight (μ ν : ι → ℤ) (y : ι → ℝ) :
    weightExp (μ + ν) y = weightExp μ y * weightExp ν y := by
  simp [weightExp, weightForm_add, mul_add, Circle.exp_add]

/-- A character is a homomorphism. -/
theorem weightExp_add (μ : ι → ℤ) (y y' : ι → ℝ) :
    weightExp μ (y + y') = weightExp μ y * weightExp μ y' := by
  simp [weightExp, mul_add, Circle.exp_add]

/-- A character is trivial on the lattice. -/
theorem weightExp_intCast (μ : ι → ℤ) (m : ι → ℤ) :
    weightExp μ (fun i => (m i : ℝ)) = 1 := by
  refine Circle.exp_eq_one.2 ⟨∑ j, m j * μ j, ?_⟩
  rw [weightForm_apply, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- A character is continuous. -/
theorem continuous_weightExp (μ : ι → ℤ) : Continuous (weightExp μ) :=
  Circle.exp.continuous.comp
    (continuous_const.mul (weightForm μ).continuous_of_finiteDimensional)

/-- A weight whose character stays near the trivial one on the axes is zero. -/
theorem eq_zero_of_dist_weightExp_lt_one [DecidableEq ι] {μ : ι → ℤ}
    (h : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(weightExp μ (Pi.single j t) : ℂ) - 1‖ < 1) : μ = 0 := by
  funext j
  by_contra hj
  have hj' : μ j ≠ 0 := hj
  have h2 : (1 : ℝ) ≤ |(μ j : ℝ)| := by exact_mod_cast Int.one_le_abs hj'
  have ht : 1 / (2 * |(μ j : ℝ)|) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  specialize h j _ ht
  have hw : weightForm μ (Pi.single j (1 / (2 * |(μ j : ℝ)|))) =
      1 / (2 * |(μ j : ℝ)|) * μ j := by
    rw [weightForm_apply, Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
      Pi.single_eq_same]
  have he : (weightExp μ (Pi.single j (1 / (2 * |(μ j : ℝ)|))) : ℂ) = -1 := by
    rw [weightExp, hw, Circle.coe_exp]
    rcases abs_cases (μ j : ℝ) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha]
    · rw [show (2 * π * (1 / (2 * (μ j : ℝ)) * μ j) : ℝ) = π by
        field_simp]
      exact Complex.exp_pi_mul_I
    · rw [show (2 * π * (1 / (2 * -(μ j : ℝ)) * μ j) : ℝ) = -π by
        field_simp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  rw [he, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg] at h
  norm_num at h

/-- A weight with trivial character is zero. -/
theorem eq_zero_of_weightExp_eq_one {μ : ι → ℤ} (h : ∀ y, weightExp μ y = 1) : μ = 0 := by
  classical
  exact eq_zero_of_dist_weightExp_lt_one fun j t _ => by simp [h]

/-- Weights with the same character are equal. -/
theorem weightExp_injective : Function.Injective (weightExp (ι := ι)) := fun μ ν h => by
  have h' : ∀ y, weightExp (μ - ν) y = 1 := fun y => by
    have := weightExp_add_weight (μ - ν) ν y
    rw [sub_add_cancel, congrFun h y] at this
    exact mul_eq_right.1 this.symm
  exact sub_eq_zero.1 (eq_zero_of_weightExp_eq_one h')

/-- **A continuous character of the torus is the character of exactly one weight.** -/
theorem existsUnique_weightExp_eq {z : (ι → ℝ) → Circle} (hz : Continuous z)
    (hadd : ∀ y y', z (y + y') = z y * z y') (hint : ∀ m : ι → ℤ, z (fun i => (m i : ℝ)) = 1) :
    ∃! μ, weightExp μ = z := by
  classical
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨z, hz⟩ 0 0 (by
      have h0 : z 0 = 1 := (congrArg z (funext fun i => by simp)).trans (hint 0)
      simp [h0])
  have hLz : ∀ y, Circle.exp (L y) = z y := fun y => congrFun hL y
  have hLadd : ∀ y y', L (y + y') = L y + L y' := fun y y' => by
    have heq : (fun s : ι → ℝ => L (s + y')) = fun s => L s + L y' :=
      Circle.isCoveringMap_exp.eq_of_comp_eq
        (L.continuous.comp (continuous_id.add continuous_const))
        (L.continuous.add continuous_const)
        (funext fun s => by simp [hLz, hadd, Circle.exp_add]) 0 (by simp [hL0])
    exact congrFun heq y
  let Ll : (ι → ℝ) →L[ℝ] ℝ := (AddMonoidHom.mk' L hLadd).toRealLinearMap L.continuous
  have hk : ∀ j, ∃ k : ℤ, L (Pi.single j 1) = k * (2 * π) := fun j => by
    refine Circle.exp_eq_one.1 ((hLz _).trans ?_)
    rw [← hint (Pi.single j 1)]
    exact congrArg z (funext fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [*])
  choose k hk using hk
  refine ⟨k, funext fun y => ?_, fun ν hν => weightExp_injective (hν.trans (funext fun y => ?_))⟩
  all_goals
    have hy : L y = 2 * π * weightForm k y := by
      have h := congrArg Ll (pi_eq_sum_univ' y)
      simp only [map_sum, map_smul, smul_eq_mul] at h
      change L y = _ at h
      rw [h, weightForm_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change y j * L (Pi.single j 1) = _
      rw [hk]
      ring
    simp [weightExp, ← hLz, hy]

end KTheory
