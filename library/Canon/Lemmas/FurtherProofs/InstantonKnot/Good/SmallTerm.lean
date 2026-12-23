/-
Small perturbations of the Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermCombination

/-!
# Small slice terms

A slice term is small if its gradient is small and its function is almost constant.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.IsSmall S ε`: the slice term `S` is small.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.function_sub_eq`: the gradient determines the function up
  to a constant.
* `FurtherProofs.InstantonKnot.SliceTerm.eventually_isSmall_combination`: linear combinations with
  small coefficients are small.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S R : SliceTerm F} {δ ε : ℝ}

/-- Slice terms with the same gradient have the same function, up to a constant. -/
theorem function_sub_eq (h : ∀ X, F.IsConnection X → S.toFun X = R.toFun X)
    {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : F.IsConnection X) (hY : F.IsConnection Y) :
    S.function Y - S.function X = R.function Y - R.function X := by
  have hZ := hX.line (hY.sub hX)
  have h1 (t : ℝ) := (S.hasDerivAt_function t hZ).sub (R.hasDerivAt_function t hZ)
  simp only [h _ (hZ.isConnection _), sub_self] at h1
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
    1 0
  simp only [Pi.sub_apply, one_smul, zero_smul, add_zero, add_sub_cancel] at h2
  linarith

/-- The gradient of the slice term is at most `ε`, and its function differs at most by `ε` at any
two connections. -/
structure IsSmall (S : SliceTerm F) (ε : ℝ) : Prop where
  norm_toFun_le {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (y : N) : F.IsConnection X →
    ‖S.toFun X y‖ ≤ ε
  abs_function_sub_le {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection X →
    F.IsConnection Y → |S.function X - S.function Y| ≤ ε

theorem IsSmall.mono (hS : S.IsSmall δ) (h : δ ≤ ε) : S.IsSmall ε where
  norm_toFun_le y hX := (hS.norm_toFun_le y hX).trans h
  abs_function_sub_le hX hY := (hS.abs_function_sub_le hX hY).trans h

/-- Smallness depends on the gradient alone. -/
theorem IsSmall.congr (hS : S.IsSmall ε) (h : ∀ X, F.IsConnection X → R.toFun X = S.toFun X) :
    R.IsSmall ε where
  norm_toFun_le y hX := h _ hX ▸ hS.norm_toFun_le y hX
  abs_function_sub_le hX hY := function_sub_eq h hY hX ▸ hS.abs_function_sub_le hX hY

variable [I.Boundaryless] [CompactSpace N]

theorem IsSmall.add (hS : S.IsSmall δ) (hR : R.IsSmall ε) : (S + R).IsSmall (δ + ε) where
  norm_toFun_le y hX := (norm_add_le _ _).trans
    (add_le_add (hS.norm_toFun_le y hX) (hR.norm_toFun_le y hX))
  abs_function_sub_le hX hY := by
    rw [add_function, add_function, add_sub_add_comm]
    exact (abs_add_le _ _).trans
      (add_le_add (hS.abs_function_sub_le hX hY) (hR.abs_function_sub_le hX hY))

/-- **Linear combinations with small coefficients are small.** -/
theorem eventually_isSmall_combination {ι : Type*} [Fintype ι] (R : ι → SliceTerm F) (hε : 0 < ε) :
    ∀ᶠ c : ι → ℝ in 𝓝 0, (combination R c).IsSmall ε := by
  have h1 : Tendsto (fun c : ι → ℝ => ∑ j, |c j| * (2 * (R j).bound)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h1.eventually_le_const hε] with c hc
  refine ⟨fun {X} y hX => le_trans ?_ hc, fun {X Y} hX hY => le_trans ?_ hc⟩
  · rw [combination_toFun, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have h2 : ‖(R j).toFun X y‖ ≤ (R j).bound :=
      NNReal.coe_le_coe.2 (enorm_le_coe.1 ((R j).enorm_le y hX))
    gcongr
    linarith [(R j).bound.coe_nonneg]
  · rw [combination_function, combination_function, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    gcongr
    refine (abs_sub _ _).trans ?_
    linarith [(R j).abs_function_le hX, (R j).abs_function_le hY]

end FurtherProofs.InstantonKnot.SliceTerm
