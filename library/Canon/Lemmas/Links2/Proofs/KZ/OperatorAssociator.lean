import Canon.Bridge.Proofs.KZ.Phi
import Canon.Lemmas.Links2.Proofs.KZ.NonResonance
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The associator of two operators

The official Knizhnik–Zamolodchikov associator is a formal power series `φ` in two noncommuting
variables. The proofs also use an associator of two operators `A` and `B` on a space of finite
dimension, the ratio of two solutions of the equation with the coefficients `A` and `B`. It is the
value of the series: for small `z` the associator of `z A` and `z B` is the sum of the series
`φ(z A, z B)`, and where `z A` and `z B` are non-resonant it is the analytic continuation of this
sum. These parameters `z` form a connected open set, so that the associator of operators is known
from the series wherever it is defined.

## Main results

* `Published2.Links.KZ.hasSum_endPhi`: the sum of the series for small parameters.
* `Published2.Links.KZ.eqOn_endPhi_iff`: the analytic continuation.
-/

open Set Topology
open Canon.FiniteType.KZ (endPhi endNonResonant isOpen_endNonResonant zero_mem_endNonResonant
  isPreconnected_iInter_endNonResonant)
open Canon.LinearExpansion (mat)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Published2.Links.KZ

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The Taylor coefficients at zero of the associator of the operators `z A` and `z B` are the parts
of the official associator at `A` and `B`. -/
theorem taylor_endPhi (L : Module.End ℂ W →ₗ[ℂ] ℂ) (A B : Module.End ℂ W) (n : ℕ) :
    Canon.Jet.taylor (fun z : ℂ => L (endPhi (z • A) (z • B))) n =
      L (PowerSeries.coeff n (Associator.eval _root_.KZ.phi A B)) := by
  have h := Canon.Jet.taylor_clm
    (LinearMap.toContinuousLinearMap (L ∘ₗ (mat W).symm.toLinearEquiv.toLinearMap))
    (Canon.SimplePole.analyticAt_complexPhi_smul (mat W A) (mat W B)) n
  rw [Canon.SimplePole.taylor_complexPhi] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [endPhi, map_smul]
    rfl
  · rw [Bridge.KZ.coeff_eval_phi]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 2
    refine (Canon.FiniteType.KZ.mat_symm_wordProd A B f).trans ?_
    rw [List.map_ofFn]
    rfl

/-- The associator of the operators `z A` and `z B` is holomorphic in `z` where it is defined. -/
theorem differentiableOn_endPhi (L : Module.End ℂ W →ₗ[ℂ] ℂ) (A B : Module.End ℂ W) :
    DifferentiableOn ℂ (fun z : ℂ => L (endPhi (z • A) (z • B)))
      (endNonResonant A ∩ endNonResonant B) := by
  have := Canon.FiniteType.KZ.differentiableOn_linearMap
    (L ∘ₗ (mat W).symm.toLinearEquiv.toLinearMap)
    (Canon.SimplePole.differentiableOn_complexPhi_smul (mat W A) (mat W B))
  simp only [endPhi, map_smul]
  exact this

/-- Near zero the associator of the operators `z A` and `z B` is the sum of the official series. -/
theorem hasSum_endPhi (L : Module.End ℂ W →ₗ[ℂ] ℂ) (A B : Module.End ℂ W) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasSum (fun n => z ^ n * L (PowerSeries.coeff n (Associator.eval _root_.KZ.phi A B)))
      (L (endPhi (z • A) (z • B))) := by
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.1
    ((isOpen_endNonResonant A).inter (isOpen_endNonResonant B)) 0
    ⟨zero_mem_endNonResonant A, zero_mem_endNonResonant B⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  have h : (fun n => z ^ n *
      L (PowerSeries.coeff n (Associator.eval _root_.KZ.phi A B))) = fun n : ℕ =>
        (n.factorial : ℂ)⁻¹ • (z - 0) ^ n •
          iteratedDeriv n (fun z : ℂ => L (endPhi (z • A) (z • B))) 0 := by
    funext n
    rw [← taylor_endPhi, Canon.Jet.taylor, sub_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h]
  exact Complex.hasSum_taylorSeries_on_ball ((differentiableOn_endPhi L A B).mono hU) hz

/-- **The associator of operators is the analytic continuation of the official associator.** Let `L`
be a linear function of operators, for instance a matrix coefficient. A function of `z` is the value
of `L` at the associator of `z A` and `z B`, for all `z` for which no two eigenvalues of `z A` and
no two of `z B` differ by a positive integer, exactly if it is holomorphic there and near zero the
sum of the values of `L` at the terms of the official series `φ(z A, z B)`. -/
theorem eqOn_endPhi_iff (L : Module.End ℂ W →ₗ[ℂ] ℂ) (A B : Module.End ℂ W) (F : ℂ → ℂ) :
    EqOn F (fun z => L (endPhi (z • A) (z • B)))
        ({z : ℂ | NonResonance.IsNonResonant (z • A)} ∩
          {z : ℂ | NonResonance.IsNonResonant (z • B)}) ↔
      DifferentiableOn ℂ F ({z : ℂ | NonResonance.IsNonResonant (z • A)} ∩
          {z : ℂ | NonResonance.IsNonResonant (z • B)}) ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n =>
          z ^ n * L (PowerSeries.coeff n (Associator.eval _root_.KZ.phi A B))) (F z) := by
  rw [← endNonResonant_eq, ← endNonResonant_eq]
  have hU := (isOpen_endNonResonant A).inter (isOpen_endNonResonant B)
  have h0 := mem_inter (zero_mem_endNonResonant A) (zero_mem_endNonResonant B)
  constructor
  · intro h
    refine ⟨(differentiableOn_endPhi L A B).congr h, ?_⟩
    filter_upwards [hasSum_endPhi L A B, hU.mem_nhds h0] with z hz hzU
    rwa [h hzU]
  · rintro ⟨hF, hs⟩
    have hi : ⋂ i, endNonResonant (![A, B] i) = endNonResonant A ∩ endNonResonant B := by
      ext
      simp [Fin.forall_fin_two]
    refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_endPhi L A B).analyticOnNhd hU)
      (hi ▸ isPreconnected_iInter_endNonResonant ![A, B]) h0 ?_
    filter_upwards [hs, hasSum_endPhi L A B] with z h₁ h₂
    exact h₁.unique h₂

end Published2.Links.KZ
