/-
Maps with bounded second differences are differentiable.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Bounded second differences

A continuous map between Banach spaces whose second differences are bounded by the product of the
norms of the two steps is differentiable, and its derivative is Lipschitz.

## Main results

* `FurtherProofs.PropertyP.exists_hasFDerivAt_of_secondDifference`: the derivative.
-/

open Filter Topology

namespace FurtherProofs.PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous map which is additive up to a quadratic error is linear up to a quadratic error. -/
theorem exists_linear_of_norm_add_sub_le {ψ : E → F} (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = 0) {C : ℝ}
    (h : ∀ b c, ‖ψ (b + c) - ψ b - ψ c‖ ≤ C * ‖b‖ * ‖c‖) :
    ∃ L : E →L[ℝ] F, (∀ b, ‖ψ b - L b‖ ≤ C * ‖b‖ ^ 2) ∧
      ∀ b, Tendsto (fun n : ℕ => (2 : ℝ) ^ n • ψ ((2 : ℝ)⁻¹ ^ n • b)) atTop (𝓝 (L b)) := by
  set u : ℕ → E → F := fun n b => (2 : ℝ) ^ n • ψ ((2 : ℝ)⁻¹ ^ n • b) with hu
  have h1 : ∀ b n, dist (u n b) (u (n + 1) b) ≤ C * ‖b‖ ^ 2 / 4 * (1 / 2) ^ n := fun b n => by
    set b' : E := (2 : ℝ)⁻¹ ^ (n + 1) • b
    have h2 : (2 : ℝ)⁻¹ ^ n • b = b' + b' := by
      rw [← two_smul ℝ b', smul_smul, pow_succ]
      congr 1
      ring
    have h3 : u n b - u (n + 1) b = (2 : ℝ) ^ n • (ψ (b' + b') - ψ b' - ψ b') := by
      rw [show u n b = (2 : ℝ) ^ n • ψ (b' + b') by rw [← h2],
        show u (n + 1) b = ((2 : ℝ) ^ n * 2) • ψ b' by rw [← pow_succ]]
      module
    rw [dist_eq_norm, h3, norm_smul, norm_pow, Real.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (h b' b') (by positivity)).trans_eq ?_
    have h4 : ‖b'‖ = (2 : ℝ)⁻¹ ^ (n + 1) * ‖b‖ := by
      rw [norm_smul, norm_pow, norm_inv, Real.norm_ofNat]
    rw [h4, pow_succ, one_div]
    have h5 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination C * ‖b‖ ^ 2 * (2 : ℝ)⁻¹ ^ n / 4 * h5
  choose L hL using fun b => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) _ (by norm_num) (h1 b))
  have hL0 : ∀ b, ‖ψ b - L b‖ ≤ C * ‖b‖ ^ 2 / 2 := fun b => by
    have h2 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) _ (by norm_num) (h1 b) (hL b)
    rw [dist_eq_norm] at h2
    simp only [hu, pow_zero, one_smul] at h2
    exact h2.trans_eq (by ring)
  have hadd : ∀ b c, L (b + c) = L b + L c := fun b c => by
    refine tendsto_nhds_unique (hL (b + c)) ?_
    have h2 : Tendsto (fun n => u n (b + c) - u n b - u n c) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => C * ‖b‖ * ‖c‖ * (1 / 2) ^ n) (fun n => ?_) ?_
      · have h3 : u n (b + c) - u n b - u n c = (2 : ℝ) ^ n • (ψ ((2 : ℝ)⁻¹ ^ n • b +
            (2 : ℝ)⁻¹ ^ n • c) - ψ ((2 : ℝ)⁻¹ ^ n • b) - ψ ((2 : ℝ)⁻¹ ^ n • c)) := by
          simp only [hu, smul_add, smul_sub]
        rw [h3, norm_smul, norm_pow, Real.norm_ofNat]
        refine (mul_le_mul_of_nonneg_left (h _ _) (by positivity)).trans_eq ?_
        rw [norm_smul, norm_smul, norm_pow, norm_inv, Real.norm_ofNat, one_div]
        have h5 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination C * ‖b‖ * ‖c‖ * (2 : ℝ)⁻¹ ^ n * h5
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (C * ‖b‖ * ‖c‖)
    have h3 := h2.add ((hL b).add (hL c))
    rw [zero_add] at h3
    exact h3.congr fun n => by abel
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero (AddMonoidHom.mk' L hadd) ?_
    have h2 : Tendsto (fun b : E => ‖ψ b‖ + C * ‖b‖ ^ 2 / 2) (𝓝 0) (𝓝 0) := by
      have h3 : Tendsto (fun b : E => C * ‖b‖ ^ 2 / 2) (𝓝 0) (𝓝 (C * ‖(0 : E)‖ ^ 2 / 2)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa [h0] using hψ.tendsto.norm.add h3
    have hL00 : L 0 = 0 := (AddMonoidHom.mk' L hadd).map_zero
    show Tendsto L (𝓝 0) (𝓝 (L 0))
    rw [hL00]
    refine squeeze_zero_norm (fun b => ?_) h2
    have h3 : ‖L b‖ ≤ ‖ψ b‖ + ‖ψ b - L b‖ := by
      simpa using norm_sub_le (ψ b) (ψ b - L b)
    exact h3.trans (by linarith [hL0 b])
  refine ⟨(AddMonoidHom.mk' L hadd).toRealLinearMap hcont, fun b => (hL0 b).trans ?_, hL⟩
  have h2 : 0 ≤ C * ‖b‖ ^ 2 := by
    have := (norm_nonneg _).trans (h b b)
    rwa [mul_assoc, ← sq] at this
  linarith

/-- **Bounded second differences.** -/
theorem exists_hasFDerivAt_of_secondDifference {φ : E → F} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x b c, ‖φ (x + b + c) - φ (x + b) - φ (x + c) + φ x‖ ≤ C * ‖b‖ * ‖c‖) :
    ∃ φ' : E → E →L[ℝ] F, (∀ x, HasFDerivAt φ (φ' x) x) ∧ ∀ x y, ‖φ' x - φ' y‖ ≤ C * ‖x - y‖ := by
  have h1 : ∀ x, ∃ L : E →L[ℝ] F, (∀ b, ‖φ (x + b) - φ x - L b‖ ≤ C * ‖b‖ ^ 2) ∧
      ∀ b, Tendsto (fun n : ℕ => (2 : ℝ) ^ n • (φ (x + (2 : ℝ)⁻¹ ^ n • b) - φ x)) atTop
        (𝓝 (L b)) := fun x => by
    refine exists_linear_of_norm_add_sub_le (ψ := fun b => φ (x + b) - φ x)
      (Continuous.continuousAt (by fun_prop)) (by simp) fun b c => ?_
    refine le_trans (le_of_eq (congrArg _ ?_)) (h x b c)
    rw [← add_assoc]
    abel
  choose L hL hLt using h1
  refine ⟨L, fun x => ?_, fun x y => ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun a => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    simpa using hL x a
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    refine le_of_tendsto ((hLt x b).sub (hLt y b)).norm (Eventually.of_forall fun n => ?_)
    have h2 := h y (x - y) ((2 : ℝ)⁻¹ ^ n • b)
    rw [add_sub_cancel, norm_smul, norm_pow, norm_inv, Real.norm_ofNat] at h2
    rw [← smul_sub, norm_smul, norm_pow, Real.norm_ofNat]
    have h3 : φ (x + (2 : ℝ)⁻¹ ^ n • b) - φ x - (φ (y + (2 : ℝ)⁻¹ ^ n • b) - φ y) =
        φ (x + (2 : ℝ)⁻¹ ^ n • b) - φ x - φ (y + (2 : ℝ)⁻¹ ^ n • b) + φ y := by abel
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    have h5 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination C * ‖x - y‖ * ‖b‖ * h5

end FurtherProofs.PropertyP
