/-
Potentials on the resolved conifold that grow a little more slowly than the square of the radius.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ScaledPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Potentials with a logarithm

For a real linear function `ℓ` of the matrix of a point of the resolved conifold the potential
`ℓ(W)² / (1 + log (1 + |W|²))` grows more slowly than the square of the radius, but faster than any
smaller power of it.

## Main results

* `FurtherProofs.ConeRate.fderiv_fderiv_slowPotential`: its second derivative far out.
* `FurtherProofs.ConeRate.exists_norm_fderiv_fderiv_slowPotential_le`: it is bounded.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Metric Real Set
open FurtherProofs.OoguriVafa
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.ConeRate

/-- The sum of the squares of the entries of a matrix. -/
def squareSum (W : Fin 2 → Fin 2 → ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (W i j)

/-- The potential `ℓ(W)² / (1 + log (1 + |W|²))`. -/
def slowPotential (ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ) (W : Fin 2 → Fin 2 → ℂ) : ℝ :=
  ℓ W ^ 2 / (1 + log (1 + squareSum W))

/-- The potential in a scale in which the matrices stay bounded, as a function of the inverse `τ` of
one plus the logarithm of the square of the scale. -/
def slowFamily (ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ) (p : ℝ × (Fin 2 → Fin 2 → ℂ)) : ℝ :=
  ℓ p.2 ^ 2 / (1 + p.1 * log (exp 1 * expNegInvGlue p.1 + squareSum p.2))

/-- Pairs of a scale and a matrix where the scaled potential is smooth. -/
def slowDomain : Set (ℝ × (Fin 2 → Fin 2 → ℂ)) :=
  {p | 0 < squareSum p.2 ∧ 0 < 1 + p.1 * log (exp 1 * expNegInvGlue p.1 + squareSum p.2)}

variable (ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ)

/-- The sum of squares is smooth. -/
theorem contDiff_squareSum : ContDiff ℝ ∞ squareSum := by
  have h : ∀ i j, ContDiff ℝ ∞ fun W : Fin 2 → Fin 2 → ℂ => Complex.normSq (W i j) := fun i j => by
    simp only [Complex.normSq_eq_norm_sq]
    exact ContDiff.norm_sq ℝ (by fun_prop)
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => h i j

/-- The sum of squares is not negative. -/
theorem squareSum_nonneg (W : Fin 2 → Fin 2 → ℂ) : 0 ≤ squareSum W :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The sum of squares of a multiple. -/
theorem squareSum_smul (r : ℝ) (W : Fin 2 → Fin 2 → ℂ) :
    squareSum (r • W) = r ^ 2 * squareSum W := by
  simp only [squareSum, Pi.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    Finset.mul_sum, sq]

/-- The potential is smooth. -/
theorem contDiff_slowPotential : ContDiff ℝ ∞ (slowPotential ℓ) := by
  have h : ∀ W, 1 ≤ 1 + squareSum W := fun W => le_add_of_nonneg_right (squareSum_nonneg W)
  have h1 : ContDiff ℝ ∞ fun W => 1 + squareSum W := contDiff_const.add contDiff_squareSum
  exact (ℓ.contDiff.pow 2).div (contDiff_const.add (h1.log fun W => (one_pos.trans_le (h W)).ne'))
    fun W => (add_pos_of_pos_of_nonneg one_pos (log_nonneg (h W))).ne'

/-- Near the end of scales the matrices of size at least one belong to the domain. -/
theorem mem_slowDomain {p : ℝ × (Fin 2 → Fin 2 → ℂ)} (h : 0 ≤ p.1) (hp : 1 ≤ squareSum p.2) :
    p ∈ slowDomain :=
  ⟨one_pos.trans_le hp, add_pos_of_pos_of_nonneg one_pos (mul_nonneg h (log_nonneg
    (hp.trans (le_add_of_nonneg_left (mul_nonneg (exp_pos 1).le (expNegInvGlue.nonneg _))))))⟩

/-- The logarithm in the scaled potential is smooth. -/
theorem contDiffAt_log_scale {p : ℝ × (Fin 2 → Fin 2 → ℂ)} (hp : 0 < squareSum p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 2 → Fin 2 → ℂ) =>
      1 + q.1 * log (exp 1 * expNegInvGlue q.1 + squareSum q.2)) p := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → Fin 2 → ℂ) =>
      exp 1 * expNegInvGlue q.1 + squareSum q.2 :=
    (contDiff_const.mul (expNegInvGlue.contDiff.comp contDiff_fst)).add
      (contDiff_squareSum.comp contDiff_snd)
  exact contDiffAt_const.add (contDiffAt_fst.mul (h.contDiffAt.log
    (add_pos_of_nonneg_of_pos (mul_nonneg (exp_pos 1).le (expNegInvGlue.nonneg _)) hp).ne'))

/-- The domain is open. -/
theorem isOpen_slowDomain : IsOpen slowDomain := by
  have h : IsOpen {p : ℝ × (Fin 2 → Fin 2 → ℂ) | 0 < squareSum p.2} :=
    isOpen_lt continuous_const (contDiff_squareSum.continuous.comp continuous_snd)
  exact ContinuousOn.isOpen_inter_preimage (fun p hp =>
    (contDiffAt_log_scale hp).continuousAt.continuousWithinAt) h isOpen_Ioi

/-- The scaled potential is smooth on the domain. -/
theorem contDiffOn_slowFamily : ContDiffOn ℝ ∞ (slowFamily ℓ) slowDomain := fun p hp =>
  (((ℓ.contDiff.contDiffAt.comp p contDiffAt_snd).pow 2).div (contDiffAt_log_scale hp.1)
    hp.2.ne').contDiffWithinAt

/-- The second derivative of the scaled potential is smooth on the domain. -/
theorem contDiffOn_sliceHessian_slowFamily :
    ContDiffOn ℝ ∞ (sliceHessian (slowFamily ℓ)) slowDomain :=
  contDiffOn_fderiv_slice isOpen_slowDomain (contDiffOn_fderiv_slice isOpen_slowDomain
    (contDiffOn_slowFamily ℓ))

/-- The potential in the scale `e^{s/2}`. -/
theorem slowPotential_smul {s : ℝ} (hs : 0 ≤ s) (W : Fin 2 → Fin 2 → ℂ) :
    slowPotential ℓ (exp (s / 2) • W) = exp s * (1 + s)⁻¹ * slowFamily ℓ ((1 + s)⁻¹, W) := by
  have h0 : 0 < 1 + s := by linarith
  have h1 : exp 1 * expNegInvGlue (1 + s)⁻¹ = exp (-s) := by
    rw [expNegInvGlue, if_neg (not_le.2 (inv_pos.2 h0)), inv_inv, ← exp_add]
    congr 1
    ring
  have h2 : exp (s / 2) ^ 2 = exp s := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : 0 < exp (-s) + squareSum W := add_pos_of_pos_of_nonneg (exp_pos _) (squareSum_nonneg W)
  have h4 : 1 + exp s * squareSum W = exp s * (exp (-s) + squareSum W) := by
    rw [mul_add, ← exp_add, add_neg_cancel, exp_zero]
  rw [slowPotential, slowFamily, squareSum_smul, h1, h2, h4, log_mul (exp_pos s).ne' h3.ne',
    log_exp, map_smul, smul_eq_mul, mul_pow, h2]
  have h5 : 1 + (s + log (exp (-s) + squareSum W)) =
      (1 + s) * (1 + (1 + s)⁻¹ * log (exp (-s) + squareSum W)) := by
    field_simp
    ring
  rw [h5, div_mul_eq_div_div]
  field_simp

/-- **The second derivative of the potential** in the scale `e^{s/2}`. -/
theorem fderiv_fderiv_slowPotential {s : ℝ} (hs : 0 ≤ s) (W : Fin 2 → Fin 2 → ℂ) :
    fderiv ℝ (fderiv ℝ (slowPotential ℓ)) (exp (s / 2) • W) =
      (1 + s)⁻¹ • sliceHessian (slowFamily ℓ) ((1 + s)⁻¹, W) := by
  have hν : exp (-(s / 2)) ∈ Ioc (0 : ℝ) 1 := ⟨exp_pos _, exp_le_one_iff.2 (by linarith)⟩
  have h1 := fderiv_fderiv_smul (g := slowPotential ℓ)
    (Γ := fun p => slowPotential ℓ (p.1⁻¹ • p.2)) (fun _ _ _ => rfl) hν W
  have h2 : (fun W => slowPotential ℓ ((exp (-(s / 2)))⁻¹ • W)) =
      (exp s * (1 + s)⁻¹) • fun W => slowFamily ℓ ((1 + s)⁻¹, W) := funext fun W => by
    rw [← exp_neg, neg_neg, slowPotential_smul ℓ hs]
    rfl
  rw [sliceHessian] at h1
  simp only [h2] at h1
  rw [fderiv_const_smul_field, fderiv_const_smul_field (F := (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ),
    Pi.smul_apply, ← exp_neg, neg_neg, ← exp_add, add_halves, mul_smul] at h1
  exact smul_right_injective _ (exp_pos s).ne' h1

/-- **The second derivative of the potential is bounded.** -/
theorem exists_norm_fderiv_fderiv_slowPotential_le :
    ∃ C, ∀ W u v, ‖fderiv ℝ (fderiv ℝ (slowPotential ℓ)) W u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → Fin 2 → ℂ) 1).exists_bound_of_continuousOn
    ((((contDiff_slowPotential ℓ).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuous.continuousOn)
  have hs : ContinuousOn (sliceHessian (slowFamily ℓ)) (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
    (contDiffOn_sliceHessian_slowFamily ℓ).continuousOn.mono fun p hp => mem_slowDomain hp.1.1 (by
      have h := norm_sq_le_sum_normSq p.2
      rwa [mem_sphere_zero_iff_norm.1 hp.2, one_pow] at h)
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
    (E := (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ) hs
  refine ⟨max C D, fun W u v => ?_⟩
  rcases le_total ‖W‖ 1 with hW | hW
  · refine (ContinuousLinearMap.le_opNorm₂ _ u v).trans ?_
    gcongr
    exact (hC W (by simpa using hW)).trans (le_max_left _ _)
  have h0 : 0 < ‖W‖ := one_pos.trans_le hW
  have hl : 0 ≤ 2 * log ‖W‖ := mul_nonneg two_pos.le (log_nonneg hW)
  have h1 : W = exp (2 * log ‖W‖ / 2) • ‖W‖⁻¹ • W := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, exp_log h0, smul_inv_smul₀ h0.ne']
  have h2 : (1 + 2 * log ‖W‖)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right hl)⟩
  rw [h1, fderiv_fderiv_slowPotential ℓ hl, smul_apply, smul_apply, norm_smul, norm_of_nonneg h2.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) h2.2).trans
    ((ContinuousLinearMap.le_opNorm₂ _ u v).trans ?_)
  gcongr
  exact (hD _ ⟨h2, by simp [norm_smul, h0.ne']⟩).trans (le_max_right _ _)

end FurtherProofs.ConeRate

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
