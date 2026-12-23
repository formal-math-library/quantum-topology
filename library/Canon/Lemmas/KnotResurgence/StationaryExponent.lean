/-
The critical points of the state integral are the stationary points of its leading exponent.
-/
import Canon.KnotResurgence.CriticalPoint
import Canon.Lemmas.KnotResurgence.QuadraticForm
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The stationary points of the leading exponent

At order `ħ⁻¹` the exponent of Dimofte and Garoufalidis's state integral is, up to a constant,
`-π i Z · B⁻¹ ν + Z · B⁻¹ A Z / 2 + ∑ⱼ Li₂(e^(-Zⱼ))`.  The derivative of a branch of `Li₂(e^(-w))`
is a logarithm of `1 - e^(-w)`, and a function with such a derivative is a branch up to a constant.

## Main results

* `NeumannZagierDatum.mem_criticalPoints_iff_stationary_exponent`: the critical points are the
  points where this exponent is stationary, for branches of the dilogarithm.
-/

open Complex Matrix

open scoped Real Topology

namespace NeumannZagierDatum

/-- Every logarithm of `1 - e^(-z)` is the derivative at `z` of a branch of `Li₂(e^(-w))`. -/
theorem exists_dilogarithm_branch {z a : ℂ} (h : exp a = 1 - exp (-z)) :
    ∃ L : ℂ → ℂ, (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ L w ∧ exp (deriv L w) = 1 - exp (-w)) ∧
      deriv L z = a := by
  have hg : ContinuousAt (fun w : ℂ => (1 - exp (-w)) / exp a) z := by fun_prop
  have hz : (1 - exp (-z)) / exp a = 1 := by rw [← h, div_self (exp_ne_zero a)]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.eventually_mem (isOpen_slitPlane.mem_nhds (by rw [hz]; exact one_mem_slitPlane)))
  have hq : Differentiable ℂ fun w : ℂ => (1 - exp (-w)) / exp a :=
    Differentiable.div_const (by fun_prop) _
  obtain ⟨L, hL⟩ := DifferentiableOn.isExactOn_ball (f := fun w => a + log ((1 - exp (-w)) / exp a))
    fun w hw => (((hq w).clog (hball w hw)).const_add a).differentiableWithinAt
  have hd : ∀ w ∈ Metric.ball z r, deriv L w = a + log ((1 - exp (-w)) / exp a) :=
    fun w hw => (hL w hw).deriv
  refine ⟨L, Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun w hw =>
    ⟨(hL w hw).differentiableAt, ?_⟩⟩, ?_⟩
  · rw [hd w hw, exp_add, exp_log (slitPlane_ne_zero (hball w hw)),
      mul_div_cancel₀ _ (exp_ne_zero a)]
  · rw [hd z (Metric.mem_ball_self hr), hz, log_one, add_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **The critical points are the stationary points of the leading exponent**, for some branches
`L j` of the dilogarithms `Li₂(e^(-w))` near the coordinates of the point. -/
theorem mem_criticalPoints_iff_stationary_exponent (hB : D.B.det ≠ 0) {Z : ι → ℂ} :
    Z ∈ D.criticalPoints ↔ ∃ L : ι → ℂ → ℂ,
      (∀ j, ∀ᶠ w in 𝓝 (Z j),
        DifferentiableAt ℂ (L j) w ∧ exp (deriv (L j) w) = 1 - exp (-w)) ∧
      HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ =>
        -(π * I) * (Y ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) +
          Y ⬝ᵥ ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ)) *ᵥ Y / 2 +
          ∑ j, L j (Y j)) 0 Z := by
  set B := D.B.map (Int.cast : ℤ → ℂ)
  set A := D.A.map (Int.cast : ℤ → ℂ)
  set b := B⁻¹ *ᵥ fun j => (D.ν j : ℂ) with hb
  set Q := B⁻¹ * A with hQ
  have hu : IsUnit B.det :=
    isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have hQt : Qᵀ = Q := ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB
  -- the derivative is the product with the gradient
  have key : ∀ L : ι → ℂ → ℂ, (∀ j, DifferentiableAt ℂ (L j) (Z j)) →
      (HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => -(π * I) * (Y ⬝ᵥ b) + Y ⬝ᵥ Q *ᵥ Y / 2 +
        ∑ j, L j (Y j)) 0 Z ↔ -(π * I) • b + Q *ᵥ Z + (fun j => deriv (L j) (Z j)) = 0) := by
    intro L hL
    have hp : ∀ j, HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => Y j) (.proj j) Z :=
      fun j => hasFDerivAt_apply j Z
    have hf := ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hp j).mul_const (b j)).const_mul (-(π * I))).add
      (((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hp j).mul
        (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hp k).const_mul (Q j k))).mul_const
          (2 : ℂ)⁻¹).add
        (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          (hL j).hasDerivAt.comp_hasFDerivAt Z (hp j)))
    have hsymm : ∀ v : ι → ℂ, Z ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ Z := fun v => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQt, dotProduct_comm]
    have hf' : HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => -(π * I) * (Y ⬝ᵥ b) + Y ⬝ᵥ Q *ᵥ Y / 2 +
        ∑ j, L j (Y j)) (∑ j, (-(π * I) • b + Q *ᵥ Z + fun j => deriv (L j) (Z j)) j •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) Z := by
      refine (hf.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
      · ext v
        have h := hsymm v
        simp only [dotProduct, mulVec, mul_comm (v _)] at h
        simp [mulVec, dotProduct, Finset.sum_add_distrib, add_mul, h, mul_assoc, ← Finset.mul_sum]
        ring
      · simp [dotProduct, mulVec, div_eq_mul_inv, add_assoc]
    refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
    · simpa [Pi.single_apply] using
        congrArg (fun p : (ι → ℂ) →L[ℂ] ℂ => p (Pi.single i 1)) (hf'.unique h)
    · exact hf'.congr_fderiv (by ext; simp only [h]; simp)
  have hQZ : B *ᵥ Q *ᵥ Z = A *ᵥ Z := by
    rw [mulVec_mulVec, hQ, mul_nonsing_inv_cancel_left _ _ hu]
  have hBb : B *ᵥ b = fun j => (D.ν j : ℂ) := by
    rw [hb, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  -- multiplication by `B` gives the equation
  have heq : ∀ Y : ι → ℂ, -(π * I) • b + Q *ᵥ Z + Y = 0 ↔
      ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Y j) = π * I * D.ν i := fun Y => by
    rw [← (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)).eq_iff, mulVec_zero,
      mulVec_add, mulVec_add, mulVec_smul, hBb, hQZ, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mulVec, dotProduct, A, B,
      map_apply, Finset.sum_add_distrib]
    rw [add_assoc, neg_mul, neg_add_eq_zero, eq_comm]
  constructor
  · rintro ⟨Y, hY, h⟩
    choose L hL hL' using fun j => exists_dilogarithm_branch (hY j)
    refine ⟨L, hL, (key L fun j => (hL j).self_of_nhds.1).2 ?_⟩
    rw [funext hL']
    exact (heq Y).2 h
  · rintro ⟨L, hL, h⟩
    exact ⟨_, fun j => (hL j).self_of_nhds.2,
      (heq _).1 ((key L fun j => (hL j).self_of_nhds.1).1 h)⟩

end NeumannZagierDatum
