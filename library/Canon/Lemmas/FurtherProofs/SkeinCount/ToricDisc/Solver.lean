/-
The Cauchy-Riemann equations on the disc that belong to the toric brane of ℂ³.
-/
import Canon.Lemmas.FloerAnalysis.TR.CauchyKernel
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.BoundaryValues
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# A boundary value problem on the disc

For real `c` and smooth `f₁`, `f₂` with compact support in the open unit disc, the equations
`∂w₁/∂x + i ∂w₁/∂y = 2 c w₂ + f₁`, `∂w₂/∂x + i ∂w₂/∂y = f₂` with `w₂ = conj (z w₁)` on the circle
are solved by the Cauchy transform and reflection at the circle.

## Main results

* `SkeinCount.ToricDisc.homogeneous_solution`: the solutions of the homogeneous equations.
* `SkeinCount.ToricDisc.exists_potential`: the Cauchy transform and its reflection.
* `SkeinCount.ToricDisc.Potentials.exists_radius`, `SkeinCount.ToricDisc.Potentials.second_eq`: a
  solution for each solution of one real linear equation in the plane.
-/

open Metric Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology ComplexConjugate Convolution

noncomputable section

namespace SkeinCount.ToricDisc

/-- The operator `∂/∂x + i ∂/∂y`. -/
def dbar (w : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I

/-- The operator vanishes exactly on holomorphic functions. -/
theorem dbar_eq_zero_iff {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℝ w z) :
    dbar w z = 0 ↔ DifferentiableAt ℂ w z := by
  rw [differentiableAt_complex_iff_differentiableAt_real, dbar, smul_eq_mul]
  refine ⟨fun h => ⟨hw, ?_⟩, fun h => ?_⟩
  · linear_combination -Complex.I * h + fderiv ℝ w z Complex.I * Complex.I_mul_I
  · rw [h.2]
    linear_combination fderiv ℝ w z 1 * Complex.I_mul_I

/-- The operator is additive. -/
theorem dbar_add {v w : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) : dbar (fun x => v x + w x) z = dbar v z + dbar w z := by
  simp only [dbar, fderiv_fun_add hv hw, add_apply]
  ring

/-- The operator of a difference. -/
theorem dbar_sub {v w : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) : dbar (fun x => v x - w x) z = dbar v z - dbar w z := by
  simp only [dbar, fderiv_fun_sub hv hw, sub_apply]
  ring

/-- The product rule of the operator. -/
theorem dbar_mul {v w : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) :
    dbar (fun x => v x * w x) z = v z * dbar w z + w z * dbar v z := by
  simp only [dbar, fderiv_fun_mul hv hw, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The operator is complex linear. -/
theorem dbar_const_mul (a : ℂ) {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℝ w z) :
    dbar (fun x => a * w x) z = a * dbar w z := by
  rw [dbar_mul (differentiableAt_const a) hw]
  simp [dbar]

/-- The value of the operator on the conjugation. -/
theorem dbar_conj (z : ℂ) : dbar conj z = 2 := by
  have h : fderiv ℝ (fun x : ℂ => conj x) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.hasFDerivAt.fderiv
  simp only [dbar, h]
  simp
  norm_num

/-- The conjugation is real differentiable. -/
theorem differentiableAt_conj (z : ℂ) : DifferentiableAt ℝ (fun x : ℂ => conj x) z :=
  Complex.conjCLE.differentiableAt

/-- The homogeneous equations, with the boundary condition changed by a constant `δ`, are solved by
constants alone. -/
theorem homogeneous_solution {c : ℝ} {δ : ℂ} {w₁ w₂ : ℂ → ℂ}
    (h₁ : ContinuousOn w₁ (closedBall 0 1)) (h₂ : ContinuousOn w₂ (closedBall 0 1))
    (d₁ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ w₁ z)
    (d₂ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ w₂ z)
    (e₁ : ∀ z ∈ ball (0 : ℂ) 1, dbar w₁ z = 2 * c * w₂ z)
    (e₂ : ∀ z ∈ ball (0 : ℂ) 1, dbar w₂ z = 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, w₂ z = conj (z * w₁ z) + δ) :
    w₂ 0 = c * conj (w₂ 0) + δ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, w₂ z = w₂ 0 ∧ w₁ z = c * conj z * w₂ 0 := by
  set V : ℂ → ℂ := fun z => w₁ z - c * (conj z * w₂ z) with hV
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hconj : Continuous fun z : ℂ => conj z := Complex.continuous_conj
  have hVc : ContinuousOn V (closedBall 0 1) :=
    h₁.sub (continuousOn_const.mul (hconj.continuousOn.mul h₂))
  have hVd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ V z := fun z hz => by
    have h3 : DifferentiableAt ℝ (fun x => conj x * w₂ x) z :=
      (differentiableAt_conj z).mul (d₂ z hz)
    have h4 : DifferentiableAt ℝ (fun x => (c : ℂ) * (conj x * w₂ x)) z :=
      (differentiableAt_const _).mul h3
    refine (dbar_eq_zero_iff ((d₁ z hz).sub h4)).1 ((dbar_sub (d₁ z hz) h4).trans ?_)
    rw [dbar_const_mul _ h3, dbar_mul (differentiableAt_conj z) (d₂ z hz), e₁ z hz, e₂ z hz,
      show dbar (fun x : ℂ => conj x) z = 2 from dbar_conj z]
    ring
  have hW : DiffContOnCl ℂ w₂ (ball 0 1) :=
    ⟨fun z hz => ((dbar_eq_zero_iff (d₂ z hz)).1 (e₂ z hz)).differentiableWithinAt, hcl ▸ h₂⟩
  have hVD : DiffContOnCl ℂ V (ball 0 1) :=
    ⟨fun z hz => (hVd z hz).differentiableWithinAt, hcl ▸ hVc⟩
  set H : ℂ → ℂ := fun z => c * w₂ z + z * V z with hH
  have hHD : DiffContOnCl ℂ H (ball 0 1) :=
    ⟨(hW.1.const_mul _).add (differentiableOn_id.mul hVD.1),
      (continuousOn_const.mul hW.2).add (continuousOn_id.mul hVD.2)⟩
  have hHb : ∀ z ∈ sphere (0 : ℂ) 1, w₂ z = conj (H z) + δ := fun z hz => by
    have h1 : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
      norm_num
    rw [hb z hz, hH, hV]
    congr 2
    linear_combination (c * w₂ z) * h1
  have hWδ : DiffContOnCl ℂ (fun z => w₂ z - δ) (ball 0 1) :=
    ⟨hW.1.sub_const _, hW.2.sub continuousOn_const⟩
  have k1 := SeidelSmith.exists_eqOn_const_of_im_eq_zero (hWδ.add hHD) fun z hz => by
    simp [hHb z hz]
  have k2 := SeidelSmith.exists_eqOn_const_of_im_eq_zero ((hWδ.sub hHD).const_smul Complex.I)
    fun z hz => by
      simp [hHb z hz]
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, w₂ z = w₂ 0 ∧ H z = H 0 := fun z hz => by
    have h1 := k1 z hz
    have h2 := k2 z hz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    have h3 := mul_left_cancel₀ Complex.I_ne_zero h2
    constructor
    · linear_combination (h1 + h3) / 2
    · linear_combination (h1 - h3) / 2
  have hH0 : H 0 = c * w₂ 0 := by simp [hH]
  have hb0 : w₂ 0 = c * conj (w₂ 0) + δ := by
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h2 := hHb 1 (by simp)
    rw [(hw 1 h1).1, (hw 1 h1).2, hH0] at h2
    conv_lhs => rw [h2]
    rw [map_mul, Complex.conj_ofReal]
  refine ⟨hb0, fun z hz => ⟨(hw z hz).1, ?_⟩⟩
  have hV0 : EqOn V (fun _ => 0) (closedBall 0 1 \ {0}) := fun x hx => by
    have h1 : H x = H 0 := (hw x hx.1).2
    rw [hH0] at h1
    have h2 : x * V x = 0 := by
      have h3 : c * w₂ x + x * V x = c * w₂ 0 := h1
      rw [(hw x hx.1).1] at h3
      linear_combination h3
    exact (mul_eq_zero.1 h2).resolve_left hx.2
  have hV1 : V z = 0 := by
    refine hV0.of_subset_closure hVc continuousOn_const sdiff_subset ?_ hz
    have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
    rw [← hcl]
    exact closure_minimal ((hd.open_subset_closure_inter isOpen_ball).trans
      (closure_mono fun x hx => ⟨subset_closure hx.1, hx.2⟩)) isClosed_closure
  have h3 : w₁ z - c * (conj z * w₂ z) = 0 := hV1
  rw [(hw z hz).1] at h3
  linear_combination h3

/-- The function `c` solves `∂c/∂x + i ∂c/∂y = f`, and on the circle its conjugate is `z e`, with
`e` holomorphic near the closed disc. -/
structure IsPotential (f c e : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  dbar_eq : ∀ z, dbar c z = f z
  holomorphic : ∃ R > 1, DifferentiableOn ℂ e (ball 0 R)
  circle : ∀ z ∈ sphere (0 : ℂ) 1, conj (c z) = z * e z

/-- A smooth function with compact support in the open unit disc has a potential: the Cauchy
transform. -/
theorem exists_potential {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ ball 0 1) :
    ∃ c e, IsPotential f c e := by
  obtain ⟨r, hr, hsr⟩ := exists_lt_subset_ball (isClosed_tsupport f) hs
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans ball_subset_closedBall)
  set k : ℂ → ℂ := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * t⁻¹ with hk
  have hkl : LocallyIntegrable k := by
    simpa [hk, Pi.smul_def] using
      FloerAnalysis.locallyIntegrable_inv.smul ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  set L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℂ with hL
  refine ⟨k ⋆[L] f, fun z => ∫ x, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x) / (1 - z * conj x),
    hc.contDiff_convolution_right L hkl hf, fun z => ?_, ?_, fun z hz => ?_⟩
  · have hd := hc.hasFDerivAt_convolution_right L hkl (hf.of_le (by simp)) z
    have hi : Integrable fun t => L.precompR ℂ (k t) (fderiv ℝ f (z - t)) :=
      (hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hkl
        (hf.continuous_fderiv (by simp)) z
    have hvd : ∀ t : ℂ, ∀ e, fderiv ℝ (fun w => f (z - w)) t e = -fderiv ℝ f (z - t) e :=
      fun t e => by
        have h : HasFDerivAt (fun w => f (z - w))
            ((fderiv ℝ f (z - t)).comp (-ContinuousLinearMap.id ℝ ℂ)) t :=
          ((hf.differentiable (by simp)) (z - t)).hasFDerivAt.comp t
            ((hasFDerivAt_id t).const_sub z)
        simp [h.fderiv]
    have key := FloerAnalysis.integral_inv_smul_dbar
      ((hf.of_le (by simp)).comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft z))
    simp only [Function.comp_def, id_eq, hvd, sub_zero] at key
    change fderiv ℝ (k ⋆[L] f) z 1 + Complex.I • fderiv ℝ (k ⋆[L] f) z Complex.I = _
    rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply hi, ← integral_smul, ← integral_add
        (hi.apply_continuousLinearMap 1) (show Integrable fun t =>
          Complex.I • (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) Complex.I from
          (hi.apply_continuousLinearMap Complex.I).smul Complex.I)]
    have e : ∀ t, (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) 1 +
        Complex.I • (L.precompR ℂ (k t) (fderiv ℝ f (z - t))) Complex.I =
          (-(2 * Real.pi)⁻¹ : ℝ) • (t⁻¹ • (-fderiv ℝ f (z - t) 1 +
            Complex.I • -fderiv ℝ f (z - t) Complex.I)) := fun t => by
      change k t • fderiv ℝ f (z - t) 1 + Complex.I • k t • fderiv ℝ f (z - t) Complex.I = _
      simp only [hk, ← Complex.coe_smul]
      match_scalars <;> ring
    simp only [e, integral_smul, key, smul_smul]
    rw [show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul]
  · set ρ := max r 0 with hρ
    have hρ0 : 0 ≤ ρ := le_max_right _ _
    have hρ1 : ρ < 1 := max_lt hr one_pos
    set m := (1 - ρ) / (1 + ρ) with hm
    have hm0 : 0 < m := div_pos (by linarith) (by linarith)
    have hR : ∀ z ∈ ball (0 : ℂ) (2 / (1 + ρ)), ∀ x, f x ≠ 0 →
        ‖x‖ ≤ 1 ∧ m ≤ ‖1 - z * conj x‖ := fun z hz x hx => by
      have h1 : ‖x‖ < r := mem_ball_zero_iff.1 (hsr (subset_tsupport f hx))
      have h2 : ‖x‖ ≤ ρ := h1.le.trans (le_max_left _ _)
      refine ⟨h2.trans hρ1.le, ?_⟩
      have h3 : ‖z * conj x‖ ≤ 2 / (1 + ρ) * ρ := by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (mem_ball_zero_iff.1 hz).le h2 (norm_nonneg _) (by positivity)
      have h4 := norm_sub_norm_le (1 : ℂ) (z * conj x)
      have h5 : m = 1 - 2 / (1 + ρ) * ρ := by
        rw [hm]
        field_simp
        ring
      rw [norm_one] at h4
      linarith
    have hmeas : ∀ (g : ℂ → ℂ), Continuous g → ∀ (n : ℕ) (z : ℂ),
        AEStronglyMeasurable (fun x => g x / (1 - z * conj x) ^ n) volume := fun g hg n z =>
      (hg.measurable.div ((measurable_const.sub (measurable_const.mul
        Complex.continuous_conj.measurable)).pow_const n)).aestronglyMeasurable
    have hfc : Continuous fun x => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x) :=
      continuous_const.mul (Complex.continuous_conj.comp hf.continuous)
    have hfi : Integrable fun x => ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x)‖ := by
      refine (hfc.integrable_of_hasCompactSupport ?_).norm
      exact (hc.comp_left (g := fun y => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj y) (by simp))
    refine ⟨2 / (1 + ρ), (one_lt_div (by linarith)).2 (by linarith), fun z hz => ?_⟩
    have hbound : ∀ (n : ℕ), ∀ w ∈ ball (0 : ℂ) (2 / (1 + ρ)), ∀ x,
        ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x) * conj x ^ n / (1 - w * conj x) ^ (n + 1)‖ ≤
          ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x)‖ * (m ^ (n + 1))⁻¹ := fun n w hw x => by
      by_cases hx : f x = 0
      · simp [hx]
      obtain ⟨h1, h2⟩ := hR w hw x hx
      rw [norm_div, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, div_eq_mul_inv]
      refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
      · exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)
      · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm0.le h2 _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := fun z x => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x) / (1 - z * conj x))
      (F' := fun z x => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * conj (f x) * conj x ^ 1 /
        (1 - z * conj x) ^ (1 + 1))
      (isOpen_ball.mem_nhds hz) (Eventually.of_forall fun w => by simpa using hmeas _ hfc 1 w) ?_
      (hmeas _ (hfc.mul (Complex.continuous_conj.pow 1)) 2 z)
      (Eventually.of_forall fun x w hw => hbound 1 w hw x) (hfi.mul_const _)
      (Eventually.of_forall fun x w hw => ?_)).2.differentiableAt.differentiableWithinAt
    · refine (hfi.mul_const (m ^ (0 + 1))⁻¹).mono' (by simpa using hmeas _ hfc 1 z)
        (Eventually.of_forall fun x => ?_)
      simpa using hbound 0 z hz x
    · by_cases hx : f x = 0
      · simpa [hx] using hasDerivAt_const w (0 : ℂ)
      have h1 : 1 - w * conj x ≠ 0 := norm_pos_iff.1 (hm0.trans_le (hR w hw x hx).2)
      refine ((hasDerivAt_const w _).div (((hasDerivAt_id w).mul_const (conj x)).const_sub 1)
        h1).congr_deriv ?_
      simp
  · have h1 : (k ⋆[L] f) z = ∫ x, k (z - x) * f x := by
      rw [convolution_def, ← integral_sub_left_eq_self _ volume z]
      simp [hL]
    rw [h1, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
      norm_num
    have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h2
    have h3 : 1 - z * conj x = z * (conj z - conj x) := by linear_combination -h2
    simp only [hk, map_mul, map_inv₀, map_sub, Complex.conj_ofReal, h3]
    rw [mul_div_assoc', mul_div_mul_left _ _ hz0]
    ring

/-- Potentials for the right-hand sides `f₁`, `f₂`. -/
structure Potentials (f₁ f₂ : ℂ → ℂ) where
  /-- The potential of `f₁`. -/
  a : ℂ → ℂ
  /-- Its reflection. -/
  α : ℂ → ℂ
  /-- The potential of `conj z f₂`. -/
  b : ℂ → ℂ
  /-- Its reflection. -/
  β : ℂ → ℂ
  /-- The potential of `f₂`. -/
  c : ℂ → ℂ
  /-- Its reflection. -/
  γ : ℂ → ℂ
  isPotential_a : IsPotential f₁ a α
  isPotential_b : IsPotential (fun z => conj z * f₂ z) b β
  isPotential_c : IsPotential f₂ c γ

namespace Potentials

variable {f₁ f₂ : ℂ → ℂ} (P : Potentials f₁ f₂) (t : ℝ) (B : ℂ)

/-- The second component of the solution. -/
def second (z : ℂ) : ℂ :=
  P.c z + t * (z * P.γ z) + (P.α z - P.α 0 - t * (P.β z - P.β 0)) + B

/-- The first component of the solution. -/
def first (z : ℂ) : ℂ :=
  P.a z - t * P.b z + (1 - t ^ 2) * P.γ z - t * (dslope P.α 0 z - t * dslope P.β 0 z) +
    t * (conj z * P.second t B z)

/-- The value of the second component at the origin. -/
theorem second_zero : P.second t B 0 = P.c 0 + B := by
  simp [second]

/-- The boundary condition, up to a constant. -/
theorem second_eq {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    P.second t B z =
      conj (z * P.first t B z) + (B - (P.α 0 - t * P.β 0 + t * conj B)) := by
  have h0 : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
    norm_num
  have h1 : z * dslope P.α 0 z = P.α z - P.α 0 := by
    simpa using sub_smul_dslope P.α 0 z
  have h2 : z * dslope P.β 0 z = P.β z - P.β 0 := by
    simpa using sub_smul_dslope P.β 0 z
  have ha := P.isPotential_a.circle z hz
  have hb := P.isPotential_b.circle z hz
  have hc := P.isPotential_c.circle z hz
  have hc' : conj (z * P.γ z) = P.c z := by rw [← hc, Complex.conj_conj]
  have e1 : z * P.first t B z = z * P.a z - t * (z * P.b z) + (1 - t ^ 2) * (z * P.γ z) -
      t * ((P.α z - P.α 0) - t * (P.β z - P.β 0)) + t * P.second t B z := by
    rw [first, ← h1, ← h2]
    linear_combination (t * P.second t B z) * h0
  have e2 : conj (P.second t B z) = z * P.γ z + t * P.c z +
      conj (P.α z - P.α 0 - t * (P.β z - P.β 0)) + conj B := by
    rw [second, map_add, map_add, map_add, map_mul, Complex.conj_ofReal, hc, hc']
  rw [e1, map_add, map_sub, map_add, map_sub, map_mul, map_mul _ (t : ℂ), map_mul _ (t : ℂ),
    map_mul _ (t : ℂ), e2, map_mul _ (1 - (t : ℂ) ^ 2), hc', map_mul, ha, hb]
  simp only [map_sub, map_one, map_pow, Complex.conj_ofReal, map_mul]
  rw [second]
  linear_combination -(P.α z - t * P.β z) * h0

/-- The solution is smooth near the closed disc and solves the equations there. -/
theorem exists_radius : ∃ R > 1, ContDiffOn ℝ ∞ (P.first t B) (ball 0 R) ∧
    ContDiffOn ℝ ∞ (P.second t B) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R,
      dbar (P.second t B) z = f₂ z ∧ dbar (P.first t B) z = 2 * t * P.second t B z + f₁ z := by
  obtain ⟨r₁, h₁, hα⟩ := P.isPotential_a.holomorphic
  obtain ⟨r₂, h₂, hβ⟩ := P.isPotential_b.holomorphic
  obtain ⟨r₃, h₃, hγ⟩ := P.isPotential_c.holomorphic
  set R := min r₁ (min r₂ r₃) with hR
  have hR1 : 1 < R := lt_min h₁ (lt_min h₂ h₃)
  have hα : DifferentiableOn ℂ P.α (ball 0 R) := hα.mono (ball_subset_ball (min_le_left _ _))
  have hβ : DifferentiableOn ℂ P.β (ball 0 R) :=
    hβ.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ : DifferentiableOn ℂ P.γ (ball 0 R) :=
    hγ.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  have h0 : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (one_pos.trans hR1)
  -- the holomorphic parts
  have hg : DifferentiableOn ℂ
      (fun z => t * (z * P.γ z) + (P.α z - P.α 0 - t * (P.β z - P.β 0)) + B) (ball 0 R) :=
    ((((differentiableOn_id.mul hγ).const_mul _)).add
      ((hα.sub_const _).sub ((hβ.sub_const _).const_mul _))).add_const _
  have hk : DifferentiableOn ℂ (fun z => (1 - t ^ 2) * P.γ z -
      t * (dslope P.α 0 z - t * dslope P.β 0 z)) (ball 0 R) :=
    (hγ.const_mul _).sub ((((Complex.differentiableOn_dslope h0).2 hα).sub
      (((Complex.differentiableOn_dslope h0).2 hβ).const_mul _)).const_mul _)
  have hs : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) → ContDiffOn ℝ ∞ g (ball 0 R) :=
    fun g hg => (hg.contDiffOn isOpen_ball).restrict_scalars ℝ
  have e₂ : P.second t B = fun z => P.c z +
      (t * (z * P.γ z) + (P.α z - P.α 0 - t * (P.β z - P.β 0)) + B) := by
    funext z
    rw [second]
    ring
  have e₁ : P.first t B = fun z => (P.a z - t * P.b z) + (((1 - t ^ 2) * P.γ z -
      t * (dslope P.α 0 z - t * dslope P.β 0 z)) + t * (conj z * P.second t B z)) := by
    funext z
    rw [first]
    ring
  have hsec : ContDiffOn ℝ ∞ (P.second t B) (ball 0 R) := by
    rw [e₂]
    exact P.isPotential_c.contDiff.contDiffOn.add (hs _ hg)
  have hcs : ContDiffOn ℝ ∞ (fun z => conj z * P.second t B z) (ball 0 R) :=
    (Complex.conjCLE.contDiff.contDiffOn).mul hsec
  have hfst : ContDiffOn ℝ ∞ (P.first t B) (ball 0 R) := by
    rw [e₁]
    exact (P.isPotential_a.contDiff.sub
      (contDiff_const.mul P.isPotential_b.contDiff)).contDiffOn.add
        ((hs _ hk).add (contDiffOn_const.mul hcs))
  refine ⟨R, hR1, hfst, hsec, fun z hz => ?_⟩
  have hn := isOpen_ball.mem_nhds hz
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g (ball 0 R) → DifferentiableAt ℝ g z := fun hg =>
    (hg.contDiffAt hn).differentiableAt (by simp)
  have dc := P.isPotential_c.contDiff.differentiable (by simp) z
  have da := P.isPotential_a.contDiff.differentiable (by simp) z
  have db := P.isPotential_b.contDiff.differentiable (by simp) z
  have k₂ : dbar (P.second t B) z = f₂ z := by
    rw [e₂, dbar_add dc (d (hs _ hg)), P.isPotential_c.dbar_eq,
      (dbar_eq_zero_iff (d (hs _ hg))).2 (hg.differentiableAt hn), add_zero]
  refine ⟨k₂, ?_⟩
  have dtb : DifferentiableAt ℝ (fun x => (t : ℂ) * P.b x) z := db.const_mul _
  have dab : DifferentiableAt ℝ (fun x => P.a x - t * P.b x) z := da.sub dtb
  have dts : DifferentiableAt ℝ (fun x => (t : ℂ) * (conj x * P.second t B x)) z :=
    (d hcs).const_mul _
  have dk := d (hs _ hk)
  have dks : DifferentiableAt ℝ (fun x => ((1 - (t : ℂ) ^ 2) * P.γ x -
      t * (dslope P.α 0 x - t * dslope P.β 0 x)) + t * (conj x * P.second t B x)) z := dk.add dts
  rw [e₁, dbar_add dab dks, dbar_sub da dtb, dbar_const_mul _ db, dbar_add dk dts,
    dbar_const_mul _ (d hcs), dbar_mul (differentiableAt_conj z) (d hsec), k₂,
    (dbar_eq_zero_iff dk).2 (hk.differentiableAt hn), P.isPotential_a.dbar_eq,
    P.isPotential_b.dbar_eq, show dbar (fun x : ℂ => conj x) z = 2 from dbar_conj z]
  ring

/-- The potentials of `f₁ - p ψ` and `f₂`, when `h` is a potential of `ψ` with reflection `1`. -/
def sub {ψ h : ℂ → ℂ} (hψ : IsPotential ψ h fun _ => 1) (p : ℝ) :
    Potentials (fun z => f₁ z - p * ψ z) f₂ where
  a z := P.a z - p * h z
  α z := P.α z - p
  b := P.b
  β := P.β
  c := P.c
  γ := P.γ
  isPotential_a := by
    refine ⟨P.isPotential_a.contDiff.sub (contDiff_const.mul hψ.contDiff), fun z => ?_, ?_,
      fun z hz => ?_⟩
    · have hd := hψ.contDiff.differentiable (by simp) z
      have hp : DifferentiableAt ℝ (fun x => (p : ℂ) * h x) z := hd.const_mul _
      rw [dbar_sub (P.isPotential_a.contDiff.differentiable (by simp) z) hp, dbar_const_mul _ hd,
        P.isPotential_a.dbar_eq, hψ.dbar_eq]
    · obtain ⟨R, hR, hα⟩ := P.isPotential_a.holomorphic
      exact ⟨R, hR, hα.sub_const _⟩
    · rw [map_sub, map_mul, Complex.conj_ofReal, P.isPotential_a.circle z hz, hψ.circle z hz]
      ring
  isPotential_b := P.isPotential_b
  isPotential_c := P.isPotential_c

end Potentials

/-- Smooth functions with compact support in the open disc have potentials. -/
theorem nonempty_potentials {f₁ f₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ∞ f₁) (s₁ : tsupport f₁ ⊆ ball 0 1)
    (h₂ : ContDiff ℝ ∞ f₂) (s₂ : tsupport f₂ ⊆ ball 0 1) : Nonempty (Potentials f₁ f₂) := by
  obtain ⟨a, α, ha⟩ := exists_potential h₁ s₁
  obtain ⟨b, β, hb⟩ := exists_potential (Complex.conjCLE.contDiff.mul h₂)
    ((closure_mono (Function.support_mul_subset_right _ _)).trans s₂)
  obtain ⟨c, γ, hc⟩ := exists_potential h₂ s₂
  exact ⟨⟨a, α, b, β, c, γ, ha, hb, hc⟩⟩

/-- A smooth function that is `1 / z` outside the disc of radius `1 / 2`. -/
def pole (z : ℂ) : ℂ := Real.smoothTransition (8 * Complex.normSq z - 1) / z

/-- The smoothed pole is smooth. -/
theorem contDiff_pole : ContDiff ℝ ∞ pole := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    simp only [funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ x in 𝓝 z, 8 * Complex.normSq x - 1 < 0 := by
      refine (continuous_const.mul Complex.continuous_normSq |>.sub
        continuous_const).continuousAt.eventually (gt_mem_nhds ?_)
      simp [hz]
    filter_upwards [h1] with x hx
    rw [pole, Real.smoothTransition.zero_of_nonpos hx.le, Complex.ofReal_zero, zero_div]
  · have e : pole = fun x => ((Real.smoothTransition (8 * Complex.normSq x - 1) : ℝ) : ℂ) * x⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hn).sub contDiff_const))).contDiffAt.mul (contDiffAt_inv ℝ hz)

/-- The smoothed pole is a potential of its derivative, with reflection `1`. -/
theorem isPotential_pole : IsPotential (dbar pole) pole fun _ => 1 := by
  refine ⟨contDiff_pole, fun _ => rfl, ⟨2, one_lt_two, differentiableOn_const _⟩, fun z hz => ?_⟩
  have h1 : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
    norm_num
  have h2 : z * conj z = 1 := by rw [Complex.mul_conj, h1, Complex.ofReal_one]
  rw [pole, h1, Real.smoothTransition.one_of_one_le (by norm_num), Complex.ofReal_one, map_div₀,
    map_one, mul_one, one_div, inv_eq_of_mul_eq_one_left h2]

/-- The derivative of the smoothed pole is smooth. -/
theorem contDiff_dbar_pole : ContDiff ℝ ∞ (dbar pole) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ pole) := contDiff_pole.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

/-- The derivative of the smoothed pole has its support in the open disc. -/
theorem tsupport_dbar_pole : tsupport (dbar pole) ⊆ ball 0 1 := by
  refine (closure_minimal (fun z hz => ?_)
    isClosed_closedBall : _ ⊆ closedBall (0 : ℂ) (1 / 2)).trans
      (closedBall_subset_ball (by norm_num))
  by_contra h
  refine hz ?_
  have h1 : 1 / 2 < ‖z‖ := by simpa using h
  have h2 : pole =ᶠ[𝓝 z] fun x => 1 / x := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with x hx
    rw [pole, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 : DifferentiableAt ℂ pole z :=
    ((differentiableAt_const _).div differentiableAt_id hz0).congr_of_eventuallyEq h2
  exact (dbar_eq_zero_iff (h3.restrictScalars ℝ)).2 h3

end SkeinCount.ToricDisc
