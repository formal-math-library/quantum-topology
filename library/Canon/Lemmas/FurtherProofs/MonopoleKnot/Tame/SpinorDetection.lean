/-
A sequence of tame perturbations whose values detect spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasOrbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CurveTotal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveInvariance

/-!
# Tame perturbations detect spinors

The waves of a phase atlas give a sequence of tame perturbations.  At a pair whose spinor `Φ` is not
zero, a spinor is zero if it is orthogonal to `i Φ` and to the spinors of the values of all these
perturbations.

## Main result

* `FurtherProofs.MonopoleKnot.exists_detecting_isTame`: the perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Real Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The derivative of an integral of cosines. -/
theorem hasDerivAt_integral_cos {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (τ a b : ℝ) : HasDerivAt (fun r => ∫ α in Icc a b, Real.cos (τ * (F α + r * G α)))
      (-(τ * ∫ α in Icc a b, G α * Real.sin (τ * F α))) 0 := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Icc a b) :=
    hf.continuousOn.integrableOn_Icc
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc a b))
    (F := fun r α => Real.cos (τ * (F α + r * G α))) (x₀ := 0) (s := univ)
    (F' := fun r α => -Real.sin (τ * (F α + r * G α)) * (τ * G α)) (bound := fun α => |τ * G α|)
    univ_mem (.of_forall fun r => (hi (by fun_prop)).1) (hi (by fun_prop)) (hi (by fun_prop)).1
    (ae_of_all _ fun α r _ => ?_) (hi (by fun_prop)) (ae_of_all _ fun α r _ => ?_)).2
  · refine h.congr_deriv ?_
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    simp only [zero_mul, add_zero]
    ring
  · rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · simpa using (((hasDerivAt_id r).mul_const (G α)).const_add (F α)).const_mul τ |>.cos

/-- The derivative of an integral of sines. -/
theorem hasDerivAt_integral_sin {F G c : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hc : Continuous c) (a b : ℝ) :
    HasDerivAt (fun r => ∫ α in Icc a b, G α * Real.sin (c α + r * F α))
      (∫ α in Icc a b, G α * (Real.cos (c α) * F α)) 0 := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Icc a b) :=
    hf.continuousOn.integrableOn_Icc
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc a b))
    (F := fun r α => G α * Real.sin (c α + r * F α)) (x₀ := 0) (s := univ)
    (F' := fun r α => G α * (Real.cos (c α + r * F α) * F α)) (bound := fun α => |G α| * |F α|)
    univ_mem (.of_forall fun r => (hi (by fun_prop)).1) (hi (by fun_prop)) (hi (by fun_prop)).1
    (ae_of_all _ fun α r _ => ?_) (hi (by fun_prop)) (ae_of_all _ fun α r _ => ?_)).2
  · simpa only [zero_mul, add_zero] using h
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.abs_cos_le_one _)) (abs_nonneg _)
  · simpa using ((((hasDerivAt_id r).mul_const (F α)).const_add (c α)).sin).const_mul (G α)

/-- If an integral vanishes for arbitrarily small frequencies, so does its limit. -/
private theorem integral_mul_eq_zero {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    {a b : ℝ} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[≠] 0))
    (h : ∀ m, ∫ α in Icc a b, G α * Real.sin (τ m * F α) = 0) :
    ∫ α in Icc a b, G α * F α = 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_integral_sin hF hG
    (continuous_const (y := 0)) a b)).comp hτ
  simp only [Function.comp_def, zero_add, h, zero_mul, Real.sin_zero, mul_zero, integral_zero,
    sub_zero, smul_zero, Real.cos_zero, one_mul] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- The scalar product of trigonometric polynomials. -/
theorem integral_circle (t b c b' c' : ℝ) : ∫ α in Icc (-π) π,
    (Real.cos α * b' + Real.sin α * c') * (t + (Real.cos α * b + Real.sin α * c)) =
      π * (b * b' + c * c') := by
  have h (α : ℝ) : HasDerivAt (fun α => t * (Real.sin α * b' - Real.cos α * c') +
      b * b' * ((α + Real.sin α * Real.cos α) / 2) + c * c' * ((α - Real.sin α * Real.cos α) / 2) +
        (b * c' + c * b') * (Real.sin α ^ 2 / 2))
      ((Real.cos α * b' + Real.sin α * c') * (t + (Real.cos α * b + Real.sin α * c))) α := by
    have hs := Real.hasDerivAt_sin α
    have hc := Real.hasDerivAt_cos α
    refine ((((((hs.mul_const b').sub (hc.mul_const c')).const_mul t).add
      ((((hasDerivAt_id α).add (hs.mul hc)).div_const 2).const_mul (b * b'))).add
        ((((hasDerivAt_id α).sub (hs.mul hc)).div_const 2).const_mul (c * c'))).add
          (((hs.pow 2).div_const 2).const_mul (b * c' + c * b'))).congr_deriv ?_
    simp
    linear_combination (-(b * b' + c * c') / 2) * Real.sin_sq_add_cos_sq α
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => h α)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- Scalar products with continuous functions are integrable. -/
private theorem integrable_inner {Y H : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] {g ψ : Y → H} (hg : Continuous g)
    (hψ : Integrable ψ μ) : Integrable (fun y => ⟪g y, ψ y⟫) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (hψ.norm.const_mul C).mono' (hg.aestronglyMeasurable.inner hψ.1) (ae_of_all _ fun y =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC y trivial) (norm_nonneg _)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

namespace PhaseAtlas

variable (P : PhaseAtlas e)

include he in
/-- The factors of a smooth form are smooth. -/
private theorem contMDiff_factor {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (k : Fin P.card) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (P.factor k a) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul
    contDiff_const).cexp.contMDiff.comp ((P.isSmoothing_phase k).contMDiff he ha)

variable (u) in
/-- The spinor against which a test function integrates the spinors of the pairs with the form
`a`. -/
def testSpinor (a : Y → Fin 3 → ℝ) (v : Y → P.Test) (y : Y) : ℍ[ℝ] :=
  ∑ k, P.weight k y • spinorSMul (direction he u y) (conj (P.factor k a y)) ((v y).2.1 k)

variable (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- The terms of the spinor of a test function. -/
private theorem contMDiff_spinorSMul_factor {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) (k : Fin P.card) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y => spinorSMul (direction he u y) (conj (P.factor k a y)) ((v y).2.1 k) :=
  contMDiff_spinorSMul (contMDiff_direction he u hu.1 hu.2)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp (P.contMDiff_factor he ha k))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.card => ℍ[ℝ]) k ∘L
      ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hv)

/-- The spinor of a test function is smooth. -/
theorem contMDiff_testSpinor {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P.testSpinor he u a v) :=
  contMDiff_finsetSum fun k _ => (P.contMDiff_weight k).smul
    (P.contMDiff_spinorSMul_factor he hu ha hv k)

/-- The integrals as a function of the number in front of the spinors. -/
private theorem total_eq_add {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) (w : ℂ) : P.total he u v w x = P.total he u v 0 x +
      ∫ y, ⟪spinorSMul (direction he u y) w (P.testSpinor he u x.1 v y), x.2 y⟫
        ∂frameVolume e := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  have h0 (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) : spinorSMul n 0 ψ = 0 := by simp [spinorSMul]
  have h1 (k : Fin P.card) (y : Y) : P.weight k y * ⟪spinorSMul (direction he u y) w ((v y).2.1 k),
      spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y)⟫ =
      ⟪P.weight k y • spinorSMul (direction he u y) w (spinorSMul (direction he u y)
        (conj (P.factor k x.1 y)) ((v y).2.1 k)), x.2 y⟫ := by
    rw [inner_spinorSMul_right, inner_smul_left, spinorSMul_spinorSMul (hn1 y),
      spinorSMul_spinorSMul (hn1 y), mul_comm w]
    rfl
  have h2 (y : Y) : spinorSMul (direction he u y) w (P.testSpinor he u x.1 v y) =
      ∑ k, P.weight k y • spinorSMul (direction he u y) w (spinorSMul (direction he u y)
        (conj (P.factor k x.1 y)) ((v y).2.1 k)) := by
    simp only [testSpinor, ← spinorSMul_smul]
    simp only [spinorSMul, Finset.sum_mul]
  have h3 (k : Fin P.card) : Continuous fun y => P.weight k y • spinorSMul (direction he u y) w
      (spinorSMul (direction he u y) (conj (P.factor k x.1 y)) ((v y).2.1 k)) :=
    ((P.contMDiff_weight k).smul (contMDiff_spinorSMul hn contMDiff_const
      (P.contMDiff_spinorSMul_factor he hu hx.1 hv k))).continuous
  simp only [total, spinor, h0, inner_zero_left, mul_zero, integral_zero, add_zero, h1, h2,
    sum_inner]
  rw [integral_finsetSum _ fun k _ => integrable_frameVolume he ((h3 k).inner hx.2.continuous),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => add_right_comm _ _ _

/-- The integrals of the pairs with the same form as `x`. -/
theorem total_exp_add {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (α : ℝ) : P.total he u v (Complex.exp (α * Complex.I)) (x.1, φ) = P.total he u v 0 x +
      (Real.cos α * ∫ y, ⟪P.testSpinor he u x.1 v y, φ y⟫ ∂frameVolume e + Real.sin α *
        ∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u x.1 v y), φ y⟫
          ∂frameVolume e) := by
  have hg := P.contMDiff_testSpinor he hu hx.1 hv
  have hg' := contMDiff_spinorSMul (contMDiff_direction he u hu.1 hu.2)
    (contMDiff_const (c := Complex.I)) hg
  rw [P.total_eq_add he hu (x := (x.1, φ)) ⟨hx.1, hφ⟩ hv]
  refine congrArg₂ (· + ·) (by simp [total, form, spinor, transition, spinorSMul]) ?_
  simp only [spinorSMul_exp, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [integral_add, integral_const_mul, integral_const_mul]
  exacts [(integrable_frameVolume he (hg.continuous.inner hφ.continuous)).const_mul _,
    (integrable_frameVolume he (hg'.continuous.inner hφ.continuous)).const_mul _]

/-- The spinor of the gradient of an integral of cosines. -/
private theorem snd_gradient_eq {f : MonopoleFloer.Field Y → ℝ}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsGradientOf e f q)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hqx : IsSmoothField (q x)) {v : Y → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) {τ : ℝ} (hf : ∀ x, IsSmoothField x → f x =
      ∫ α : ℝ in Icc (-π) π, Real.cos (τ * P.total he u v (Complex.exp (α * Complex.I)) x)) :
    (q x).2 = fun y => (-τ * ∫ α : ℝ in Icc (-π) π, Real.cos α *
        Real.sin (τ * P.total he u v (Complex.exp (α * Complex.I)) x)) •
          P.testSpinor he u x.1 v y +
      (-τ * ∫ α : ℝ in Icc (-π) π, Real.sin α *
        Real.sin (τ * P.total he u v (Complex.exp (α * Complex.I)) x)) •
          spinorSMul (direction he u y) Complex.I (P.testSpinor he u x.1 v y) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hg := P.contMDiff_testSpinor he hu hx.1 hv
  have hg' := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hg
  set g := P.testSpinor he u x.1 v
  set F : ℝ → ℝ := fun α => P.total he u v (Complex.exp (α * Complex.I)) x
  set C := ∫ α : ℝ in Icc (-π) π, Real.cos α * Real.sin (τ * F α)
  set S := ∫ α : ℝ in Icc (-π) π, Real.sin α * Real.sin (τ * F α)
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (-τ * C) • g y +
      (-τ * S) • spinorSMul (direction he u y) Complex.I (g y) :=
    ((-τ * C) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hg |>.add
      (((-τ * S) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hg')
  refine funext fun y => eq_of_forall_integral_inner he (ζ := fun _ => 1) contMDiff_const hqx.2 hR
    (fun φ hφ => ?_) one_ne_zero
  set b := ∫ y, ⟪g y, φ y⟫ ∂frameVolume e
  set c := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (g y), φ y⟫ ∂frameVolume e
  have hF := P.total_exp_add he hu hx hv hx.2
  have hFc : Continuous F := by
    rw [show F = _ from funext hF]
    fun_prop
  have hi {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {φ : Y → ℍ[ℝ]}
      (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : Integrable (fun y => ⟪g y, φ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hg.continuous.inner hφ.continuous)
  have h1 (s α : ℝ) : P.total he u v (Complex.exp (α * Complex.I)) (x + s • (0, φ)) =
      F α + s * (Real.cos α * b + Real.sin α * c) := by
    have h2 : x + s • (0, φ) = (x.1, fun y => x.2 y + s • φ y) := by
      ext <;> simp
    refine (h2 ▸ P.total_exp_add he hu hx hv (hx.2.add
      ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ)) α).trans ?_
    rw [show F α = _ from hF α]
    simp only [Pi.add_apply, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_smul_right]
    rw [integral_add (hi hg hx.2) ((hi hg hφ).const_mul s),
      integral_add (hi hg' hx.2) ((hi hg' hφ).const_mul s), integral_const_mul, integral_const_mul]
    ring
  have h2 := (hq x (0, φ) hx ⟨contMDiff_const, hφ⟩).unique
    ((hasDerivAt_integral_cos (G := fun α => Real.cos α * b + Real.sin α * c) hFc
      (by fun_prop) τ (-π) π).congr_of_eventuallyEq (.of_forall fun s => ?_))
  · have hI {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Icc (-π) π) :=
      hf.continuousOn.integrableOn_Icc
    simp only [fieldInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, add_mul] at h2
    rw [integral_add (hI (by fun_prop)) (hI (by fun_prop))] at h2
    simp only [mul_right_comm _ b, mul_right_comm _ c, integral_mul_const] at h2
    simp only [one_mul, inner_add_right, inner_smul_right]
    rw [integral_add ((hi hφ hg).const_mul _) ((hi hφ hg').const_mul _), integral_const_mul,
      integral_const_mul]
    simp only [real_inner_comm _ (φ _)]
    rw [h2]
    ring
  · simp only [← h1]
    exact hf _ (isSmoothField_add_smul hx ⟨contMDiff_const, hφ⟩ s)

/-- **The waves for small multiples of a test function** detect the product of the integrals of two
spinors. -/
private theorem mul_add_mul_eq_zero {f : ℕ → MonopoleFloer.Field Y → ℝ}
    {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : ∀ m, IsGradientOf e (f m) (q m))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hqx : ∀ m, IsSmoothField (q m x))
    {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[≠] 0)) (hτ0 : ∀ m, τ m ≠ 0) (hf : ∀ m x, IsSmoothField x → f m x =
      ∫ α : ℝ in Icc (-π) π, Real.cos (τ m * P.total he u v (Complex.exp (α * Complex.I)) x))
    {ψ : Y → ℍ[ℝ]} (hψ : Integrable ψ (frameVolume e))
    (h : ∀ m, ∫ y, ⟪(q m x).2 y, ψ y⟫ ∂frameVolume e = 0) :
    (∫ y, ⟪P.testSpinor he u x.1 v y, x.2 y⟫ ∂frameVolume e) *
        (∫ y, ⟪P.testSpinor he u x.1 v y, ψ y⟫ ∂frameVolume e) +
      (∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u x.1 v y), x.2 y⟫
          ∂frameVolume e) *
        (∫ y, ⟪spinorSMul (direction he u y) Complex.I (P.testSpinor he u x.1 v y), ψ y⟫
          ∂frameVolume e) = 0 := by
  have hg := P.contMDiff_testSpinor he hu hx.1 hv
  have hg' := contMDiff_spinorSMul (contMDiff_direction he u hu.1 hu.2)
    (contMDiff_const (c := Complex.I)) hg
  have hF := P.total_exp_add he hu hx hv hx.2
  have h1 := fun m => P.snd_gradient_eq he hu (hq m) hx (hqx m) hv (hf m)
  simp only [show ∀ α : ℝ, P.total he u v (Complex.exp (α * Complex.I)) x = _ from hF] at h1
  set g := P.testSpinor he u x.1 v
  set b := ∫ y, ⟪g y, ψ y⟫ ∂frameVolume e
  set c := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (g y), ψ y⟫ ∂frameVolume e
  have h2 := integral_mul_eq_zero (G := fun α => Real.cos α * b + Real.sin α * c) (F := fun α =>
    P.total he u v 0 x + (Real.cos α * ∫ y, ⟪g y, x.2 y⟫ ∂frameVolume e + Real.sin α *
      ∫ y, ⟪spinorSMul (direction he u y) Complex.I (g y), x.2 y⟫ ∂frameVolume e))
    (by fun_prop) (by fun_prop) (a := -π) (b := π) hτ fun m => ?_
  · rw [integral_circle] at h2
    exact (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
  · have h3 := h m
    simp only [h1, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h3
    rw [integral_add ((integrable_inner hg.continuous hψ).const_mul _)
      ((integrable_inner hg'.continuous hψ).const_mul _), integral_const_mul, integral_const_mul]
      at h3
    have hI {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Icc (-π) π) :=
      hf.continuousOn.integrableOn_Icc
    simp only [add_mul]
    rw [integral_add (hI (by fun_prop)) (hI (by fun_prop))]
    simp only [mul_right_comm _ b, mul_right_comm _ c, integral_mul_const]
    refine (mul_eq_zero_iff_left (neg_ne_zero.2 (hτ0 m))).1 ?_
    rw [← h3]
    ring

/-- Every spinor comes from a test function. -/
private theorem exists_testSpinor_eq {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {g : Y → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) : ∃ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v ∧
      P.testSpinor he u a v = g := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  obtain ⟨W, hW⟩ : ∃ W : Y → ℝ, W = fun y => ∑ k, P.weight k y ^ 2 := ⟨_, rfl⟩
  have hW0 (y : Y) : W y ≠ 0 := by
    obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
    rw [hW]
    exact (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by positivity⟩).ne'
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ W :=
    hW ▸ contMDiff_finsetSum fun k _ => (P.contMDiff_weight k).pow 2
  refine ⟨fun y => (0, fun k => ((W y)⁻¹ * P.weight k y) •
    spinorSMul (direction he u y) (P.factor k a y) (g y), 0), ?_, funext fun y => ?_⟩
  · exact contMDiff_const.prodMk_space ((contMDiff_pi_space.2 fun k =>
      ((hWs.inv₀ hW0).mul (P.contMDiff_weight k)).smul
        (contMDiff_spinorSMul hn (P.contMDiff_factor he ha k) hg)).prodMk_space contMDiff_const)
  · have h1 (k : Fin P.card) : P.factor k a y * conj (P.factor k a y) = 1 := by
      rw [Complex.mul_conj', factor, Complex.norm_exp_ofReal_mul_I]
      simp
    have h2 (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) 1 ψ = ψ := by simp [spinorSMul]
    simp only [testSpinor, spinorSMul_smul, spinorSMul_spinorSMul (hn1 y), h1, h2, smul_smul]
    rw [← Finset.sum_smul]
    convert one_smul ℝ (g y) using 2
    rw [← inv_mul_cancel₀ (hW0 y), hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- A quadratic equation for the spinors from a dense sequence of test functions holds for all
spinors. -/
theorem mul_add_mul_eq_zero_of_seq (V : DenseCurve Y P.Test) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {f₁ f₂ f₃ f₄ : Y → ℍ[ℝ]}
    (h₁ : Integrable f₁ (frameVolume e)) (h₂ : Integrable f₂ (frameVolume e))
    (h₃ : Integrable f₃ (frameVolume e)) (h₄ : Integrable f₄ (frameVolume e))
    (h : ∀ n, (∫ y, ⟪P.testSpinor he u a (V.seq n) y, f₁ y⟫ ∂frameVolume e) *
        (∫ y, ⟪P.testSpinor he u a (V.seq n) y, f₂ y⟫ ∂frameVolume e) +
      (∫ y, ⟪P.testSpinor he u a (V.seq n) y, f₃ y⟫ ∂frameVolume e) *
        (∫ y, ⟪P.testSpinor he u a (V.seq n) y, f₄ y⟫ ∂frameVolume e) = 0) {g : Y → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    (∫ y, ⟪g y, f₁ y⟫ ∂frameVolume e) * (∫ y, ⟪g y, f₂ y⟫ ∂frameVolume e) +
      (∫ y, ⟪g y, f₃ y⟫ ∂frameVolume e) * (∫ y, ⟪g y, f₄ y⟫ ∂frameVolume e) = 0 := by
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  obtain ⟨v, hv, rfl⟩ := P.exists_testSpinor_eq he hu ha hg
  choose C hC using fun k => isCompact_univ.exists_bound_of_continuousOn
    (P.contMDiff_weight k).continuous.continuousOn
  have h0 (m : ℕ) : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
  choose n hn using fun m : ℕ => V.exists_norm_sub_le v hv _ (h0 m)
  have h5 (m : ℕ) (y : Y) : ‖P.testSpinor he u a (V.seq (n m)) y - P.testSpinor he u a v y‖ ≤
      1 / (m + 1) * ∑ k, C k := by
    rw [testSpinor, testSpinor, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have h6 : spinorSMul (direction he u y) (conj (P.factor k a y)) ((V.seq (n m) y).2.1 k) -
        spinorSMul (direction he u y) (conj (P.factor k a y)) ((v y).2.1 k) =
        spinorSMul (direction he u y) (conj (P.factor k a y)) ((V.seq (n m) y - v y).2.1 k) :=
      (sub_mul _ _ _).symm
    rw [← smul_sub, h6, norm_smul, norm_spinorSMul (hn1 y) (by
      rw [Complex.norm_conj, factor, Complex.norm_exp_ofReal_mul_I]), mul_comm]
    exact mul_le_mul (((norm_le_pi_norm _ k).trans ((norm_fst_le _).trans (norm_snd_le _))).trans
      (hn m y)) (hC k y trivial) (norm_nonneg _) (h0 m).le
  have h6 {f : Y → ℍ[ℝ]} (hf : Integrable f (frameVolume e)) :
      Tendsto (fun m => ∫ y, ⟪P.testSpinor he u a (V.seq (n m)) y, f y⟫ ∂frameVolume e) atTop
        (𝓝 (∫ y, ⟪P.testSpinor he u a v y, f y⟫ ∂frameVolume e)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (?_ : Tendsto (fun m : ℕ =>
      1 / ((m : ℝ) + 1) * ((∑ k, C k) * ∫ y, ‖f y‖ ∂frameVolume e)) atTop (𝓝 0))
    · rw [← integral_sub (integrable_inner
        (P.contMDiff_testSpinor he hu ha (V.contMDiff_seq _)).continuous hf)
          (integrable_inner hg.continuous hf), ← mul_assoc, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun y => ?_)
      rw [← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h5 m y) (norm_nonneg _))
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _
  refine tendsto_nhds_unique (((h6 h₁).mul (h6 h₂)).add ((h6 h₃).mul (h6 h₄)))
    (tendsto_const_nhds.congr fun m => (h (n m)).symm)

end PhaseAtlas

omit [CompactSpace Y] in
/-- Multiplication by `-i` keeps spinors integrable. -/
private theorem integrable_spinorSMul
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {ψ : Y → ℍ[ℝ]} (hψ : Integrable ψ (frameVolume e)) : Integrable
      (fun y => spinorSMul (direction he u y) (conj Complex.I) (ψ y)) (frameVolume e) := by
  have h2 : Continuous fun p : (Fin 3 → ℝ) × ℍ[ℝ] => spinorSMul p.1 (conj Complex.I) p.2 := by
    have h3 : Continuous imQ := imQCLM.continuous
    unfold spinorSMul
    fun_prop
  refine hψ.norm.mono' (h2.comp_aestronglyMeasurable ((contMDiff_direction he u hu.1
    hu.2).continuous.aestronglyMeasurable.prodMk hψ.1)) (ae_of_all _ fun y => ?_)
  rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu.2 y)) (by simp)]

/-- **Polarisation**: a quadratic equation for all spinors leaves the multiples of `i φ`. -/
theorem integral_inner_eq_div_mul
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hφ0 : φ ≠ 0)
    {ψ : Y → ℍ[ℝ]} (hψ : Integrable ψ (frameVolume e))
    (key : ∀ g : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      (∫ y, ⟪g y, φ y⟫ ∂frameVolume e) * (∫ y, ⟪g y, ψ y⟫ ∂frameVolume e) +
        (∫ y, ⟪g y, spinorSMul (direction he u y) (conj Complex.I) (φ y)⟫ ∂frameVolume e) *
          (∫ y, ⟪g y, spinorSMul (direction he u y) (conj Complex.I) (ψ y)⟫ ∂frameVolume e) = 0)
    {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∫ y, ⟪g y, ψ y⟫ ∂frameVolume e =
      (∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y), ψ y⟫ ∂frameVolume e) /
          (∫ y, ⟪φ y, φ y⟫ ∂frameVolume e) *
        ∫ y, ⟪g y, spinorSMul (direction he u y) Complex.I (φ y)⟫ ∂frameVolume e := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {ψ : Y → ℍ[ℝ]}
    (hψ : Integrable ψ (frameVolume e)) := integrable_inner hg.continuous hψ
  have hφi : Integrable φ (frameVolume e) := hφ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hJφ := integrable_spinorSMul he hu hφi
  have hJψ := integrable_spinorSMul he hu hψ
  have h1 : ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e ≠ 0 := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hφ0
    exact ((hφ.continuous.inner hφ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun y => real_inner_self_nonneg)
        (inner_self_ne_zero.2 hy)).ne'
  have h2 : ∫ y, ⟪φ y, spinorSMul (direction he u y) (conj Complex.I) (φ y)⟫
      ∂frameVolume e = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp [Quaternion.inner_def, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h3 : ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y), ψ y⟫ ∂frameVolume e =
      ∫ y, ⟪φ y, spinorSMul (direction he u y) (conj Complex.I) (ψ y)⟫ ∂frameVolume e := by
    simp only [inner_spinorSMul_right, Complex.conj_conj]
  have h4 : ∫ y, ⟪g y, spinorSMul (direction he u y) Complex.I (φ y)⟫ ∂frameVolume e =
      -∫ y, ⟪g y, spinorSMul (direction he u y) (conj Complex.I) (φ y)⟫ ∂frameVolume e := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [spinorSMul, inner_neg_right]
  have h5 := key φ hφ
  have h6 := key g hg
  have h7 := key _ (hφ.add hg)
  simp only [Pi.add_apply, inner_add_left] at h7
  rw [integral_add (hi hφ hφi) (hi hg hφi), integral_add (hi hφ hψ) (hi hg hψ),
    integral_add (hi hφ hJφ) (hi hg hJφ), integral_add (hi hφ hJψ) (hi hg hJψ)] at h7
  rw [h2, zero_mul, add_zero] at h5
  rw [h2, (mul_eq_zero.1 h5).resolve_left h1] at h7
  rw [h3, h4, div_mul_eq_mul_div, eq_div_iff h1]
  linear_combination h7 - h6

/-- **Tame perturbations detect spinors.**  There are countably many tame perturbations such that at
every smooth pair with a spinor `Φ ≠ 0` a spinor is zero if it is orthogonal to `i Φ` and to the
spinors of their values. -/
theorem exists_detecting_isTame [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) : ∃ q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
      (∀ j, IsTame he u (q j)) ∧ ∀ x, IsSmoothField x → x.2 ≠ 0 → ∀ ψ : Y → ℍ[ℝ],
        Integrable ψ (frameVolume e) →
          ∫ y, ⟪spinorSMul (direction he u y) Complex.I (x.2 y), ψ y⟫ ∂frameVolume e = 0 →
            (∀ j, ∫ y, ⟪(q j x).2 y, ψ y⟫ ∂frameVolume e = 0) → ψ =ᵐ[frameVolume e] 0 := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  -- small multiples of the test functions
  choose τ hτ h1 using fun n => P.exists_total_curve_eq he hu V (Finsupp.single n 1)
  have hm (n m : ℕ) : τ n / (m + 1) ∈ Icc 0 (τ n) :=
    ⟨div_nonneg (hτ n).le (by positivity), div_le_self (hτ n).le (by simp)⟩
  choose s hs h1 using fun n m => h1 n _ (hm n m)
  simp only [Rat.cast_zero, zero_mul, Finsupp.sum_single_index, Rat.cast_one, one_mul] at h1
  obtain ⟨Q, hQ⟩ := (P.isCosineFamily_wave he hu V).exists_tameFamily he hu
    (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ))))
      (p := fun j => (s j.unpair.1 j.unpair.2, 0)) (fun j => ⟨hs _ _, rfl⟩)
        fun j g hg x hx => P.wave_gaugeField he hu V hg _ hx
  refine ⟨fun j => Q.map (lp.single 1 j 1), fun j => Q.isTame _, fun x hx hx0 ψ hψ h0 h => ?_⟩
  have := isOpenPosMeasure_frameVolume he
  have hJ {ψ : Y → ℍ[ℝ]} (hψ : Integrable ψ (frameVolume e)) := integrable_spinorSMul he hu hψ
  have hJ' (g ψ : Y → ℍ[ℝ]) (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (g y), ψ y⟫ =
      ⟪g y, spinorSMul (direction he u y) (conj Complex.I) (ψ y)⟫ := by
    rw [inner_spinorSMul_right, Complex.conj_conj]
  have hi {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {ψ : Y → ℍ[ℝ]}
    (hψ : Integrable ψ (frameVolume e)) := integrable_inner hg.continuous hψ
  have := isLocallyFiniteMeasure_frameVolume he
  have hx2 : Integrable x.2 (frameVolume e) := hx.2.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  -- the equation for all spinors
  have key {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :=
    P.mul_add_mul_eq_zero_of_seq he hu V hx.1 hx2 hψ (hJ hx2) (hJ hψ) (fun n => by
      have h2 := P.mul_add_mul_eq_zero he hu (f := fun m => P.wave he u V (s n m, 0))
        (q := fun m => Q.map (lp.single 1 (n.pair m) 1)) (fun m => ?_) hx (fun m => ?_)
          (V.contMDiff_seq n) (τ := fun m => τ n / (m + 1)) ?_ (fun m => ?_) (fun m x hx => ?_) hψ
            fun m => h _
      · simpa only [hJ'] using h2
      · intro x h hx hh
        refine (hQ (lp.single 1 (n.pair m) 1) x h hx hh).congr_of_eventuallyEq
          (.of_forall fun r => ?_)
        refine .trans ?_ (tsum_eq_single (n.pair m) fun i hi => ?_).symm
        · rw [lp.single_apply_self, one_mul, Nat.unpair_pair]
        · rw [lp.single_apply_ne _ _ _ hi, zero_mul]
      · exact isSmoothField_of_family (P := ℝ)
          (IsSmoothMap.isSmoothFamily (Q.isTame _).smooth (isSmoothFamily_const hx))
      · refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => ?_⟩
        · simpa only [mul_one_div, mul_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ n)
        · exact (div_pos (hτ n) (Nat.cast_add_one_pos m)).ne'
      · exact (div_pos (hτ n) (Nat.cast_add_one_pos m)).ne'
      · simp only [PhaseAtlas.wave, h1 n m _ x hx, add_zero]) hg
  have h4 {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
      ∫ y, ⟪g y, ψ y⟫ ∂frameVolume e = 0 := by
    rw [integral_inner_eq_div_mul he hu hx.2 hx0 hψ (fun _ => key) hg, h0, zero_div, zero_mul]
  refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3) hψ.locallyIntegrable fun g hg _ => ?_
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ext_inner_left ℝ fun c => ?_
  rw [inner_zero_right, ← h4 (hg.smul (contMDiff_const (c := c)))]
  refine ((innerSL ℝ c).integral_comp_comm (hψ.bdd_smul C hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => hC y trivial))).symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp [inner_smul_left]

end FurtherProofs.MonopoleKnot
