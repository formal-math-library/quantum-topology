/-
Changes of connections over a cobordism in coordinates: gauge transformations and sums.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.ModelCurvature
import Canon.Lemmas.WebFoams.Perturbations.NearHolonomies

/-!
# Changes of connections over a cobordism in coordinates

A connection over an open part of `ℝ × S³` may be changed by a gauge transformation or by the
product of a real one-form and a section.  The curvature and the holonomies of the changed
connection are read off from the connections extended along the rays of the quaternions.

## Main definition

* `FurtherProofs.InstantonKnot.realCylinderForm`: a real one-form, extended along rays.

## Main results

* `FurtherProofs.InstantonKnot.formCurvature_cylinderForm_frame`,
  `FurtherProofs.InstantonKnot.fderiv_add_lie_cylinderForm_frame`: the components of the curvature
  and of covariant derivatives.
* `FurtherProofs.InstantonKnot.cylinderForm_eq_gaugeForm`,
  `FurtherProofs.InstantonKnot.cylinderForm_eq_add_smul`: the changed connection.
* `FurtherProofs.InstantonKnot.mul_fderiv_add_lie_gaugeForm`,
  `FurtherProofs.InstantonKnot.formCurvature_eq_add_smul`: covariant derivatives for a gauge
  transform, the curvature of a sum.
* `FurtherProofs.InstantonKnot.holonomyCylinder_gaugeTransform`,
  `FurtherProofs.InstantonKnot.norm_holonomyCylinder_sub_le`: the holonomies.
-/

open scoped Quaternion ContDiff Topology Real
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm gaugeForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α α' : E → E →L[ℝ] ℍ[ℝ]}
  {m m' u : E → ℍ[ℝ]} {z : E}

/-- **Covariant derivatives for a gauge transform.** -/
theorem mul_fderiv_add_lie_gaugeForm (hu : DifferentiableAt ℝ u z) (hm : DifferentiableAt ℝ m z)
    (hm' : DifferentiableAt ℝ m' z) (hu0 : u z ≠ 0)
    (h : (fun y => u y * m' y) =ᶠ[𝓝 z] fun y => m y * u y) (v : E) :
    u z * (fderiv ℝ m' z v + ⁅gaugeForm u α z v, m' z⁆) =
      (fderiv ℝ m z v + ⁅α z v, m z⁆) * u z := by
  have h1 : u z * fderiv ℝ m' z v + fderiv ℝ u z v * m' z =
      m z * fderiv ℝ u z v + fderiv ℝ m z v * u z := by
    have h2 := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_mul' hu hm', fderiv_fun_mul' hm hu] at h2
    exact congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L v) h2
  have h2 : u z * gaugeForm u α z v = α z v * u z + fderiv ℝ u z v := by
    rw [gaugeForm_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ hu0, mul_inv_cancel_left₀ hu0]
  have h3 : u z * m' z = m z * u z := h.eq_of_nhds
  rw [Ring.lie_def, Ring.lie_def, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, h2, h3,
    mul_assoc (m z), h2, eq_sub_of_add_eq h1, add_mul, mul_assoc (α z v), h3]
  noncomm_ring

/-- **The curvature of a connection plus a multiple of a parallel section.** -/
theorem formCurvature_eq_add_smul {B : E → E →L[ℝ] ℝ} (hα : DifferentiableAt ℝ α z)
    (hα' : DifferentiableAt ℝ α' z) (hB : DifferentiableAt ℝ B z) (hm : DifferentiableAt ℝ m z)
    (h : ∀ᶠ y in 𝓝 z, ∀ v, α' y v = α y v + B y v • m y)
    (hp : ∀ v, fderiv ℝ m z v + ⁅α z v, m z⁆ = 0) (v w : E) :
    formCurvature α' z v w =
      formCurvature α z v w + (fderiv ℝ B z v w - fderiv ℝ B z w v) • m z := by
  have key (v w : E) : fderiv ℝ α' z v w =
      fderiv ℝ α z v w + (B z w • fderiv ℝ m z v + fderiv ℝ B z v w • m z) := by
    have h1 {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : E → E →L[ℝ] V}
        (hβ : DifferentiableAt ℝ β z) : HasFDerivAt (fun y => β y w) ((fderiv ℝ β z).flip w) z := by
      simpa using hβ.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    have h2 := ((h1 hα).add ((h1 hB).smul hm.hasFDerivAt)).congr_of_eventuallyEq
      (h.mono fun y hy => hy w)
    exact congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L v) ((h1 hα').unique h2)
  rw [formCurvature, formCurvature, key, key, eq_neg_of_add_eq_zero_left (hp v),
    eq_neg_of_add_eq_zero_left (hp w), h.self_of_nhds, h.self_of_nhds]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

end Sections

variable {A A' : PairPath} {W : ℝ → Set ℍ[ℝ]} {O U : Set (ℝ × ℍ[ℝ])} {t : ℝ} {x : ℍ[ℝ]}
  {f g n : ℝ → ℍ[ℝ] → ℍ[ℝ]} {b : Fin 4 → ℝ → ℍ[ℝ] → ℝ} {q : ℝ × ℍ[ℝ]}

/-- The rays over an open set are an open set. -/
theorem isOpen_normalize_preimage (hU : IsOpen U) :
    IsOpen {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U} :=
  ContinuousOn.isOpen_inter_preimage (f := fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2))
    (s := {q : ℝ × ℍ[ℝ] | q.2 ≠ 0}) (continuousOn_fst.prodMk
      ((continuousOn_snd.norm.inv₀ fun _ hq => norm_ne_zero_iff.2 hq).smul continuousOn_snd))
    (isOpen_ne_fun continuous_snd continuous_const) hU

/-- The coframe on the frame. -/
theorem coframe_frame (hx : x ≠ 0) (a b : Fin 3) :
    coframe a x (x * imUnit b) = if a = b then 1 else 0 := by
  rw [coframe_mul a hx, inner_eq_components]
  fin_cases a <;> fin_cases b <;> simp [re_imUnit, imUnit_coords]

/-- A real one-form over `ℝ × S³` with the components `b` in the frame `(∂/∂t, e₁, e₂, e₃)`, pulled
back along `(t, y) ↦ (t, y / |y|)`. -/
def realCylinderForm (b : Fin 4 → ℝ → ℍ[ℝ] → ℝ) (q : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).smulRight (b 0 q.1 (‖q.2‖⁻¹ • q.2)) +
    ∑ a : Fin 3, ((coframe a q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])).smulRight
      (b a.succ q.1 (‖q.2‖⁻¹ • q.2))

/-- The pullback of a smooth form is smooth. -/
theorem contDiffOn_realCylinderForm (hb : ∀ μ, ContDiffOn ℝ ∞
      (fun q : ℝ × ℍ[ℝ] => b μ q.1 (‖q.2‖⁻¹ • q.2)) {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}) :
    ContDiffOn ℝ ∞ (realCylinderForm b) {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U} := by
  refine (contDiffOn_const.smulRight (hb 0)).add (ContDiffOn.sum fun a _ =>
    ContDiffOn.smulRight (ContDiffOn.clm_comp (fun q hq => ?_) contDiffOn_const) (hb a.succ))
  have h2 : ContDiffAt ℝ ∞ (coframe a) q.2 :=
    ContDiffAt.smul (f := fun y : ℍ[ℝ] => (‖y‖ ^ 2)⁻¹) (g := fun y => innerSL ℝ (y * imUnit a))
      ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hq.1)))
      ((innerSL ℝ (E := ℍ[ℝ])).contDiff.contDiffAt.comp q.2 (contDiffAt_id.mul contDiffAt_const))
  exact (h2.comp q contDiffAt_snd).contDiffWithinAt

/-- The sum of a connection and of the product of a real one-form and a section. -/
theorem cylinderForm_eq_add_smul (h : ∀ t, ∀ x ∈ W t, (A' t).1 x = (A t).1 x + b 0 t x • n t x ∧
      ∀ k, (A' t).2 k x = (A t).2 k x + b k.succ t x • n t x) (hq : ‖q.2‖⁻¹ • q.2 ∈ W q.1)
    (v : ℝ × ℍ[ℝ]) : cylinderForm A' q v =
      cylinderForm A q v + realCylinderForm b q v • n q.1 (‖q.2‖⁻¹ • q.2) := by
  have h1 := h _ _ hq
  rw [cylinderForm_apply, cylinderForm_apply, radialForm_apply, radialForm_apply, h1.1]
  simp only [h1.2, Fin.sum_univ_three, realCylinderForm, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  module

variable (hO : IsOpen O) (hOW : ∀ q ∈ O, q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ W q.1)
include hO hOW

/-- **The components of the curvature.** -/
theorem formCurvature_cylinderForm_frame (hA : ∀ μ, IsSmoothOver W (component A μ))
    (hq : (t, x) ∈ O) (hx : ‖x‖ = 1) (k : Fin 3) :
    formCurvature (cylinderForm A) (t, x) (1, 0) (0, x * imUnit k) = curvatureElectric A t k x ∧
      formCurvature (cylinderForm A) (t, x) (0, x * imUnit (k + 1)) (0, x * imUnit (k + 2)) =
        curvatureForm (A t).2 k x := by
  have h1 := formCurvature_cylinderForm_eq_sum hA hO hOW hq
  simp only [hx, inv_one, one_smul] at h1
  rw [h1, h1]
  refine ⟨by simp [coframe_frame (hOW _ hq).1], ?_⟩
  fin_cases k <;> simp [coframe_frame (hOW _ hq).1, Fin.sum_univ_three]

/-- **The components of a covariant derivative.** -/
theorem fderiv_add_lie_cylinderForm_frame (hf : IsSmoothOver W f) (hq : (t, x) ∈ O)
    (hx : ‖x‖ = 1) :
    fderiv ℝ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) (t, x) (1, 0) +
        ⁅cylinderForm A (t, x) (1, 0), f t x⁆ = deriv (fun s => f s x) t + ⁅(A t).1 x, f t x⁆ ∧
      ∀ k, fderiv ℝ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) (t, x) (0, x * imUnit k) +
        ⁅cylinderForm A (t, x) (0, x * imUnit k), f t x⁆ = covDeriv (A t).2 (f t) k x := by
  have h1 := fderiv_add_lie_cylinderForm (A := A) hf hOW hO hq
  simp only [hx, inv_one, one_smul] at h1
  refine ⟨?_, fun k => ?_⟩ <;> rw [h1] <;> simp [coframe_frame (hOW _ hq).1]

/-- A gauge transform in coordinates. -/
theorem cylinderForm_eq_gaugeForm (hg : IsSmoothOver W g)
    (h : ∀ t, ∀ x ∈ W t,
      (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t ∧
        ∀ k, (A' t).2 k x = gaugeTransform (g t) (A t).2 k x) (hq : q ∈ O) :
    cylinderForm A' q = gaugeForm (fun z => g z.1 (‖z.2‖⁻¹ • z.2)) (cylinderForm A) q := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := h _ _ (hOW q hq).2
  rw [gaugeForm_apply, hg.fderiv_radial hOW hO hq, cylinderForm_apply, cylinderForm_apply,
    radialForm_apply, radialForm_apply, h1.1]
  simp only [h1.2, gaugeTransform, Fin.sum_univ_three, smul_add, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc]
  module

/-! ### Holonomies -/

variable {c : ℝ → ℝ × ℍ[ℝ]} (hA : ∀ μ, IsSmoothOver W (component A μ))
  (hre : ∀ μ t, ∀ x ∈ W t, (component A μ t x).re = 0) (hc : ContDiff ℝ ∞ c) (hcO : ∀ τ, c τ ∈ O)
include hA hre hc hcO

/-- Along a curve a connection is continuous and imaginary. -/
theorem isImaginaryPath_cylinderForm :
    PropertyP.IsImaginaryPath fun τ => cylinderForm A (c τ) (deriv c τ) := by
  have h := isConnectionOn_cylinderForm hA hO hOW hre
  exact ⟨(h.contDiffOn.continuousOn.comp_continuous hc.continuous hcO).clm_apply
    (hc.continuous_deriv (by simp)), fun τ => h.re _ _ (hcO τ)⟩

variable (hA' : ∀ μ, IsSmoothOver W (component A' μ))
  (hre' : ∀ μ t, ∀ x ∈ W t, (component A' μ t x).re = 0) (h1 : ∀ τ, ‖(c τ).2‖ = 1)
include hA' hre' h1

/-- **The holonomy of a gauge transform** around a closed curve. -/
theorem holonomyCylinder_gaugeTransform (hper : c (2 * π) = c 0) (hg : IsSmoothOver W g)
    (h0 : ∀ t, ∀ x ∈ W t, g t x ≠ 0) (h : ∀ t, ∀ x ∈ W t,
      (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t ∧
        ∀ k, (A' t).2 k x = gaugeTransform (g t) (A t).2 k x) :
    holonomyCylinder A' c =
      (g (c 0).1 (c 0).2)⁻¹ * holonomyCylinder A c * g (c 0).1 (c 0).2 := by
  have hx (τ : ℝ) : ‖(c τ).2‖⁻¹ • (c τ).2 = (c τ).2 := by rw [h1, inv_one, one_smul]
  have hg0 (τ : ℝ) : g (c τ).1 (c τ).2 ≠ 0 := hx τ ▸ h0 _ _ (hOW _ (hcO τ)).2
  have ha := isImaginaryPath_cylinderForm hO hOW hA hre hc hcO
  have ha' := isImaginaryPath_cylinderForm hO hOW hA' hre' hc hcO
  have hd := hc.differentiable (by simp)
  have h2 := ha.mul_transport_eq ha' (f := fun τ => g (c τ).1 (‖(c τ).2‖⁻¹ • (c τ).2))
    (fun τ => ((hg.contDiffAt_radial hOW hO (hcO τ)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt τ (hd τ).hasDerivAt) (fun τ => by
        rw [cylinderForm_eq_gaugeForm hO hOW hg h (hcO τ), gaugeForm_apply]
        simp only [hx, mul_add, mul_assoc, mul_inv_cancel_left₀ (hg0 τ)]
        rw [add_comm]) (2 * π)
  simp only [hx, hper] at h2
  rw [holonomyCylinder_eq hd h1 ha, holonomyCylinder_eq hd h1 ha', mul_assoc, ← h2,
    inv_mul_cancel_left₀ (hg0 0)]

/-- **Holonomies of near connections** are near. -/
theorem norm_holonomyCylinder_sub_le {C : ℝ} (h : ∀ τ ∈ Icc 0 (2 * π),
      ‖cylinderForm A' (c τ) (deriv c τ) - cylinderForm A (c τ) (deriv c τ)‖ ≤ C) :
    ‖holonomyCylinder A' c - holonomyCylinder A c‖ ≤ C * (2 * π) := by
  have ha := isImaginaryPath_cylinderForm hO hOW hA hre hc hcO
  have ha' := isImaginaryPath_cylinderForm hO hOW hA' hre' hc hcO
  have hd := hc.differentiable (by simp)
  rw [holonomyCylinder_eq hd h1 ha, holonomyCylinder_eq hd h1 ha']
  refine (ha'.norm_transport_sub_le_integral ha (by positivity)).trans ((Real.le_norm_self _).trans
    ((intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun τ hτ => ?_).trans_eq ?_))
  · rw [norm_norm]
    exact h τ (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by positivity)] at hτ))
  · rw [sub_zero, abs_of_pos (by positivity)]

end FurtherProofs.InstantonKnot
