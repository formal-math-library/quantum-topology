/-
Filling of a shell about a line in Euclidean four-space.
-/
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Fill
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Rescale

/-!
# Filling of a shell about a line

A connection form on a shell about a line in Euclidean four-space, periodic along the line and with
small curvature, is joined by a periodic gauge transformation to a form on the whole tube whose
curvature is as small, at each place along the line: near the line the new form is constant.

## Main result

* `FurtherProofs.InstantonKnot.ThinCircle.exists_shellFill`
-/

open scoped ContDiff Quaternion Topology
open Set Filter FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.ThinCircle

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {x a : EuclideanSpace ℝ (Fin 4)} {c k : ℍ[ℝ]}

/-- The transform of a periodic form by a function which is periodic up to a constant factor. -/
theorem gaugeForm_add_eq (hu : DifferentiableAt ℝ u x) (hk : k ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, u (y + a) = k * u y) (hA : ∀ w, A (x + a) w * k = k * A x w) :
    gaugeForm u A (x + a) = gaugeForm u A x := by
  have h1 (w) : fderiv ℝ u (x + a) w = k * fderiv ℝ u x w := by
    have h2 : fderiv ℝ (fun y => u (y + a)) x = fderiv ℝ (fun y => k * u y) x :=
      (show (fun y => u (y + a)) =ᶠ[𝓝 x] fun y => k * u y from h).fderiv_eq
    rw [fderiv_comp_add_right, (hu.hasFDerivAt.const_mul k).fderiv] at h2
    rw [h2]
    rfl
  ext1 w
  rw [gaugeForm_apply, gaugeForm_apply, h1, h.self_of_nhds, mul_inv_rev, mul_assoc (u x)⁻¹,
    mul_assoc (u x)⁻¹ k⁻¹, inv_mul_cancel_left₀ hk]
  congr 1
  rw [mul_assoc, mul_assoc, ← mul_assoc (A (x + a) w), hA, mul_assoc k, inv_mul_cancel_left₀ hk,
    mul_assoc]

/-- The transform by a product. -/
theorem gaugeForm_mul {g : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} (hu : DifferentiableAt ℝ u x)
    (hg : DifferentiableAt ℝ g x)
    (hu0 : u x ≠ 0) :
    gaugeForm (fun y => u y * g y) A x = gaugeForm g (gaugeForm u A) x := by
  ext1 w
  have h1 : fderiv ℝ (fun y => u y * g y) x = _ := (hu.hasFDerivAt.mul' hg.hasFDerivAt).fderiv
  rw [gaugeForm_apply, gaugeForm_apply, gaugeForm_apply, h1]
  simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_inv_rev, mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ hu0]
  abel

theorem formCurvature_congr {B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    (h : A =ᶠ[𝓝 x] B) (w w' : EuclideanSpace ℝ (Fin 4)) :
    formCurvature A x w w' = formCurvature B x w w' := by
  rw [formCurvature, formCurvature, h.fderiv_eq, h.eq_of_nhds]

/-- Maps from the complex numbers preserve the norm. -/
theorem norm_algHom_complex (φ : ℂ →ₐ[ℝ] ℍ[ℝ]) (z : ℂ) : ‖φ z‖ = ‖z‖ := by
  have h1 : φ Complex.I * φ Complex.I = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have h2 : φ z = (z.re : ℍ[ℝ]) + z.im • φ Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul]
    congr 1
    · exact φ.commutes z.re
    · rw [show φ (z.im : ℂ) = algebraMap ℝ ℍ[ℝ] z.im from φ.commutes z.im, Algebra.smul_def]
  set J := φ Complex.I
  have e0 := congrArg QuaternionAlgebra.re h1
  have e1 := congrArg QuaternionAlgebra.imI h1
  have e2 := congrArg QuaternionAlgebra.imJ h1
  have e3 := congrArg QuaternionAlgebra.imK h1
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at e0 e1 e2 e3
  have h3 : J.re = 0 := by
    by_contra h
    have f1 : J.imI = 0 := by
      have : 2 * J.re * J.imI = 0 := by linarith
      simpa [h] using this
    have f2 : J.imJ = 0 := by
      have : 2 * J.re * J.imJ = 0 := by linarith
      simpa [h] using this
    have f3 : J.imK = 0 := by
      have : 2 * J.re * J.imK = 0 := by linarith
      simpa [h] using this
    rw [f1, f2, f3] at e0
    nlinarith [sq_nonneg J.re]
  have h4 : ‖φ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sq ‖φ z‖, ← Quaternion.normSq_eq_norm_mul_self, h2, Quaternion.normSq_def', Complex.sq_norm,
      Complex.normSq_apply]
    simp [h3]
    rw [h3] at e0
    linear_combination -z.im ^ 2 * e0
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

/-- A function to the unit quaternions with a given factor along the period. -/
theorem exists_rotation (hc : ‖c‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
      ∀ x, g (x + EuclideanSpace.single 0 ℓ) = c⁻¹ * g x := by
  have h0 : Quaternion.normSq c = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hc, one_mul]
  have h1 : |c.re| ≤ 1 := by
    have h := h0
    rw [Quaternion.normSq_def'] at h
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg c.imI, sq_nonneg c.imJ, sq_nonneg c.imK]
  obtain ⟨φ, hφ⟩ := Quaternion.exists_algHom_exp_eq h0 (θ := Real.arccos c.re)
    (Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2).symm
  set θ := Real.arccos c.re
  let L : ℂ →L[ℝ] ℍ[ℝ] := φ.toLinearMap.toContinuousLinearMap
  have hp : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
      ((-(x 0 / ℓ * θ) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (((((EuclideanSpace.proj (0 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).div_const ℓ).mul contDiff_const).neg)).mul
        contDiff_const
  refine ⟨fun x => φ (Complex.exp (((-(x 0 / ℓ * θ) : ℝ) : ℂ) * Complex.I)),
    L.contDiff.comp (Complex.contDiff_exp.comp hp), fun x => ?_, fun x => ?_⟩
  · rw [norm_algHom_complex, Complex.norm_exp_ofReal_mul_I]
  · have h2 : c⁻¹ = φ (Complex.exp (-(θ * Complex.I))) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← hφ, ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, map_one]
    rw [h2, ← map_mul, ← Complex.exp_add]
    refine congrArg (fun z => φ (Complex.exp z)) ?_
    have h3 : (x + EuclideanSpace.single 0 ℓ : EuclideanSpace ℝ (Fin 4)) 0 = x 0 + ℓ := by simp
    have h4 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    simp only [h3]
    push_cast
    field_simp
    ring

private theorem abs_sq_sub_self_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |t ^ 2 - t| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith

/-- **Filling of a shell of radius one about the axis.** -/
theorem exists_shellFill_one : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {φ : ℝ → ℝ} {ℓ : ℝ},
      0 < ℓ → IsConnectionOn A (shell 1 16) →
      (∀ s, 0 ≤ φ s ∧ φ s ≤ δ) →
      (∀ x ∈ shell 1 16, ∀ v w, ‖formCurvature A x v w‖ ≤ φ (x 0) * ‖v‖ * ‖w‖) →
      (∀ x ∈ shell 1 16, A (x + EuclideanSpace.single 0 ℓ) = A x) →
        ∃ (B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
          (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]), IsConnectionOn B {x | axisSq x < 64} ∧
          (∀ x, axisSq x < 64 → B (x + EuclideanSpace.single 0 ℓ) = B x ∧
            ∀ w w', ‖formCurvature B x w w'‖ ≤ C * φ (x 0) * ‖w‖ * ‖w'‖) ∧
          ∀ x ∈ shell 4 8, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1 ∧
            v (x + EuclideanSpace.single 0 ℓ) = v x ∧ (36 ≤ axisSq x → B x = gaugeForm v A x) := by
  obtain ⟨δ, C, hδ, hC, h⟩ := exists_shellGauge_one
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  refine ⟨δ, 1 + 2 * (16 * D) * C + 2 * C ^ 2 * δ, hδ, by positivity,
    fun {A φ ℓ} hℓ hA hφδ hφ hAℓ => ?_⟩
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 ℓ with he
  have hae : axisPart e = e := by
    rw [axisPart_apply]
    simp [e]
  obtain ⟨v₁, c, hv₁⟩ := h hA hφδ hφ hae hAℓ
  have hx₀ : EuclideanSpace.single 1 6 ∈ shell 4 8 := by
    have h1 : axisSq (EuclideanSpace.single 1 6) = 36 := by
      simp [axisSq, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      norm_num
    constructor <;> rw [h1] <;> norm_num
  have hc : ‖c‖ = 1 := by
    obtain ⟨-, h1, -, h2⟩ := hv₁ _ hx₀
    have h3 := (hv₁ _ (mem_shell_add hae hx₀)).2.1
    rwa [h2, norm_mul, h1, one_mul] at h3
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  obtain ⟨g, hg, hg1, hgℓ⟩ := exists_rotation hc hℓ
  have hg0 (x) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
  let χ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => 1 - stepCutoff 25 (axisSq x)
  let v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun x => v₁ x * g x
  let Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] := gaugeForm g 0
  let B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    fun x => χ x • gaugeForm v A x + (1 - χ x) • Γ x
  have hq : ContDiff ℝ ∞ axisSq := by unfold axisSq; fun_prop
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub ((contDiff_stepCutoff _).comp hq)
  have hχ0 (x) (hx : axisSq x ≤ 25) : χ x = 0 := sub_eq_zero.2 (stepCutoff_eq_one hx).symm
  have hχ1 (x) (hx : 26 ≤ axisSq x) : χ x = 1 := by
    rw [show χ x = 1 - stepCutoff 25 (axisSq x) from rfl, stepCutoff_eq_zero (by linarith),
        sub_zero]
  have hχD (x) (hx : axisSq x < 64) (w) : |fderiv ℝ χ x w| ≤ 16 * D * ‖w‖ := by
    have h1 : HasFDerivAt χ (-(deriv (stepCutoff 25) (axisSq x) • fderiv ℝ axisSq x)) x :=
      ((((contDiff_stepCutoff 25).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
        (hq.differentiable (by simp) x).hasFDerivAt).const_sub 1)
    have h2 : |fderiv ℝ axisSq x w| ≤ 16 * ‖w‖ := by
      let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) - axisPart
      have h3 : HasFDerivAt (fun x => ‖P x‖ ^ 2) _ x := P.hasFDerivAt.norm_sq
      have h4 : (fun x => ‖P x‖ ^ 2) = axisSq := funext norm_sub_axisPart
      rw [h4] at h3
      have h5 : ‖P x‖ ≤ 8 := abs_le_of_sq_le_sq' (by
        rw [show ‖P x‖ ^ 2 = axisSq x from norm_sub_axisPart x]
        linarith) (by norm_num) |>.2
      have h6 : ‖P w‖ ≤ ‖w‖ := by
        refine abs_le_of_sq_le_sq' ?_ (norm_nonneg w) |>.2
        rw [show ‖P w‖ ^ 2 = axisSq w from norm_sub_axisPart w, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, axisSq]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (w 0)]
      have h7 : fderiv ℝ axisSq x w = 2 * inner ℝ (P x) (P w) := by
        rw [h3.fderiv]
        simp [two_mul]
      rw [h7, abs_mul, abs_two]
      have h8 := (abs_real_inner_le_norm (P x) (P w)).trans
        (mul_le_mul h5 h6 (norm_nonneg _) (by norm_num))
      linarith
    rw [h1.fderiv, neg_apply, smul_apply, smul_eq_mul, abs_neg, abs_mul]
    calc _ ≤ D * (16 * ‖w‖) := mul_le_mul (hD _ _) h2 (abs_nonneg _) hD0
      _ = _ := by ring
  have hΓ : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.2 fun x =>
    contDiffAt_gaugeForm (n := ∞) hg.contDiffAt (hg0 x) contDiffAt_const
  have hv (x) (hx : x ∈ shell 4 8) : ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1 ∧ v (x + e) = v x := by
    obtain ⟨h1, h2, -, h4⟩ := hv₁ x hx
    refine ⟨h1.mul hg.contDiffAt, by simp [v, h2, hg1], ?_⟩
    simp only [v]
    rw [h4, hgℓ, mul_assoc, mul_inv_cancel_left₀ hc0]
  have hA' (x) (hx : x ∈ shell 4 8) : x ∈ shell 1 16 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hAc (x) (hx : x ∈ shell 4 8) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffOn.contDiffAt ((isOpen_shell 1 16).mem_nhds (hA' x hx))
  -- inside the shell there is only the flat part
  have hB0 (x) (hx : axisSq x < 25) : B =ᶠ[𝓝 x] Γ := by
    filter_upwards [hq.continuous.continuousAt.eventually_lt_const hx] with y hy
    simp only [B, hχ0 y hy.le, zero_smul, sub_zero, one_smul, zero_add]
  -- on the shell the form is a transform of a multiple
  have hB1 (x) (hx : x ∈ shell 4 8) :
      B =ᶠ[𝓝 x] gaugeForm g fun y => χ y • gaugeForm v₁ A y := by
    filter_upwards [(isOpen_shell 4 8).mem_nhds hx] with y hy
    obtain ⟨h1, h2, -, -⟩ := hv₁ y hy
    have h3 : gaugeForm v A y = gaugeForm g (gaugeForm v₁ A) y :=
      gaugeForm_mul (h1.differentiableAt (by simp)) (hg.differentiable (by simp) y)
        (norm_ne_zero_iff.1 (by simp [h2]))
    ext1 w
    have h4 : Γ y w = (g y)⁻¹ * fderiv ℝ g y w := by simp [Γ, gaugeForm_apply]
    have h5 : B y w = χ y • gaugeForm v A y w + (1 - χ y) • Γ y w := rfl
    rw [h5, h4, h3, gaugeForm_apply, gaugeForm_apply g, smul_apply, mul_smul_comm, smul_mul_assoc]
    module
  have hBc (x) (hx : axisSq x < 64) (h5 : ¬axisSq x < 25) : x ∈ shell 4 8 :=
    ⟨by linarith, by linarith⟩
  have hΓ0 (x w w') : formCurvature Γ x w w' = 0 := by
    refine (formCurvature_gaugeForm (A := 0) (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hg0 x) contDiffAt_const w w').trans ?_
    simp [formCurvature, Ring.lie_def]
  have hmain (x) (hx : axisSq x < 64) : ContDiffAt ℝ ∞ B x ∧ (∀ w, (B x w).re = 0) ∧
      B (x + e) = B x ∧ ∀ w w', ‖formCurvature B x w w'‖ ≤
        (1 + 2 * (16 * D) * C + 2 * C ^ 2 * δ) * φ (x 0) * ‖w‖ * ‖w'‖ := by
    have hΓr (w) : (Γ x w).re = 0 := re_gaugeForm (by simp) (hg.differentiable (by simp) x)
      (Eventually.of_forall hg1) w
    have hΓe : Γ (x + e) = Γ x := gaugeForm_add_eq (k := c⁻¹) (hg.differentiable (by simp) x)
      (inv_ne_zero hc0) (Eventually.of_forall hgℓ) (by simp)
    have hqe : axisSq (x + e) = axisSq x := by
      simp [axisSq, e]
    have hC0 : 0 ≤ 1 + 2 * (16 * D) * C + 2 * C ^ 2 * δ := by positivity
    by_cases h5 : axisSq x < 25
    · have h1 := hB0 x h5
      refine ⟨hΓ.contDiffAt.congr_of_eventuallyEq h1, fun w => ?_, ?_, fun w w' => ?_⟩
      · rw [h1.eq_of_nhds, hΓr]
      · rw [(hB0 (x + e) (hqe ▸ h5)).eq_of_nhds, h1.eq_of_nhds, hΓe]
      · rw [formCurvature_congr h1, hΓ0, norm_zero]
        have := (hφδ (x 0)).1
        positivity
    · have hx4 := hBc x hx h5
      obtain ⟨h1, h2, h3⟩ := hv x hx4
      obtain ⟨h4, h6, h7, -⟩ := hv₁ x hx4
      have h8 : ∀ᶠ y in 𝓝 x, y ∈ shell 4 8 := (isOpen_shell 4 8).mem_nhds hx4
      have h9 : gaugeForm v A (x + e) = gaugeForm v A x :=
        gaugeForm_add_eq (k := 1) (h1.differentiableAt (by simp)) one_ne_zero
          (h8.mono fun y hy => by rw [(hv y hy).2.2, one_mul])
          fun w => by rw [hAℓ x (hA' x hx4), one_mul, mul_one]
      refine ⟨?_, fun w => ?_, ?_, fun w w' => ?_⟩
      · exact (hχ.contDiffAt.smul (contDiffAt_gaugeForm (n := ∞) h1
          (norm_ne_zero_iff.1 (by simp [h2])) (hAc x hx4))).add
            ((contDiffAt_const.sub hχ.contDiffAt).smul hΓ.contDiffAt)
      · have h10 := re_gaugeForm (fun w => hA.re x w (hA' x hx4)) (h1.differentiableAt (by simp))
          (h8.mono fun y hy => (hv y hy).2.1) w
        simp [B, h10, hΓr]
      · simp only [B, h9, hΓe, χ, hqe]
      · have h10 : ContDiffAt ℝ ∞ (gaugeForm v₁ A) x := contDiffAt_gaugeForm (n := ∞) h4
          (norm_ne_zero_iff.1 (by simp [h6])) (hAc x hx4)
        have h11 : ContDiffAt ℝ ∞ (fun y => χ y • gaugeForm v₁ A y) x := hχ.contDiffAt.smul h10
        have h12 (w) : ‖gaugeForm v₁ A x w‖ ≤ C * φ (x 0) * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg w))
        have h13 := hφ x (hA' x hx4) w w'
        rw [formCurvature_congr (hB1 x hx4), formCurvature_gaugeForm
          (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hg0 x)
            (h11.of_le (WithTop.coe_le_coe.2 le_top)), norm_mul, norm_mul,
          norm_inv, hg1, inv_one, one_mul, mul_one, formCurvature_smul
            (hχ.differentiable (by simp) x) (h10.differentiableAt (by simp)),
          formCurvature_gaugeForm (h4.of_le (WithTop.coe_le_coe.2 le_top))
            (norm_ne_zero_iff.1 (by simp [h6])) ((hAc x hx4).of_le (WithTop.coe_le_coe.2 le_top))]
        have c0 : 0 ≤ χ x ∧ χ x ≤ 1 :=
          ⟨sub_nonneg.2 (stepCutoff_le_one _ _), sub_le_self _ (stepCutoff_nonneg _ _)⟩
        have c1 : ‖χ x • ((v₁ x)⁻¹ * formCurvature A x w w' * v₁ x)‖ ≤ φ (x 0) * ‖w‖ * ‖w'‖ := by
          rw [norm_smul, norm_mul, norm_mul, norm_inv, h6, inv_one, one_mul, mul_one,
            Real.norm_of_nonneg c0.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) c0.2).trans h13
        have c2 (w w') : ‖fderiv ℝ χ x w • gaugeForm v₁ A x w'‖ ≤
            16 * D * ‖w‖ * (C * φ (x 0) * ‖w'‖) := by
          rw [norm_smul]
          exact mul_le_mul (hχD x hx w) (h12 w') (norm_nonneg _) (by positivity)
        have c3 : ‖(χ x ^ 2 - χ x) • ⁅gaugeForm v₁ A x w, gaugeForm v₁ A x w'⁆‖ ≤
            2 * ((C * φ (x 0) * ‖w‖) * (C * φ (x 0) * ‖w'‖)) := by
          rw [norm_smul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (abs_sq_sub_self_le c0.1 c0.2)).trans
            ((norm_lie_le _ _).trans ?_)
          have h14 := mul_le_mul (h12 w) (h12 w') (norm_nonneg _) ((norm_nonneg _).trans (h12 w))
          linarith
        refine (norm_add₃_le).trans ((add_le_add (add_le_add c1 ((norm_sub_le _ _).trans
          (add_le_add (c2 w w') (c2 w' w)))) c3).trans ?_)
        have h15 : 2 * C ^ 2 * (φ (x 0) * φ (x 0) * (‖w‖ * ‖w'‖)) ≤
            2 * C ^ 2 * (δ * φ (x 0) * (‖w‖ * ‖w'‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hφδ _).2 (hφδ _).1) (by positivity)) (by positivity)
        linarith
  exact ⟨B, v, ⟨fun x hx => (hmain x hx).1.contDiffWithinAt, fun x w hx => (hmain x hx).2.1 w⟩,
    fun x hx => (hmain x hx).2.2, fun x hx => ⟨(hv x hx).1, (hv x hx).2.1, (hv x hx).2.2,
        fun h => by
      simp only [B, hχ1 x (by linarith), one_smul, sub_self, zero_smul, add_zero]⟩⟩

theorem axisSq_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : axisSq (r • x) = r ^ 2 * axisSq x := by
  simp [axisSq]
  ring

/-- **Filling of a shell about the axis.**  A periodic form with small curvature on the shell is
joined, by a periodic gauge transformation, to a periodic form on the whole tube with as little
curvature. -/
theorem exists_shellFill : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {φ : ℝ → ℝ} {ℓ r : ℝ},
      0 < ℓ → 0 < r → IsConnectionOn A (shell r (16 * r)) → (∀ s, 0 ≤ φ s ∧ r ^ 2 * φ s ≤ δ) →
      (∀ x ∈ shell r (16 * r), ∀ v w, ‖formCurvature A x v w‖ ≤ φ (x 0) * ‖v‖ * ‖w‖) →
      (∀ x ∈ shell r (16 * r), A (x + EuclideanSpace.single 0 ℓ) = A x) →
        ∃ (B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
          (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]), IsConnectionOn B {x | axisSq x < (8 * r) ^ 2} ∧
          (∀ x, axisSq x < (8 * r) ^ 2 → B (x + EuclideanSpace.single 0 ℓ) = B x ∧
            ∀ w w', ‖formCurvature B x w w'‖ ≤ C * φ (x 0) * ‖w‖ * ‖w'‖) ∧
          ∀ x ∈ shell (4 * r) (8 * r), ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1 ∧
            v (x + EuclideanSpace.single 0 ℓ) = v x ∧
              ((6 * r) ^ 2 ≤ axisSq x → B x = gaugeForm v A x) := by
  obtain ⟨δ, C, hδ, hC, h⟩ := exists_shellFill_one
  refine ⟨δ, C, hδ, hC, fun {A φ ℓ r} hℓ hr hA hφδ hφ hAℓ => ?_⟩
  have hr0 := hr.ne'
  have hs (x : EuclideanSpace ℝ (Fin 4)) (a b : ℝ) : x ∈ shell a b ↔ r • x ∈ shell (a * r) (b * r)
      := by
    have h1 : 0 < r ^ 2 := by positivity
    simp only [shell, mem_ofPred_eq, axisSq_smul, mul_pow, mul_comm _ (r ^ 2),
      mul_lt_mul_iff_right₀ h1]
  have hs1 (x : EuclideanSpace ℝ (Fin 4)) : x ∈ shell 1 16 ↔ r • x ∈ shell r (16 * r) := by
    rw [hs, one_mul]
  have hs' (x : EuclideanSpace ℝ (Fin 4)) (a b : ℝ) : r⁻¹ • x ∈ shell a b ↔ x ∈ shell (a * r)
      (b * r) := by
    rw [hs, smul_inv_smul₀ hr0]
  have hq (x : EuclideanSpace ℝ (Fin 4)) : axisSq (r⁻¹ • x) < 64 ↔ axisSq x < (8 * r) ^ 2 := by
    rw [axisSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    ring_nf
  have hAc (x) (hx : x ∈ shell 1 16) : ContDiffAt ℝ ∞ A (0 + r • x) :=
    hA.contDiffOn.contDiffAt ((isOpen_shell _ _).mem_nhds (by rw [zero_add]; exact (hs1 x).1 hx))
  have h0 (x : EuclideanSpace ℝ (Fin 4)) (ℓ' : ℝ) : r • (x + EuclideanSpace.single 0 (ℓ' / r)) =
      r • x + EuclideanSpace.single 0 ℓ' := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
      field_simp
    · simp [hi]
  have h0' (x : EuclideanSpace ℝ (Fin 4)) : r⁻¹ • (x + EuclideanSpace.single 0 ℓ) =
      r⁻¹ • x + EuclideanSpace.single 0 (ℓ / r) := by
    rw [inv_smul_eq_iff₀ hr0, h0, smul_inv_smul₀ hr0]
  obtain ⟨B, v, hB, hB1, hv⟩ := h (A := rescale 0 r A) (φ := fun s => r ^ 2 * φ (r * s))
    (div_pos hℓ hr) ⟨fun x hx => (contDiffAt_rescale (hAc x hx)).contDiffWithinAt, fun x w hx => by
      simp [rescale, hA.re (r • x) w ((hs1 x).1 hx)]⟩
    (fun s => ⟨mul_nonneg (sq_nonneg r) (hφδ _).1, (hφδ _).2⟩) (fun x hx w w' => by
      rw [formCurvature_rescale ((hAc x hx).differentiableAt (by simp)), norm_smul, zero_add,
        Real.norm_of_nonneg (sq_nonneg r)]
      have h1 := mul_le_mul_of_nonneg_left (hφ _ ((hs1 x).1 hx) w w') (sq_nonneg r)
      refine h1.trans_eq ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring) fun x hx => by
      rw [rescale, rescale, zero_add, zero_add, h0, hAℓ _ ((hs1 x).1 hx)]
  have hBc (x) (hx : axisSq x < (8 * r) ^ 2) : ContDiffAt ℝ ∞ B (0 + r⁻¹ • x) := by
    refine hB.contDiffOn.contDiffAt (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt (by unfold axisSq; fun_prop) continuous_const
    · rw [zero_add]
      exact (hq x).2 hx
  refine ⟨rescale 0 r⁻¹ B, fun x => v (0 + r⁻¹ • x),
    ⟨fun x hx => (contDiffAt_rescale (hBc x hx)).contDiffWithinAt, fun x w hx => ?_⟩,
    fun x hx => ⟨?_, fun w w' => ?_⟩, fun x hx => ?_⟩
  · simp [rescale, hB.re (r⁻¹ • x) w ((hq x).2 hx)]
  · rw [rescale, rescale, zero_add, zero_add, h0', (hB1 _ ((hq x).2 hx)).1]
  · rw [formCurvature_rescale ((hBc x hx).differentiableAt (by simp)), norm_smul, zero_add,
      Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((hB1 _ ((hq x).2 hx)).2 w w') (sq_nonneg _)).trans_eq ?_
    simp only [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr0]
    field_simp
  · obtain ⟨h1, h2, h3, h4⟩ := hv _ ((hs' x 4 8).2 hx)
    have h5 : rescale 0 r⁻¹ (rescale 0 r A) = A := by
      funext y
      simp only [rescale, zero_add, smul_inv_smul₀ hr0, inv_smul_smul₀ hr0]
    have h6 : ContDiffAt ℝ ∞ v (0 + r⁻¹ • x) := by rwa [zero_add]
    refine ⟨h6.comp x (by fun_prop), by simpa only [zero_add] using h2,
      by simpa only [zero_add, h0'] using h3, fun hx6 => ?_⟩
    have h7 := gaugeForm_rescale (A := rescale 0 r A) (h6.differentiableAt (by simp))
    rw [h5] at h7
    rw [h7, rescale, rescale, zero_add, h4]
    rw [axisSq_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith

end FurtherProofs.InstantonKnot.ThinCircle
