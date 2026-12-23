/-
Maps of the complex plane along the rays.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap

/-!
# Maps along the rays

## Main definition

* `FurtherProofs.PropertyP.rayPlane a b`: the map of the plane along the rays for which the
  logarithm `t` of the radius becomes `a * t + b`.
-/

open scoped ContDiff ComplexConjugate Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map of the plane along the rays: the logarithm `t` of the radius becomes `a * t + b`. -/
def rayPlane (a b : ℝ) (z : ℂ) : ℂ :=
  Real.exp ((a - 1) / 2 * Real.log (z.re ^ 2 + z.im ^ 2) + b) * z

variable {a b : ℝ} {z : ℂ}

theorem normSq_pos_of_ne_zero (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  have := Complex.normSq_pos.2 hz
  rw [Complex.normSq_apply] at this
  nlinarith

theorem rayPlane_ne_zero (hz : z ≠ 0) : rayPlane a b z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hz

theorem log_norm_rayPlane (hz : z ≠ 0) : Real.log ‖rayPlane a b z‖ = a * Real.log ‖z‖ + b := by
  have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [rayPlane, h1, Real.log_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
  push_cast
  ring

theorem contDiffAt_rayPlane (hz : z ≠ 0) : ContDiffAt ℝ ∞ (rayPlane a b) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log (z.re ^ 2 + z.im ^ 2)) z :=
    (ContDiffAt.add (Complex.reCLM.contDiff.contDiffAt.pow 2)
      (Complex.imCLM.contDiff.contDiffAt.pow 2)).log (normSq_pos_of_ne_zero hz).ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((contDiffAt_const.mul h1).add contDiffAt_const).exp).mul contDiffAt_id

theorem planeDeriv_rayPlane (ha : 0 < a) (hz : z ≠ 0) :
    0 < (planeDeriv (rayPlane a b) z).det ∧ 0 ≤ (planeDeriv (rayPlane a b) z).trace := by
  have hq := normSq_pos_of_ne_zero hz
  obtain ⟨q, hq'⟩ : ∃ q, q = z.re ^ 2 + z.im ^ 2 := ⟨_, rfl⟩
  rw [← hq'] at hq
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp ((a - 1) / 2 * Real.log q + b) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hx := Complex.reCLM.hasFDerivAt (x := z)
  have hy := Complex.imCLM.hasFDerivAt (x := z)
  have h1 : HasDerivAt (fun q => Real.exp ((a - 1) / 2 * Real.log q + b))
      (r * ((a - 1) / 2 * q⁻¹)) q := by
    rw [hr]
    exact (((Real.hasDerivAt_log hq.ne').const_mul _).add_const _).exp
  rw [hq'] at h1
  have h2 : HasFDerivAt
      (fun w : ℂ => Real.exp ((a - 1) / 2 * Real.log (w.re ^ 2 + w.im ^ 2) + b)) _ z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun q => Real.exp ((a - 1) / 2 * Real.log q + b)) z h1
      (HasFDerivAt.fun_add (hx.pow 2) (hy.pow 2))
  have h3 := planeDeriv_eq (h2.fun_mul hx) (h2.fun_mul hy)
  have h4 : rayPlane a b = fun w =>
      ⟨Real.exp ((a - 1) / 2 * Real.log (w.re ^ 2 + w.im ^ 2) + b) * w.re,
        Real.exp ((a - 1) / 2 * Real.log (w.re ^ 2 + w.im ^ 2) + b) * w.im⟩ :=
    funext fun w => Complex.ext (Complex.re_ofReal_mul _ _) (Complex.im_ofReal_mul _ _)
  have h5 : planeDeriv (rayPlane a b) z = !![r + (a - 1) * (r / q * z.re ^ 2),
      (a - 1) * (r / q * (z.re * z.im)); (a - 1) * (r / q * (z.re * z.im)),
      r + (a - 1) * (r / q * z.im ^ 2)] := by
    rw [h4]
    refine h3.trans ?_
    rw [← hq', ← hr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  have h6 : r / q * z.re ^ 2 + r / q * z.im ^ 2 = r := by
    rw [← mul_add, ← hq']
    field_simp
  rw [h5, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  constructor
  · refine (show 0 < a * r ^ 2 by positivity).trans_eq ?_
    linear_combination -r * (a - 1) * h6
  · linarith [mul_pos ha hr0, congrArg ((a - 1) * ·) h6]

theorem rayPlane_conj : rayPlane a b (conj z) = conj (rayPlane a b z) := by
  simp only [rayPlane, map_mul, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im, neg_sq]

/-- The map along the rays is injective. -/
theorem injOn_rayPlane (ha : a ≠ 0) : InjOn (rayPlane a b) {0}ᶜ := fun z hz w hw h => by
  have h1 := congrArg (fun z => Real.log ‖z‖) h
  simp only [log_norm_rayPlane hz, log_norm_rayPlane hw] at h1
  have h2 : ‖z‖ = ‖w‖ := Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)
    (mul_left_cancel₀ ha (by linarith))
  have h3 : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [rayPlane, h3, h2] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h

end FurtherProofs.PropertyP
