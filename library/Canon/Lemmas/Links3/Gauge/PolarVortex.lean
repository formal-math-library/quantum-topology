/-
The vortex equations in polar coordinates.
-/
import Canon.Published3.Gauge.Vortex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The vortex equations in polar coordinates

## Main definitions

* `Published3.Gauge.polarSection N f`: the section `f(r) exp (i N θ)` over the plane.
* `Published3.Gauge.polarForm a`: the one-form `a(r) dθ`.

## Main results

* `Published3.Gauge.isVortexOn_polar_iff`: outside the origin they form a vortex exactly if `f` and
  `a` satisfy the equations of a radially symmetric vortex.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace Published3.Gauge

variable {ρ : ℝ → ℝ} {N : ℕ} {f a : ℝ → ℝ}

/-- The section `f(r) exp (i N θ)` of the trivial line bundle over the plane. -/
def polarSection (N : ℕ) (f : ℝ → ℝ) (z : ℂ) : ℂ := f ‖z‖ * (z / ‖z‖) ^ N

/-- The one-form `a(r) dθ` on the plane. -/
def polarForm (a : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  a ‖z‖ • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)

/-- The derivative of the radius. -/
theorem hasFDerivAt_radius {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by simpa using hz)
  refine (h1.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_fderiv ?_
  · exact (Real.sqrt_sq (norm_nonneg w)).symm
  · ext v
    simp
    ring

/-- The derivative of the unit vector in the direction of a point. -/
theorem hasFDerivAt_unit {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => w / ‖w‖) ((‖z‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ -
      ((‖z‖ ^ 3)⁻¹ • innerSL ℝ z).smulRight z) z := by
  have h1 := (((hasDerivAt_inv (norm_ne_zero_iff.2 hz)).comp_hasFDerivAt z
    (hasFDerivAt_radius hz)).smul (hasFDerivAt_id z))
  refine (h1.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_fderiv ?_
  · simp [div_eq_inv_mul]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp
    ring

/-- The vortex equations for the section `f(r) exp (i N θ)` and the connection `d - i a(r) dθ`. -/
theorem sectionDerivative_polar {f' : ℝ} {z : ℂ} (hz : z ≠ 0) (hf : HasDerivAt f f' ‖z‖) :
    sectionDerivative (polarForm a) 1 (polarSection N f) z +
        I * sectionDerivative (polarForm a) I (polarSection N f) z =
      ((f' - (N - a ‖z‖) * f ‖z‖ / ‖z‖ : ℝ) : ℂ) * (z / ‖z‖) ^ (N + 1) := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
    (hf.comp_hasFDerivAt z (hasFDerivAt_radius hz))).mul ((hasFDerivAt_unit hz).pow N)
  have h2 : HasFDerivAt (polarSection N f) _ z := h1
  have hN : (N : ℂ) * (z / ‖z‖) ^ (N - 1) * (z / ‖z‖) = N * (z / ‖z‖) ^ N := by
    rcases N with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  have hu := Complex.re_add_im z
  simp only [sectionDerivative, h2.fderiv, polarForm]
  simp [polarSection, Complex.normSq_eq_norm_sq, div_eq_mul_inv, ← inv_pow, pow_succ _ N] at hN ⊢
  generalize ((‖z‖ : ℝ) : ℂ)⁻¹ = s at hN ⊢
  generalize (z * s) ^ (N - 1) = P at hN ⊢
  generalize (z * s) ^ N = Q at hN ⊢
  linear_combination (-(f ‖z‖ * N * P * s ^ 3 * z) + Q * f' * s + a ‖z‖ * s ^ 2 * f ‖z‖ * Q) * hu +
    (f ‖z‖ * N * P * s - a ‖z‖ * s ^ 2 * f ‖z‖ * Q * z.re) * Complex.I_sq -
    f ‖z‖ * s ^ 2 * z * hN

theorem differentiableAt_polarForm {z : ℂ} (hz : z ≠ 0) (ha : DifferentiableAt ℝ a ‖z‖) :
    DifferentiableAt ℝ (polarForm a) z := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => w⁻¹) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  exact (ha.comp z (hasFDerivAt_radius hz).differentiableAt).smul
    ((differentiableAt_const _).clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp z h1))

/-- The curvature of the connection `d - i a(r) dθ`. -/
theorem curl_polar {a' : ℝ} {z : ℂ} (hz : z ≠ 0) (ha : HasDerivAt a a' ‖z‖) :
    fderiv ℝ (polarForm a) z 1 I - fderiv ℝ (polarForm a) z I 1 = a' / ‖z‖ := by
  have h1 : HasFDerivAt (fun w : ℂ => w⁻¹) _ z := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h2 : ∀ u v : ℂ, fderiv ℝ (polarForm a) z u v =
      a ‖z‖ * (-(z ^ 2)⁻¹ * u * v).im + a' * (‖z‖⁻¹ * inner ℝ z u) * (z⁻¹ * v).im := fun u v => by
    have h3 := ((differentiableAt_polarForm hz ha.differentiableAt).hasFDerivAt.clm_apply
      (hasFDerivAt_const v z))
    have h4 := (ha.comp_hasFDerivAt z (hasFDerivAt_radius hz)).mul
      (Complex.imCLM.hasFDerivAt.comp z (h1.mul_const v))
    have h5 := congrArg (fun L => L u) (h3.unique h4)
    simp at h5
    rw [h5]
    simp
    ring
  have h3 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h4 := norm_ne_zero_iff.2 hz
  rw [h2, h2]
  simp [Complex.normSq_eq_norm_sq]
  field_simp
  linear_combination a' * h3

/-- Solutions of the equations of a radially symmetric vortex are smooth outside the origin. -/
theorem contDiffOn_of_hasDerivAt (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))
    (h : ∀ r, 0 < r → HasDerivAt f ((N - a r) * f r / r) r ∧
      HasDerivAt a (ρ r / 2 * r * (1 - f r ^ 2)) r) :
    ContDiffOn ℝ ∞ f (Ioi 0) ∧ ContDiffOn ℝ ∞ a (Ioi 0) := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0) ∧ ContDiffOn ℝ n a (Ioi 0) := fun n => by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.2 fun r hr => (h r hr).1.continuousAt.continuousWithinAt,
        contDiffOn_zero.2 fun r hr => (h r hr).2.continuousAt.continuousWithinAt⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩ <;> push_cast <;> rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      · refine ⟨fun r hr => (h r hr).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine (((contDiffOn_const.sub ih.2).mul ih.1).div contDiffOn_id fun r hr =>
          (ne_of_gt hr)).congr fun r hr => (h r hr).1.deriv
      · refine ⟨fun r hr => (h r hr).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine ((((hρ.of_le (by exact_mod_cast le_top)).div_const 2).mul contDiffOn_id).mul
          (contDiffOn_const.sub (ih.1.pow 2))).congr fun r hr => (h r hr).2.deriv
  exact ⟨contDiffOn_infty.2 fun n => (key n).1, contDiffOn_infty.2 fun n => (key n).2⟩

theorem norm_polarSection {z : ℂ} (hz : z ≠ 0) : ‖polarSection N f z‖ ^ 2 = f ‖z‖ ^ 2 := by
  simp [polarSection, hz]

/-- Outside the origin the section `f(r) exp (i N θ)` and the connection `d - i a(r) dθ` form a
vortex exactly if `f` and `a` satisfy the equations of a radially symmetric vortex. -/
theorem isVortexOn_polar_iff (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0)) :
    IsVortexOn (fun z => ρ ‖z‖) (polarForm a) (polarSection N f) {0}ᶜ ↔
      ∀ r, 0 < r → HasDerivAt f ((N - a r) * f r / r) r ∧
        HasDerivAt a (ρ r / 2 * r * (1 - f r ^ 2)) r := by
  constructor
  · intro h r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hnr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
    have hfd : DifferentiableAt ℝ f r := by
      have h1 := (h.contDiffOn_section.contDiffAt (isOpen_compl_singleton.mem_nhds hr0)
        ).differentiableAt (by simp)
      refine (Complex.reCLM.differentiableAt.comp r
        (h1.comp r Complex.ofRealCLM.differentiableAt)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      simp [polarSection, abs_of_pos (mem_Ioi.1 ht), ht0]
    have had : DifferentiableAt ℝ a r := by
      have h1 := (h.contDiffOn_form.contDiffAt (isOpen_compl_singleton.mem_nhds hr0)
        ).differentiableAt (by simp)
      refine ((h1.comp r Complex.ofRealCLM.differentiableAt).clm_apply
        (Complex.ofRealCLM.differentiableAt.mul_const I)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      simp [polarForm, abs_of_pos (mem_Ioi.1 ht), ht0]
    have h1 := h.holomorphic r hr0
    have h2 := h.curvature r hr0
    rw [sectionDerivative_polar hr0 (by rw [hnr]; exact hfd.hasDerivAt), hnr] at h1
    rw [curl_polar hr0 (by rw [hnr]; exact had.hasDerivAt), norm_polarSection hr0, hnr] at h2
    refine ⟨hfd.hasDerivAt.congr_deriv ?_, had.hasDerivAt.congr_deriv ?_⟩
    · rw [div_self hr0, one_pow, mul_one, Complex.ofReal_eq_zero] at h1
      exact sub_eq_zero.1 h1
    · rw [div_eq_iff hr.ne'] at h2
      rw [h2]
      ring
  · intro h
    have hs := contDiffOn_of_hasDerivAt hρ h
    have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) {0}ᶜ := contDiffOn_id.norm ℝ fun z hz => hz
    have hm : MapsTo (fun z : ℂ => ‖z‖) {0}ᶜ (Ioi 0) := fun z hz => norm_pos_iff.2 hz
    refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · exact (hs.2.comp hn hm).smul (contDiffOn_const.clm_comp
        ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
          fun z hz => (contDiffAt_inv ℝ hz).contDiffWithinAt))
    · exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hs.1.comp hn hm)).mul
        ((contDiffOn_id.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hn).inv
          fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).pow N)).congr
        fun z _ => by simp [polarSection, div_eq_mul_inv]
    · have hr := norm_pos_iff.2 hz
      rw [sectionDerivative_polar hz (h _ hr).1, sub_self, Complex.ofReal_zero, zero_mul]
    · have hr := norm_pos_iff.2 hz
      rw [curl_polar hz (h _ hr).2, norm_polarSection hz]
      field_simp

end Published3.Gauge

end
