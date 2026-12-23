/-
A symplectic embedding of the plane that is a Hamiltonian flow on every disc, but not onto.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.NaiveTransport
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The plane as a half plane

The Hamiltonian `e^(-x) y` of the plane has a flow for all positive times, which moves the plane
into the half plane of positive real part by the time one.  On every disc it is the flow of a
Hamiltonian of compact support.

## Main results

* `KhovanovStudies.SymplecticKhovanov.exists_isHamiltonianFlow_toHalfPlane`
* `KhovanovStudies.SymplecticKhovanov.toHalfPlane_re_pos`
-/

open Set Filter Metric EmbeddedKahler Function
open scoped Topology ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- The flow of the Hamiltonian `e^(-x) y` of the plane, for positive times. -/
def toHalfPlane (t : ℝ) (z : ℂ) : ℂ :=
  (Real.log (t + Real.exp z.re) : ℝ) + (z.im * (1 + t * Real.exp (-z.re)) : ℝ) * Complex.I

/-- At the time one the flow has carried the plane into a half plane. -/
theorem toHalfPlane_re_pos (z : ℂ) : 0 < (toHalfPlane 1 z).re := by
  rw [toHalfPlane, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]
  exact Real.log_pos (by linarith [Real.exp_pos z.re])

/-- The velocity of the flow is the Hamiltonian field of `e^(-x) y`. -/
theorem hasDerivAt_toHalfPlane {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    HasDerivAt (fun s => toHalfPlane s z) (SeidelSmith.hamiltonianField
      (fun _ : ℂ => (0 : Fin 0 → ℂ)) (toHalfPlane t z)
      (fderiv ℝ (fun w : ℂ => Real.exp (-w.re) * w.im) (toHalfPlane t z))) t := by
  have hp : 0 < t + Real.exp z.re := add_pos_of_nonneg_of_pos ht (Real.exp_pos _)
  have h1 := (((hasDerivAt_id t).add_const (Real.exp z.re)).log hp.ne').ofReal_comp.add
    (((((hasDerivAt_id t).mul_const (Real.exp (-z.re))).const_add 1).const_mul
      z.im).ofReal_comp.mul_const Complex.I)
  refine h1.congr_deriv (SeidelSmith.eq_hamiltonianField (Subsingleton.elim _ _) fun w _ => ?_)
  have h2 : HasFDerivAt (fun w : ℂ => Real.exp (-w.re) * w.im) _ (toHalfPlane t z) :=
    (Complex.reCLM.hasFDerivAt.neg.exp).mul Complex.imCLM.hasFDerivAt
  rw [h2.fderiv]
  have hX : Real.exp (-(toHalfPlane t z).re) = (t + Real.exp z.re)⁻¹ := by
    rw [toHalfPlane, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero, Real.exp_neg, Real.exp_log hp]
  have hY : (toHalfPlane t z).im = z.im * (1 + t * Real.exp (-z.re)) := by
    rw [toHalfPlane, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
  have hb : (1 + t * Real.exp (-z.re)) * (t + Real.exp z.re)⁻¹ = Real.exp (-z.re) := by
    rw [Real.exp_neg]
    field_simp
    ring
  change (w * (starRingEnd ℂ) ((1 / (t + Real.exp z.re) : ℝ) +
    (z.im * (1 * Real.exp (-z.re)) : ℝ) * Complex.I)).im = Real.exp (-(toHalfPlane t z).re) * w.im +
      (toHalfPlane t z).im * (Real.exp (-(toHalfPlane t z).re) * -w.re)
  have key (a b : ℝ) : (w * (starRingEnd ℂ) (a + b * Complex.I)).im = a * w.im - b * w.re := by
    simp
    ring
  rw [key, hX, hY]
  linear_combination z.im * w.re * hb

/-- **On every disc the embedding of the plane into a half plane is a Hamiltonian flow.** -/
theorem exists_isHamiltonianFlow_toHalfPlane (R : ℝ) : ∃ H Ψ,
    IsHamiltonianFlow (univ : Set ℂ) H Ψ ∧ EqOn (Ψ 1) (toHalfPlane 1) (closedBall 0 R) := by
  let H : ℂ → ℝ := fun z => Real.exp (-z.re) * z.im
  have hH : ContDiff ℝ ∞ H :=
    (Real.contDiff_exp.comp Complex.reCLM.contDiff.neg).mul Complex.imCLM.contDiff
  have hc : ContinuousOn (uncurry toHalfPlane) (Icc 0 1 ×ˢ closedBall 0 R) := by
    refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log
      (by fun_prop) fun p hp => ?_)) (by fun_prop)
    exact (add_pos_of_nonneg_of_pos hp.1.1 (Real.exp_pos _)).ne'
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := SeidelSmith.exists_cutoff isOpen_univ
    ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image_of_continuousOn hc) (subset_univ _)
  have hH' : ContDiff ℝ ∞ fun z => χ z * H z := hχ.mul hH
  obtain ⟨Φ, -, hΦ⟩ := isRegularFibre_univ.exists_family_isHamiltonianFlow (P := ℝ)
    (H := fun _ _ z => χ z * H z) (hH'.comp (contDiff_snd.comp contDiff_snd)) hχc.isCompact
    (subset_univ _) fun _ _ _ z _ hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hH0 : ContDiff ℝ ∞ (uncurry fun (_ : ℝ) z => χ z * H z) := hH'.comp contDiff_snd
  refine ⟨_, Φ 0, hΦ 0, fun z hz => ?_⟩
  refine isRegularFibre_univ.eqOn_of_isSolution hH0 (χ := fun _ => 1) contDiff_const
    (f := fun s => Φ 0 s z) (g := fun s => toHalfPlane s z) (fun s hs => ?_) (fun s hs => ?_) ?_
    (right_mem_Icc.2 zero_le_one)
  · rw [one_smul]
    exact ⟨mem_univ _, isRegularFibre_univ.hasDerivWithinAt_flow hH0
      (hΦ 0).toIsExactHamiltonianIsotopy (mem_univ _) hs⟩
  · have h1 : (fun w => χ w * H w) =ᶠ[𝓝 (toHalfPlane s z)] H := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
        (mem_image_of_mem (uncurry toHalfPlane) (mk_mem_prod hs hz)))] with w hw
      rw [hw, one_mul]
    rw [one_smul, h1.fderiv_eq]
    exact ⟨mem_univ _, (hasDerivAt_toHalfPlane hs.1 z).hasDerivWithinAt⟩
  · rw [(hΦ 0).map_zero z (mem_univ z)]
    simp [toHalfPlane]

end KhovanovStudies.SymplecticKhovanov
