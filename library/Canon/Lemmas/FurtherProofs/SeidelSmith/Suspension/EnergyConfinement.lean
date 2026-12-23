/-
Maps of the disc with positive energy are bounded by their boundary values.
-/
import Canon.Lemmas.FloerAnalysis.TR.Carleman
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Confinement by energy

Let `v` be a map of the disc into a Hermitian space on whose derivatives the symplectic form is
positive.  If `v` is holomorphic where `a < ‖v‖² < a + 1` and `‖v‖² < a` on the boundary, then
`‖v‖² ≤ a` everywhere: the exterior derivative of the Liouville form, cut off below `a`, has
integral zero and is not negative.  No condition is put on `v` where `‖v‖² ≥ a + 1`.

## Main results

* `SeidelSmith.fderiv_add_fderiv_eq_zero`: a divergence with compact support that is not negative
  vanishes.
* `SeidelSmith.norm_sq_le_of_im_inner_pos`: the bound.
-/

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace SeidelSmith

/-- The divergence of a vector field with compact support in the plane vanishes if it is not
negative. -/
theorem fderiv_add_fderiv_eq_zero {a b : ℂ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) {v w : ℂ}
    (h : ∀ z, 0 ≤ fderiv ℝ a z v + fderiv ℝ b z w) (z : ℂ) :
    fderiv ℝ a z v + fderiv ℝ b z w = 0 := by
  have h1 : Continuous fun z => fderiv ℝ a z v :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous fun z => fderiv ℝ b z w :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h3 := hac.fderiv_apply ℝ v
  have h4 := hbc.fderiv_apply ℝ w
  by_contra hz
  have h5 := (h1.add h2).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
    (h3.add h4) h hz
  rw [integral_add' (h1.integrable_of_hasCompactSupport h3)
    (h2.integrable_of_hasCompactSupport h4), FloerAnalysis.integral_fderiv_apply_eq_zero ha hac,
    FloerAnalysis.integral_fderiv_apply_eq_zero hb hbc, add_zero] at h5
  exact h5.false

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {v : ℂ → F} {a : ℝ}

/-- The derivative of the square of the norm of a map. -/
theorem fderiv_norm_sq_apply_of_complex {z : ℂ} (hv : DifferentiableAt ℝ v z) (ξ : ℂ) :
    fderiv ℝ (fun z => ‖v z‖ ^ 2) z ξ = 2 * (⟪v z, fderiv ℝ v z ξ⟫_ℂ).re := by
  let := InnerProductSpace.complexToReal (G := F)
  have h := hv.hasFDerivAt.norm_sq.fderiv
  rw [h, smul_apply, nsmul_eq_mul]
  rfl

/-- The derivative of a smooth step, where it is not zero, is positive, and the step is neither
`0` nor `1`. -/
theorem deriv_smoothTransition_pos {t : ℝ} (ht : deriv Real.smoothTransition t ≠ 0) :
    0 < deriv Real.smoothTransition t ∧ t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(Real.smoothTransition.monotone.deriv_nonneg).lt_of_ne' ht, ?_, ?_⟩ <;>
    refine lt_of_not_ge fun h => ht ?_
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.smoothTransition.zero_of_nonpos h]
    exact Real.smoothTransition.nonneg s
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.smoothTransition.one_of_one_le h]
    exact Real.smoothTransition.le_one s

/-- The derivative of the smooth step from `a` to `a + 1`, evaluated at the square of the norm. -/
theorem fderiv_smoothTransition_norm_sq {z : ℂ} (hv : DifferentiableAt ℝ v z) (ξ : ℂ) :
    fderiv ℝ (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a)) z ξ =
      deriv Real.smoothTransition (‖v z‖ ^ 2 - a) * (2 * (⟪v z, fderiv ℝ v z ξ⟫_ℂ).re) := by
  have h1 : DifferentiableAt ℝ (fun z => ‖v z‖ ^ 2) z := by
    let := InnerProductSpace.complexToReal (G := F)
    exact hv.hasFDerivAt.norm_sq.differentiableAt
  have h2 : DifferentiableAt ℝ Real.smoothTransition (‖v z‖ ^ 2 - a) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
  have h3 := (h2.hasDerivAt.comp_hasFDerivAt z (h1.hasFDerivAt.sub_const a)).fderiv
  rw [show (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a)) =
    Real.smoothTransition ∘ fun z => ‖v z‖ ^ 2 - a from rfl, h3, smul_apply,
    fderiv_norm_sq_apply_of_complex hv, smul_eq_mul]

/-- The smooth step from `a` to `a + 1`, evaluated at the square of the norm, is smooth. -/
theorem contDiffAt_smoothTransition_norm_sq {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    ContDiffAt ℝ 1 (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a)) z :=
  Real.smoothTransition.contDiffAt.comp z
    (((hv.of_le (by norm_num)).norm_sq ℂ).sub contDiffAt_const)

/-- The exterior derivative of the Liouville form with a smooth step as a factor is at least the
multiple of the symplectic form, if the map is holomorphic where the step is not constant. -/
theorem smoothTransition_mul_le {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (hol : a < ‖v z‖ ^ 2 → ‖v z‖ ^ 2 < a + 1 →
      fderiv ℝ v z Complex.I = Complex.I • fderiv ℝ v z 1) :
    Real.smoothTransition (‖v z‖ ^ 2 - a) *
        (⟪fderiv ℝ v z 1, fderiv ℝ v z Complex.I⟫_ℂ).im ≤
      fderiv ℝ (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a) *
          ((⟪v z, fderiv ℝ v z Complex.I⟫_ℂ).im / 2)) z 1 +
        fderiv ℝ (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a) *
          ((⟪v z, fderiv ℝ v z 1⟫_ℂ).im / 2)) z (-Complex.I) := by
  have hd := hv.differentiableAt (by simp)
  have hc := (contDiffAt_smoothTransition_norm_sq (a := a) hv).differentiableAt one_ne_zero
  have hm : ∀ ξ η, fderiv ℝ (fun z => Real.smoothTransition (‖v z‖ ^ 2 - a) *
      ((⟪v z, fderiv ℝ v z ξ⟫_ℂ).im / 2)) z η =
        Real.smoothTransition (‖v z‖ ^ 2 - a) *
          fderiv ℝ (fun q => (⟪v q, fderiv ℝ v q ξ⟫_ℂ).im / 2) z η +
        (⟪v z, fderiv ℝ v z ξ⟫_ℂ).im / 2 * (deriv Real.smoothTransition (‖v z‖ ^ 2 - a) *
          (2 * (⟪v z, fderiv ℝ v z η⟫_ℂ).re)) := fun ξ η => by
    rw [fderiv_fun_mul hc ((contDiffAt_liouville hv ξ).differentiableAt one_ne_zero), add_apply,
      smul_apply, smul_apply, fderiv_smoothTransition_norm_sq hd, smul_eq_mul, smul_eq_mul]
  have h1 := fderiv_liouville_sub hv 1 Complex.I
  have h2 : 0 ≤ deriv Real.smoothTransition (‖v z‖ ^ 2 - a) *
      ((⟪v z, fderiv ℝ v z Complex.I⟫_ℂ).im * (⟪v z, fderiv ℝ v z 1⟫_ℂ).re -
        (⟪v z, fderiv ℝ v z 1⟫_ℂ).im * (⟪v z, fderiv ℝ v z Complex.I⟫_ℂ).re) := by
    by_cases h : deriv Real.smoothTransition (‖v z‖ ^ 2 - a) = 0
    · rw [h, zero_mul]
    obtain ⟨h3, h4, h5⟩ := deriv_smoothTransition_pos h
    refine mul_nonneg h3.le ?_
    rw [hol (by linarith) (by linarith), inner_smul_right, Complex.I_mul_im, Complex.I_mul_re]
    nlinarith [sq_nonneg (⟪v z, fderiv ℝ v z 1⟫_ℂ).re, sq_nonneg (⟪v z, fderiv ℝ v z 1⟫_ℂ).im]
  rw [map_neg, hm, hm, ← h1]
  linarith

/-- The map is locally constant where the square of its norm exceeds `a`: the cut-off Liouville form
has compact support, so the integral of its exterior derivative is zero. -/
theorem fderiv_eq_zero_of_im_inner_pos (hc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖v z‖ ^ 2 < a)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z ≠ 0 →
      0 < (⟪fderiv ℝ v z 1, fderiv ℝ v z Complex.I⟫_ℂ).im)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, a < ‖v z‖ ^ 2 → ‖v z‖ ^ 2 < a + 1 →
      fderiv ℝ v z Complex.I = Complex.I • fderiv ℝ v z 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h : a < ‖v z‖ ^ 2) : fderiv ℝ v z = 0 := by
  set f : ℂ → ℂ → ℝ := fun ξ z => Real.smoothTransition (‖v z‖ ^ 2 - a) *
    ((⟪v z, fderiv ℝ v z ξ⟫_ℂ).im / 2)
  set K : Set ℂ := closedBall 0 1 ∩ (fun z => ‖v z‖ ^ 2) ⁻¹' Ici a
  have hvz : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 v z := fun z hz =>
    hv.contDiffAt (isOpen_ball.mem_nhds hz)
  have hK : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
    ((hc.norm.pow 2).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
    inter_subset_left
  have hKb : K ⊆ ball 0 1 := fun z hz => (mem_closedBall.1 hz.1).lt_of_ne fun h =>
    (hb z h).not_ge hz.2
  have h0 : ∀ ξ, EqOn ((ball (0 : ℂ) 1).indicator (f ξ)) 0 Kᶜ := fun ξ z hz => by
    by_cases h : z ∈ ball (0 : ℂ) 1
    · have h1 : ‖v z‖ ^ 2 < a := lt_of_not_ge fun h1 => hz ⟨ball_subset_closedBall h, h1⟩
      exact (indicator_of_mem h _).trans
        (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _)
    · exact indicator_of_notMem h _
  have h1 : ∀ ξ, ∀ z ∈ ball (0 : ℂ) 1, (ball (0 : ℂ) 1).indicator (f ξ) =ᶠ[𝓝 z] f ξ :=
    fun ξ z hz => Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
      indicator_of_mem hw _
  have h2 : ∀ ξ, ∀ z ∉ K, (ball (0 : ℂ) 1).indicator (f ξ) =ᶠ[𝓝 z] 0 := fun ξ z hz =>
    Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) (h0 ξ)
  have h3 : ∀ ξ, ContDiff ℝ 1 ((ball (0 : ℂ) 1).indicator (f ξ)) := fun ξ =>
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ K
      · exact ((contDiffAt_smoothTransition_norm_sq (hvz z (hKb hz))).mul
          (contDiffAt_liouville (hvz z (hKb hz)) ξ)).congr_of_eventuallyEq (h1 ξ z (hKb hz))
      · exact contDiffAt_const.congr_of_eventuallyEq (h2 ξ z hz)
  have h4 : ∀ ξ, HasCompactSupport ((ball (0 : ℂ) 1).indicator (f ξ)) := fun ξ =>
    HasCompactSupport.of_support_subset_isCompact hK fun z hz => by_contra fun h => hz (h0 ξ h)
  have hle : ∀ z ∈ ball (0 : ℂ) 1, Real.smoothTransition (‖v z‖ ^ 2 - a) *
      (⟪fderiv ℝ v z 1, fderiv ℝ v z Complex.I⟫_ℂ).im ≤
        fderiv ℝ ((ball (0 : ℂ) 1).indicator (f Complex.I)) z 1 +
          fderiv ℝ ((ball (0 : ℂ) 1).indicator (f 1)) z (-Complex.I) := fun z hz => by
    rw [(h1 _ z hz).fderiv_eq, (h1 _ z hz).fderiv_eq]
    exact smoothTransition_mul_le (hvz z hz) (hol z hz)
  have hsum := fderiv_add_fderiv_eq_zero (h3 Complex.I) (h3 1) (h4 _) (h4 _)
    (v := 1) (w := -Complex.I) fun z => by
      by_cases hz : z ∈ K
      · refine (mul_nonneg (Real.smoothTransition.nonneg _) ?_).trans (hle z (hKb hz))
        by_cases h : fderiv ℝ v z = 0
        · simp [h]
        · exact (hpos z (hKb hz) h).le
      · rw [(h2 _ z hz).fderiv_eq, (h2 _ z hz).fderiv_eq]
        simp
  by_contra h5
  exact ((mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 h)) (hpos z hz h5)).trans_le
    (hle z hz)).ne' (hsum z)

/-- **Confinement by energy.**  Let the symplectic form be positive on the derivatives of a map of
the disc.  If the map is holomorphic where the square of its norm lies between `a` and `a + 1`, and
this square is less than `a` on the boundary, it is nowhere more than `a`. -/
theorem norm_sq_le_of_im_inner_pos (hc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖v z‖ ^ 2 < a)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z ≠ 0 →
      0 < (⟪fderiv ℝ v z 1, fderiv ℝ v z Complex.I⟫_ℂ).im)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, a < ‖v z‖ ^ 2 → ‖v z‖ ^ 2 < a + 1 →
      fderiv ℝ v z Complex.I = Complex.I • fderiv ℝ v z 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖v z‖ ^ 2 ≤ a := by
  set c : ℂ → ℝ := fun z => Real.smoothTransition (‖v z‖ ^ 2 - a)
  have hvz : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 v z := fun z hz =>
    hv.contDiffAt (isOpen_ball.mem_nhds hz)
  have h0 : EqOn (fderiv ℝ c) 0 (ball 0 1) := fun z hz => ContinuousLinearMap.ext fun ξ => by
    rw [fderiv_smoothTransition_norm_sq ((hvz z hz).differentiableAt (by simp))]
    by_cases h : deriv Real.smoothTransition (‖v z‖ ^ 2 - a) = 0
    · rw [h, zero_mul]
      rfl
    · rw [fderiv_eq_zero_of_im_inner_pos hc hv hb hpos hol hz
        (by linarith [(deriv_smoothTransition_pos h).2.1])]
      simp
  have h1 : EqOn c (fun _ => c 0) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) (fun z hz => ?_)
      (Real.smoothTransition.continuous.comp_continuousOn ((hc.norm.pow 2).sub continuousOn_const))
      continuousOn_const ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw => ((contDiffAt_smoothTransition_norm_sq (hvz w hw)).differentiableAt
        one_ne_zero).differentiableWithinAt) h0 hz (mem_ball_self one_pos)
  have h2 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h3 : c 1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hb 1 h2])
  linarith [Real.smoothTransition.zero_iff_nonpos.1
    (((h1 hz).trans (h1 (sphere_subset_closedBall h2)).symm).trans h3)]

end SeidelSmith
