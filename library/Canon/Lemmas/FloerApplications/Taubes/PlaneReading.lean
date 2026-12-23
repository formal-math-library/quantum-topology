/-
The translation of the hyperboloid plane and the reading of its frame at the circle.
-/
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicOrientation
import Canon.Lemmas.FloerApplications.Taubes.PlaneFields

/-!
# Translation and the radial frame

The normal part of the translation has in the frame the coefficient
`2 exp (-1 / (2 (1 + |w|²))) / √(1 + |w|²)`, a decaying solution of the equation of the plane.
Read in the radial frame of the circle the frame of the plane is a negative multiple.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.translationField_eq`.
* `FarFloer.Taubes.HyperboloidPlane.frameCoordinate_planeVector`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The coefficient of the translation in the frame. -/
def translationCoefficient (w : ℂ) : ℂ :=
  ((2 / size w * Real.exp (-(1 / (2 * (1 + Complex.normSq w)))) : ℝ) : ℂ)

theorem isPlaneSection_translationCoefficient : IsPlaneSection translationCoefficient := by
  have hu : ContDiff ℝ ∞ Complex.normSq := by
    simp only [funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_const.div contDiff_size fun w =>
    (size_pos w).ne').mul ((contDiff_const.div (contDiff_const.mul (contDiff_const.add hu))
      fun w => ?_).neg.exp)), 1, one_pos, 2, fun w => ?_⟩
  · have := Complex.normSq_nonneg w
    positivity
  · have hS := size_pos w
    have hu := Complex.normSq_nonneg w
    rw [translationCoefficient, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_one_mul,
      Real.exp_neg (Real.log _), Real.exp_log hS, ← div_eq_mul_inv]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (by positivity)

/-- Translation solves the equation of the plane. -/
theorem planeEquation_translationCoefficient (w : ℂ) :
    planeEquation translationCoefficient w = 0 := by
  have hu := Complex.normSq_nonneg w
  set G := fun u : ℝ => 2 / Real.sqrt (1 + u) * Real.exp (-(1 / (2 * (1 + u))))
  set d := -(Complex.normSq w / (2 * (1 + Complex.normSq w) ^ 2)) * G (Complex.normSq w)
  have hG : HasDerivAt G d (Complex.normSq w) := by
    have h1 := (hasDerivAt_id' (Complex.normSq w)).const_add 1
    refine (((hasDerivAt_const _ (2 : ℝ)).fun_div (h1.sqrt (by positivity))
      (Real.sqrt_pos.2 (by positivity)).ne').fun_mul
        (((hasDerivAt_const _ (1 : ℝ)).fun_div (h1.const_mul 2) (by positivity)).fun_neg.exp)
      ).congr_deriv ?_
    have hs := Real.sq_sqrt (show 0 ≤ 1 + Complex.normSq w by positivity)
    have := Real.sqrt_pos.2 (show 0 < 1 + Complex.normSq w by positivity)
    simp only [d, G]
    field_simp
    rw [hs]
    ring
  have hn : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    refine (((Complex.reCLM.hasFDerivAt (x := w)).fun_mul (Complex.reCLM.hasFDerivAt (x := w))).add
      ((Complex.imCLM.hasFDerivAt (x := w)).fun_mul (Complex.imCLM.hasFDerivAt (x := w)))
        ).congr_of_eventuallyEq (Eventually.of_forall fun z => Complex.normSq_apply z)
      |>.congr_fderiv ?_
    ext x
    simp
    ring
  have h : HasFDerivAt translationCoefficient (Complex.ofRealCLM.comp
      (d • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w (hG.comp_hasFDerivAt w hn)
  have hc : translationCoefficient w = ((G (Complex.normSq w) : ℝ) : ℂ) := rfl
  rw [planeEquation, h.fderiv, hc, Complex.conj_ofReal, coupling]
  simp only [d]
  set g := G (Complex.normSq w)
  set u := Complex.normSq w
  have h1 : (1 + u : ℂ) ≠ 0 := by exact_mod_cast (show (1 + u : ℝ) ≠ 0 by positivity)
  apply Complex.ext <;>
    simp [-Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_mul] <;>
    field_simp <;> ring

/-- The normal part of the translation. -/
theorem translationField_eq {ι : Type*} {u : ι → Parametrisation Space3}
    (P : ∀ k, PlaneChart (u k)) :
    translationField form adaptedStructure u = PlaneChart.sectionOf P translationCoefficient := by
  funext k z
  by_cases hz : z ∈ (u k).punctures
  · rw [translationField, if_pos hz, PlaneChart.sectionOf_of_mem_punctures P _ hz]
  · obtain ⟨c, H⟩ := (P k).isPlaneCoordinate z hz
    rw [translationField, if_neg hz, H.normalPart_eq_planeVector,
      PlaneChart.sectionOf_of_mem P _ hz]
    set w := (P k).coord z
    congr 1
    have hS := size_pos w
    have hu := Complex.normSq_nonneg w
    have hsq : size w ^ 2 = 1 + Complex.normSq w := Real.sq_sqrt (by positivity)
    have key : 1 / size w / (normalScale w * normalSq w) =
        2 / size w * Real.exp (-(1 / (2 * (1 + Complex.normSq w)))) := by
      rw [normalScale, scaleProfile, normalSq, hsq, Real.exp_neg]
      field_simp
      ring
    apply Complex.ext
    · rw [coefficient, translationCoefficient, Complex.ofReal_re, ← key]
      simp [normalCoord₁]
    · simp [coefficient, translationCoefficient, -Complex.ofReal_mul]

/-- In the radial frame of the circle the frame of the plane is a negative real multiple. -/
theorem frameCoordinate_planeVector {w : ℂ} (hw : w ≠ 0) (ζ : ℂ) :
    frameCoordinate form adaptedStructure Hyperbolic.radialField (discMap w)
        (planeVector w ζ).2 =
      -((normalScale w / Real.sqrt 2 : ℝ) : ℂ) * ζ := by
  set p := discMap w
  have hS := size_pos w
  have hu : 0 < w.re ^ 2 + w.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.2 hw
  have hsq := sq_size w
  have hlin : ∀ (r : ℝ) (x y : Space3),
      frameCoord₁ p (r • x) = r * frameCoord₁ p x ∧ frameCoord₂ p (r • x) = r * frameCoord₂ p x ∧
        frameCoord₁ p (x + y) = frameCoord₁ p x + frameCoord₁ p y ∧
        frameCoord₂ p (x + y) = frameCoord₂ p x + frameCoord₂ p y := fun r x y => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [frameCoord₁, frameCoord₂, triple] <;> ring
  obtain ⟨n11, n12, n21, n22⟩ := frameCoord_normal w
  -- the vertical vector, turned, in the frame
  set e : Space3 := !₂[0, 0, 1]
  have he : frameCoord₁ p e = -w.im / size w ∧ frameCoord₂ p e = w.re / size w := by
    obtain ⟨k1, k2⟩ := frameCoord_discMap w e
    have hα : form (discMap w) (fun _ => e) = 1 / size w := by
      rw [form_discMap]
      simp [e]
    have h0 : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1 := by simp [e]
    rw [hα, h0.2.2] at k2
    rw [h0.1, h0.2.1, mul_zero, mul_zero, add_zero, mul_zero] at k1
    have l1 : w.re * frameCoord₁ p e + w.im * frameCoord₂ p e = 0 := by
      field_simp at k1
      linarith
    have l2 : -w.im * frameCoord₁ p e + w.re * frameCoord₂ p e =
        (w.re ^ 2 + w.im ^ 2) / size w := by
      field_simp at k2 ⊢
      linear_combination k2 + hsq
    rw [eq_div_iff hS.ne', eq_div_iff hS.ne']
    rw [eq_div_iff hS.ne'] at l2
    constructor
    · exact mul_left_cancel₀ hu.ne' (by linear_combination w.re * size w * l1 - w.im * l2)
    · exact mul_left_cancel₀ hu.ne' (by linear_combination w.im * size w * l1 + w.re * l2)
  set q := (Real.sqrt 2)⁻¹
  have ha : frameCoord₁ p (Hyperbolic.radialField p) = q * (-w.re / size w) ∧
      frameCoord₂ p (Hyperbolic.radialField p) = q * (-w.im / size w) := by
    obtain ⟨t1, t2⟩ := frameCoord_adaptedTurn p e
    rw [Hyperbolic.radialField, (hlin _ (adaptedTurn p e) 0).1, (hlin _ (adaptedTurn p e) 0).2.1,
      t1, t2, he.1, he.2]
    constructor <;> ring
  have hb : frameCoord₁ p (adaptedTurn p (Hyperbolic.radialField p)) = q * (w.im / size w) ∧
      frameCoord₂ p (adaptedTurn p (Hyperbolic.radialField p)) = q * (-w.re / size w) := by
    rw [(frameCoord_adaptedTurn p _).1, (frameCoord_adaptedTurn p _).2, ha.1, ha.2]
    constructor <;> ring
  have hv : frameCoord₁ p (planeVector w ζ).2 =
        normalScale w * (ζ.re * w.re - ζ.im * w.im) / (2 * size w) ∧
      frameCoord₂ p (planeVector w ζ).2 =
        normalScale w * (ζ.re * w.im + ζ.im * w.re) / (2 * size w) := by
    simp only [planeVector, Prod.smul_snd, Prod.snd_add]
    constructor <;>
      simp only [(hlin _ _ 0).1, (hlin _ _ 0).2.1, (hlin 0 _ _).2.2.1, (hlin 0 _ _).2.2.2, p, n11,
        n12, n21, n22] <;>
      ring
  have hq : q ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 two_pos)).ne'
  have hq2 : q ^ 2 = 1 / 2 := by simp [q]
  unfold frameCoordinate
  rw [show normalScale w / Real.sqrt 2 = normalScale w * q from div_eq_mul_inv _ _]
  apply Complex.ext
  all_goals
    show _ / Manifold.extDeriv (𝓡 3) form p
      ![Hyperbolic.radialField p, adaptedTurn p (Hyperbolic.radialField p)] = _
  · show -Manifold.extDeriv (𝓡 3) form p
      ![adaptedTurn p (Hyperbolic.radialField p), (planeVector w ζ).2] / _ = _
    rw [extDeriv_adaptedTurn, extDeriv_form_frame, hb.1, hb.2, hv.1, hv.2, ha.1, ha.2]
    simp [stretch_discMap, p, -Complex.ofReal_mul]
    field_simp
    grobner
  · show Manifold.extDeriv (𝓡 3) form p
      ![Hyperbolic.radialField p, (planeVector w ζ).2] / _ = _
    rw [extDeriv_adaptedTurn, extDeriv_form_frame, hv.1, hv.2, ha.1, ha.2]
    simp [stretch_discMap, p, -Complex.ofReal_mul]
    field_simp
    grobner

end FarFloer.Taubes.HyperboloidPlane

end
