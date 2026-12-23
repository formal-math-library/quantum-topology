/-
Coordinates in the tube of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.GlueMap
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SolidCharts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Meridian coordinates in the tube of a knot

In the tube of a knot without the knot a point is given by its direction `p` in the disc and by a
complex number `ξ ≠ 0`, whose direction is that along the knot and whose norm is the inverse of the
radius in the disc.

## Main definitions and results

* `SingularDetection.meridianPoint`: the point with these coordinates.
* `SingularDetection.isSolidChart_tubePoint`, `SingularDetection.isSolidChart_meridianPoint`: the
  coordinates of the tube and these coordinates preserve orientation.
-/

open Manifold3 GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The angle and the place in the disc of the point over `(s, ζ)`. -/
def polar (q : ℝ × ℂ) : ℝ × ℂ := (q.2.im, Complex.exp (q.1 * Complex.I - q.2.re))

/-- The coordinates are smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 : ℂ) * Complex.I - q.2.re :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).sub
      (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd))
  exact (Complex.imCLM.contDiff.comp contDiff_snd).prodMk (Complex.contDiff_exp.comp h1)

/-- The derivative of the coordinates. -/
theorem fderiv_polar_apply (q v : ℝ × ℂ) : fderiv ℝ polar q v =
    (v.2.im, Complex.exp (q.1 * Complex.I - q.2.re) * (v.1 * Complex.I - v.2.re)) := by
  have h0 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 : ℂ) * Complex.I - q.2.re)
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I) -
        Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I).hasFDerivAt.sub
      (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt
  have h1 : HasFDerivAt polar _ q :=
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt).prodMk h0.cexp
  rw [h1.fderiv]
  simp

/-- The coordinates preserve orientation. -/
theorem preserves_polar : solidOrientation.Preserves solidOrientation polar := fun q => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  show 0 < LinearMap.det (fderiv ℝ polar q : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, ContinuousLinearMap.coe_coe, fderiv_polar_apply,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, realComplexBasis_repr_zero,
    realComplexBasis_repr_one, realComplexBasis_repr_two]
  set w := Complex.exp (q.1 * Complex.I - q.2.re)
  have hw : 0 < Complex.normSq w := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
  rw [Complex.normSq_apply] at hw
  simp
  exact sub_lt_iff_lt_add.1 (sub_lt_iff_lt_add'.2 hw)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The point of the tube over the direction `p` in the disc with meridian coordinate `ξ`. -/
def meridianPoint (p : Circle) (ξ : ℂ) : M := tubePoint T ξ ((‖ξ‖⁻¹ : ℝ) * (p : ℂ))

/-- A point of the tube off the knot in these coordinates. -/
theorem apply_eq_meridianPoint (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T 0 (t, w) = meridianPoint T (phase w) ((‖w‖⁻¹ : ℝ) * (Circle.exp t : ℂ)) := by
  have h1 : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
  rw [meridianPoint, tubePoint_exp T h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h1.le, inv_inv, coe_phase hw,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]

/-- Distinct coordinates give distinct points. -/
theorem meridianPoint_injective {p q : Circle} {ξ η : ℂ} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (h : meridianPoint T p ξ = meridianPoint T q η) : p = q ∧ ξ = η := by
  obtain ⟨-, h1, k, h2⟩ := T.apply_eq_iff.1 h
  have h3 : ‖ξ‖ = ‖η‖ := by simpa [Circle.norm_coe] using congrArg norm h1
  refine ⟨Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero
    (norm_ne_zero_iff.2 hξ))) (h1.trans (by rw [h3]))), ?_⟩
  have h4 : phase ξ = phase η := Circle.exp_eq_exp.2 ⟨k, le_antisymm (sub_le_iff_le_add'.1 h2.le)
      (le_sub_iff_add_le'.1 h2.ge)⟩
  have h5 := congrArg (fun z : Circle => (‖ξ‖ : ℂ) * z) h4
  simp only [coe_phase hξ, coe_phase hη] at h5
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)), h3,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hη))] at h5

/-- The meridian coordinate as an exponential. -/
theorem meridianPoint_exp (q : ℝ × ℂ) :
    meridianPoint T (Circle.exp q.1) (Complex.exp q.2) = T 0 (polar q) := by
  have h1 : Complex.exp q.2 = (Real.exp q.2.re : ℂ) * Circle.exp q.2.im := by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h2 : ((‖Complex.exp q.2‖⁻¹ : ℝ) : ℂ) * Circle.exp q.1 =
      Complex.exp (q.1 * Complex.I - q.2.re) := by
    rw [Complex.norm_exp, ← Real.exp_neg, Complex.ofReal_exp, Circle.coe_exp, ← Complex.exp_add,
      Complex.ofReal_neg, neg_add_eq_sub]
  rw [meridianPoint, h2, h1, tubePoint_exp T (Real.exp_pos _)]
  rfl

variable [IsManifold (𝓡 3) ∞ M] {T} {o : Manifold.Orientation (𝓡 3) M}

/-- The coordinates of the tube preserve orientation. -/
theorem isSolidChart_tubePoint (hT : T.PreservesOrientation o) :
    IsSolidChart o (fun a w => tubePoint T (a : ℂ) w) Set.univ := fun s z _ => by
  have h : (fun q : ℝ × ℂ => tubePoint T (Circle.exp q.1 : ℂ) q.2) = T 0 := funext fun q => by
    rw [← one_mul (Circle.exp q.1 : ℂ), ← Complex.ofReal_one, tubePoint_exp T one_pos]
  exact h ▸ ⟨(T.contMDiff_self 0).contMDiffAt, hT 0 _⟩

/-- **The meridian coordinates preserve orientation.** -/
theorem isSolidChart_meridianPoint (hT : T.PreservesOrientation o) :
    IsSolidChart o (meridianPoint T) {0}ᶜ := fun s ξ (hξ : ξ ≠ 0) => by
  have h0 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q : ℝ × ℂ => meridianPoint T (Circle.exp q.1) q.2) (s, ξ) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.2,
        ((‖q.2‖⁻¹ : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I))) (s, ξ) :=
      contDiffAt_snd.prodMk (ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (s, ξ)
        ((contDiffAt_snd.norm ℝ hξ).inv (norm_ne_zero_iff.2 hξ))) (Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffAt)
    exact ContMDiffAt.comp (g := fun a : ℂ × ℂ => tubePoint T a.1 a.2) (s, ξ)
      (contMDiffAt_tubePoint T hξ _) h1.contMDiffAt
  refine ⟨h0, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, Complex.exp z = ξ := ⟨_, Complex.exp_log hξ⟩
  have h2 : solidOrientation.PreservesAt o ((fun q : ℝ × ℂ =>
      meridianPoint T (Circle.exp q.1) q.2) ∘ Prod.map id Complex.exp) (s, z) := by
    rw [show (fun q : ℝ × ℂ => meridianPoint T (Circle.exp q.1) q.2) ∘ Prod.map id Complex.exp =
      T 0 ∘ polar from funext (meridianPoint_exp T)]
    exact (hT 0 _).comp (preserves_polar _) ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      (contDiff_polar.contMDiff.mdifferentiableAt (by simp))
  have h3 : Prod.map id Complex.exp (s, z) = (s, ξ) := Prod.ext rfl hz
  rw [← h3] at h0 ⊢
  exact (preserves_prodMap_exp (s, z)).of_comp_right h2 (h0.mdifferentiableAt (by simp))
    (contDiff_prodMap_exp.contMDiff.mdifferentiableAt (by simp))

end FurtherProofs.SingularDetection
