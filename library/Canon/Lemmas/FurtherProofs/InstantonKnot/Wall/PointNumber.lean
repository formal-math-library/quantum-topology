/-
The integral of the four-form of a point near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceIntegral

/-!
# The four-form of a point near the wall

Near the wall the connections modulo gauge are a bundle of spheres over a torus.  The integral of
the four-form of a point over such a family does not depend on the family.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.setIntegral_fourForm`: the integral.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {L : LineBundle T} [FiniteDimensional ℝ E]
  [I.Boundaryless] [T2Space M]

/-- **The integral of the four-form of a point** over the connections near the wall. -/
theorem setIntegral_fourForm {x : M} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
    (θ : L.toQuaternionBundle.PointConnection 𝒟 x)
    {B B' : EuclideanSpace ℝ (Fin 4) → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hB : L.toQuaternionBundle.forms.IsSmoothFamily univ B)
    (hB0 : ∀ p, L.toQuaternionBundle.IsConnection (B p)) (hBi : ∀ p, B p ∈ 𝒟)
    (hB' : L.toQuaternionBundle.forms.IsSmoothFamily univ B')
    (hB0' : ∀ p, L.toQuaternionBundle.IsConnection (B' p)) (hBi' : ∀ p, B' p ∈ 𝒟)
    {v : Fin 2 → M → ℂ} (hv : ∀ k, L.toQuaternionBundle.IsSmooth fun x => (v k x : ℍ[ℝ]))
    (hv1 : ∀ k x, ‖v k x‖ = 1)
    (h0 : ∀ p, B (p + EuclideanSpace.single 0 2) = L.toQuaternionBundle.gaugeTransform
      (fun x => ((v 0 x * Circle.exp (-(2 * π * p 1)) : ℂ) : ℍ[ℝ])) (B p))
    (h1 : ∀ p, B (p + EuclideanSpace.single 1 2) = L.toQuaternionBundle.gaugeTransform
      (fun x => (v 1 x : ℍ[ℝ])) (B p))
    (h2 : ∀ p, planePart p ≠ 0 → ∃ (U : Set (EuclideanSpace ℝ (Fin 4)))
      (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U,
        g q ^ 2 * planePart q = ‖planePart q‖ ∧ B q = L.toQuaternionBundle.gaugeTransform
          (fun _ => (g q : ℍ[ℝ])) (B' (planeInversion q))) :
    IntegrableOn (fun p => θ.fourForm.pullback B p fun i => EuclideanSpace.single i 1)
      {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} ∧
    ∫ p in {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2},
      θ.fourForm.pullback B p (fun i => EuclideanSpace.single i 1) = 4 * π ^ 2 := by
  have hU := isOpen_univ (X := EuclideanSpace ℝ (Fin 4))
  have hd (p x) : DifferentiableAt ℝ (fun p => B p x) p :=
    ((hB.contDiffOn x).contDiffAt (hU.mem_nhds (mem_univ p))).differentiableAt (by simp)
  have hshift (e : EuclideanSpace ℝ (Fin 4)) :
      QuaternionBundle.parameterForm θ.form (fun q => B (q + e)) =
        fun q => QuaternionBundle.parameterForm θ.form B (q + e) := funext fun q => by
    rw [parameterForm_comp θ.form (φ := fun q => q + e) (hd _) (by fun_prop), fderiv_add_const,
      fderiv_fun_id, ContinuousLinearMap.comp_id]
  -- the gauge transformations of the periods
  have hgauge {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
      {C C' : EuclideanSpace ℝ (Fin 4) → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (hC : L.toQuaternionBundle.forms.IsSmoothFamily U C)
      (hC0 : ∀ p ∈ U, L.toQuaternionBundle.IsConnection (C p)) (hC1 : MapsTo C U 𝒟)
      (hC2 : MapsTo C' U 𝒟) {w : M → ℂ} (hw : L.toQuaternionBundle.IsSmooth fun x => (w x : ℍ[ℝ]))
      (hw1 : ∀ x, ‖w x‖ = 1) {g : EuclideanSpace ℝ (Fin 4) → ℂ} (hg : ContDiffOn ℝ ∞ g U)
      (hg1 : ∀ q ∈ U, ‖g q‖ = 1) (h : ∀ q ∈ U, C' q = L.toQuaternionBundle.gaugeTransform
        (fun x => ((w x * g q : ℂ) : ℍ[ℝ])) (C q)) {p} (hp : p ∈ U) :
      IsGaugeAt (fun q => ((w x * g q : ℂ) : ℍ[ℝ])) (QuaternionBundle.parameterForm θ.form C)
        (QuaternionBundle.parameterForm θ.form C') p := by
    have hu : L.toQuaternionBundle.IsSmoothFamily U fun q x => ((w x * g q : ℂ) : ℍ[ℝ]) :=
      (L.toQuaternionBundle.isParallelPairing_mul.isSmoothFamily hw.isSmoothFamily
        (isSmoothFamily_ofComplex hg)).congr fun q _ x => Quaternion.coeComplex_mul _ _
    refine θ.isGaugeAt hU hC hC0 hu (fun q hq => ⟨hu.isSmooth hq, fun x => ?_⟩) hC1 hC2 h hp
    rw [norm_coeComplex, norm_mul, hw1, hg1 q hq, one_mul]
  have harg (k : Fin 2) : v k x = Circle.exp (v k x).arg := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (v k x), hv1]
    simp
  have h0' (p) : IsGaugeAt (fun q => ((Circle.exp ((v 0 x).arg - 2 * π * q 1) : ℂ) : ℍ[ℝ]))
      (QuaternionBundle.parameterForm θ.form B)
      (fun q => QuaternionBundle.parameterForm θ.form B (q + EuclideanSpace.single 0 2)) p := by
    have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) =>
        (Circle.exp (-(2 * π * q 1)) : ℂ) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).neg).mul contDiff_const).cexp
    have h3 := hgauge hU hB (fun p _ => hB0 p) (fun p _ => hBi p)
      (C' := fun q => B (q + EuclideanSpace.single 0 2)) (fun p _ => hBi _) (hv 0) (hv1 0)
        hg.contDiffOn (fun _ _ => Circle.norm_coe _) (fun q _ => h0 q) (mem_univ p)
    rw [hshift] at h3
    convert h3 using 3 with q
    rw [sub_eq_add_neg, Circle.exp_add, Circle.coe_mul, ← harg]
  have h1' (p) : IsGaugeAt (fun _ => ((Circle.exp (v 1 x).arg : ℂ) : ℍ[ℝ]))
      (QuaternionBundle.parameterForm θ.form B)
      (fun q => QuaternionBundle.parameterForm θ.form B (q + EuclideanSpace.single 1 2)) p := by
    have h3 := hgauge hU hB (fun p _ => hB0 p) (fun p _ => hBi p)
      (C' := fun q => B (q + EuclideanSpace.single 1 2)) (fun p _ => hBi _) (hv 1) (hv1 1)
        (contDiffOn_const (c := 1)) (fun _ _ => by simp) (fun q _ => by simp only [h1, mul_one])
          (mem_univ p)
    rw [hshift] at h3
    simpa only [mul_one, ← harg] using h3
  have h3 := setIntegral_pointForm (contDiffOn_univ.1 (θ.contDiffOn hU hB fun p _ => hBi p))
    (contDiffOn_univ.1 (θ.contDiffOn hU hB' fun p _ => hBi' p)) (fun k => (v k x).arg) h0' h1'
      fun p hp => by
    obtain ⟨U, g, hU', hpU, hg, h⟩ := h2 p hp
    refine ⟨g, Filter.eventually_of_mem (hU'.mem_nhds hpU) fun q hq => (h q hq).1, ?_⟩
    have hV : IsOpen (U ∩ {q | planePart q ≠ 0}) :=
      hU'.inter (isOpen_ne_fun contDiff_planePart.continuous continuous_const)
    have hB'' : L.toQuaternionBundle.forms.IsSmoothFamily (U ∩ {q | planePart q ≠ 0})
        fun q => B' (planeInversion q) := hB'.comp_param (fun q hq =>
      (contDiffAt_planeInversion hq.2).contDiffWithinAt) (mapsTo_univ _ _)
    have hg1 (q) (hq : q ∈ U ∩ {q | planePart q ≠ 0}) : ‖g q‖ = 1 := by
      have h4 := congrArg norm (h q hq.1).1
      rw [norm_mul, norm_pow, Complex.norm_real, norm_norm] at h4
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
        (mul_right_cancel₀ (norm_ne_zero_iff.2 hq.2) (h4.trans (one_mul _).symm))
    have h4 := hgauge hV hB'' (fun q _ => hB0' _) (fun q _ => hBi' _) (C' := B) (fun q _ => hBi q)
      (w := 1) (isSmooth_ofComplex 1) (fun _ => by simp) (hg.mono inter_subset_left) hg1
        (fun q hq => by simp only [Pi.one_apply, one_mul, (h q hq.1).2]) ⟨hpU, hp⟩
    simp only [Pi.one_apply, one_mul] at h4
    refine h4.congr_left (Filter.eventually_of_mem (hV.mem_nhds ⟨hpU, hp⟩) fun q hq => ?_)
    exact parameterForm_comp θ.form (fun x => ((hB'.contDiffOn x).contDiffAt
      (hU.mem_nhds (mem_univ _))).differentiableAt (by simp))
        ((contDiffAt_planeInversion hq.2).differentiableAt (by simp))
  simpa only [θ.pullback_fourForm hU hB (fun p _ => hBi p) (mem_univ _)] using h3

end FurtherProofs.InstantonKnot.LineBundle
