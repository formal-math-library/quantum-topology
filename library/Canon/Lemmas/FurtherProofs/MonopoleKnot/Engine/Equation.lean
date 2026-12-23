/-
The Seiberg-Witten equations on Riemannian four-manifolds in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# The Seiberg-Witten equations

A pair of a real one-form and a positive spinor solves the Seiberg-Witten equations if the self-dual
part of the curvature of the connection given by the form and the square of the spinor add up to
zero, and if the spinor is harmonic.  Maps to the unit circle act on the solutions.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.lineCurvature`: the curvature of the chosen connection
  on the determinant line, divided by `2i`.
* `FurtherProofs.MonopoleKnot.SpincBundle.curvature`: the same for the connection given by a form.
* `FurtherProofs.MonopoleKnot.spinorSquare`: the square of a spinor, a self-dual form.
* `FurtherProofs.MonopoleKnot.SpincBundle.equation`: the left side of the equations.
* `FurtherProofs.MonopoleKnot.gauge`: the transform of a pair.

## Main results

* `FurtherProofs.MonopoleKnot.extDeriv_gaugeForm`: the form `g⁻¹ dg` is closed.
* `FurtherProofs.MonopoleKnot.SpincBundle.equation_gauge`: gauge invariance.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The pairs of a one-form and a positive spinor at a point in a frame, and the pairs of a real
number with a self-dual form and a negative spinor. -/
abbrev PairSpace : Type := WithLp 2 ((PiLp 2 fun _ : Fin 4 => ℝ) × ℍ[ℝ])

/-- A shortcut, which keeps terms small. -/
instance : @FiniteDimensional ℝ PairSpace _ NormedAddCommGroup.toAddCommGroup
    InnerProductSpace.toNormedSpace.toModule := inferInstance

/-- A shortcut, which keeps terms small. -/
instance : @IsBoundedSMul ℝ PairSpace _ SeminormedAddCommGroup.toPseudoMetricSpace _ _
    InnerProductSpace.toNormedSpace.toModule.toDistribMulAction.toMulAction.toSMul :=
  NormedSpace.toIsBoundedSMul

/-- The square `φ i φ* / 2` of a spinor, a self-dual form. -/
def spinorSquare (p : ℍ[ℝ]) : Fin 3 → ℝ :=
  let q := p * (Complex.I : ℍ[ℝ]) * star p
  ![q.imI / 2, q.imJ / 2, q.imK / 2]

theorem spinorSquare_phase {z : ℂ} (hz : ‖z‖ = 1) (p : ℍ[ℝ]) :
    spinorSquare (phase z p) = spinorSquare p := by
  have h1 : (z : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) * star (z : ℍ[ℝ]) = (Complex.I : ℍ[ℝ]) := by
    have h : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    ext <;> simp <;> linarith
  have h2 : phase z p * (Complex.I : ℍ[ℝ]) * star (phase z p) =
      p * (Complex.I : ℍ[ℝ]) * star p := by
    rw [phase_apply, star_mul, ← mul_assoc, mul_assoc p, mul_assoc p, h1]
  simp only [spinorSquare, h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

omit [CompleteSpace E] in
/-- The curvature of the trivial bundle is zero. -/
theorem curvatureMap_trivial (i j : Fin 4) (x : M) :
    (MetricBundle.trivial T ℝ).curvatureMap i j x = 0 := by
  have h (k : T.Index) (i : Fin 4) : (MetricBundle.trivial T ℝ).gaugeForm k i = fun _ => 0 := by
    funext y
    ext
    simp [MetricBundle.gaugeForm_apply]
  have h1 (k : T.Index) (i j : Fin 4) : (MetricBundle.trivial T ℝ).gaugeCurvature k i j x = 0 := by
    simp [MetricBundle.gaugeCurvature, h, frameDeriv_fun_const, Ring.lie_def]
  ext
  simp [MetricBundle.curvatureMap, h1]

private theorem extDeriv_congr {a b : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : M} (h : a =ᶠ[𝓝 x] b)
    (i j : Fin 4) : (MetricBundle.trivial T ℝ).extDeriv a i j x =
      (MetricBundle.trivial T ℝ).extDeriv b i j x := by
  have h1 (i : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i a x =
      (MetricBundle.trivial T ℝ).forms.deriv i b x := by
    have h2 : (MetricBundle.trivial T ℝ).forms.read (T.index x) a =ᶠ[𝓝 x]
        (MetricBundle.trivial T ℝ).forms.read (T.index x) b := by
      filter_upwards [h] with y hy
      rw [MetricBundle.read, hy, MetricBundle.read]
    rw [MetricBundle.deriv, MetricBundle.deriv, frameDeriv, frameDeriv, h2.mfderiv_eq,
      h2.self_of_nhds]
  rw [MetricBundle.extDeriv, MetricBundle.extDeriv, h1, h1]

/-- **The form `g⁻¹ dg` is closed.** -/
theorem extDeriv_gaugeForm [FiniteDimensional ℝ E] [BoundarylessManifold I M] {g : M → ℂ} {x : M}
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (h0 : g x ≠ 0) (i j : Fin 4) :
    (MetricBundle.trivial T ℝ).extDeriv (gaugeForm T g) i j x = 0 := by
  set θ : M → ℝ := fun y => (Complex.log (g y / g x)).im with hθ
  have h1 : ∀ᶠ y in 𝓝 x, g y / g x ∈ Complex.slitPlane := by
    have h : ContinuousAt (fun y => g y / g x) x := hg.continuousAt.div_const _
    refine h.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have hc : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) 1 g y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hg.of_le (by simp))
  have h2 : gaugeForm T g =ᶠ[𝓝 x] (MetricBundle.trivial T ℝ).gradient θ := by
    filter_upwards [h1, hc] with y hy hgy
    have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) g y := hgy.mdifferentiableAt (by simp)
    ext i
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    have h3 : HasFDerivAt (𝕜 := ℝ) (fun w => (Complex.log (w / g x)).im)
        (Complex.imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (g y)⁻¹)) (g y) := by
      have h4 : HasDerivAt (fun w => Complex.log (w / g x)) (g y)⁻¹ (g y) := by
        have h := ((hasDerivAt_id (g y)).div_const (g x)).clog hy
        rwa [id, div_div_div_cancel_right₀ h0, one_div] at h
      refine (Complex.imCLM.hasFDerivAt.comp (g y)
        (h4.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
      ext w
      simp [mul_comm]
    have h6 := h3.hasMFDerivAt.comp y hd.hasMFDerivAt
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.frame i y)) h6.mfderiv).symm
  have h3 : (MetricBundle.trivial T ℝ).IsSmoothAt θ x := by
    have h4 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.log (w / g x)) (g x) :=
      ContDiffAt.comp (g x) (g := Complex.log) (f := fun w : ℂ => w / g x)
        (Complex.contDiffAt_log h1.self_of_nhds) (contDiffAt_id.div_const (g x))
    have h5 := Complex.imCLM.contDiff.contDiffAt.comp (g x) (h4.restrict_scalars ℝ)
    exact h5.contMDiffAt.comp x hg
  rw [extDeriv_congr h2, MetricBundle.extDeriv_gradient h3, curvatureMap_trivial]
  rfl

/-- The form `g⁻¹ dg` of a smooth map is smooth. -/
theorem isSmooth_gaugeForm [FiniteDimensional ℝ E] {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ x, ‖g x‖ = 1) : (MetricBundle.trivial T ℝ).forms.IsSmooth (gaugeForm T g) := by
  have h2 := MetricBundle.isSmooth_forms_iff.1
    (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial (T := T).2 hg))
  refine MetricBundle.isSmooth_forms_iff.2 fun k i => ?_
  have h3 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ((starRingEnd ℂ) (g x) * ∑ j, T.turn k x i j •
      frameDeriv T.frame j g x).im) (T.source k) := by
    have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((starRingEnd ℂ) p.1 * p.2).im :=
      Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
    refine h4.contMDiff.comp_contMDiffOn (hg.contMDiffOn.prodMk_space ((h2 k i).congr fun x hx =>
      Finset.sum_congr rfl fun j _ => ?_))
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    rfl
  refine h3.congr fun x hx => ?_
  have h5 : (g x)⁻¹ = (starRingEnd ℂ) (g x) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
    simp
  simp only [gaugeForm, h5, Finset.mul_sum, mul_smul_comm]
  simp

/-- The transform of a pair under a map to the unit circle. -/
def gauge (T : MetricFrame I M 4) (g : M → ℂ) (u : M → PairSpace) (x : M) : PairSpace :=
  WithLp.toLp 2 ((u x).fst - gaugeForm T g x, phase (g x) (u x).snd)

namespace SpincBundle

variable (S : SpincBundle T)

/-- The curvature of the chosen connection on the determinant line, divided by `2i`: the part of the
curvature on spinors which is not that of the metric. -/
def lineCurvature (i j : Fin 4) (x : M) : ℝ :=
  -LinearMap.trace ℝ ℍ[ℝ] ((S.plus.curvatureMap i j x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4

/-- The curvature of the connection on the determinant line given by the form `a`, divided by
`2i`. -/
def curvature (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (i j : Fin 4) (x : M) : ℝ :=
  S.lineCurvature i j x + (MetricBundle.trivial T ℝ).extDeriv a i j x

/-- The left side of the Seiberg-Witten equations. -/
def equation (u : M → PairSpace) (x : M) : PairSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0 fun i =>
      PropertyP.selfDual (fun j k => S.curvature (fun y => (u y).fst) j k x) i +
        spinorSquare (u x).snd i),
    S.dirac (fun y => (u y).fst) (fun y => (u y).snd) x)

variable {S} {g : M → ℂ} {u : M → PairSpace} {x : M}

/-- **Gauge invariance of the Seiberg-Witten equations.** -/
theorem equation_gauge [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : ((MetricBundle.trivial T ℝ).forms.prod S.plus).IsDiffAt u x) :
    S.equation (gauge T g u) x =
      WithLp.toLp 2 ((S.equation u x).fst, phase (g x) (S.equation u x).snd) := by
  obtain ⟨ha, hφ⟩ := MetricBundle.isDiffAt_prod.1 hu
  have hd := S.dirac_phase (a := fun y => (u y).fst) (hg.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall h1) hφ
  have hc (i j : Fin 4) : S.curvature (fun y => (gauge T g u y).fst) i j x =
      S.curvature (fun y => (u y).fst) i j x := by
    have h2 (i : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i
        (fun y => (gauge T g u y).fst) x = (MetricBundle.trivial T ℝ).forms.deriv i
          (fun y => (u y).fst) x - (MetricBundle.trivial T ℝ).forms.deriv i (gaugeForm T g) x :=
      MetricBundle.deriv_sub ha ((isSmooth_gaugeForm hg h1).isDiffAt x)
    have h3 := extDeriv_gaugeForm (T := T) (hg x) (norm_ne_zero_iff.1 (by rw [h1]; simp)) i j
    rw [MetricBundle.extDeriv] at h3
    rw [curvature, curvature, MetricBundle.extDeriv, MetricBundle.extDeriv, h2, h2, PiLp.sub_apply,
      PiLp.sub_apply, sub_sub_sub_comm, h3, sub_zero]
  have hs : spinorSquare (gauge T g u x).snd = spinorSquare (u x).snd :=
    spinorSquare_phase (h1 x) _
  rw [equation, hs]
  simp only [hc]
  exact congrArg (fun p => WithLp.toLp 2 (_, p)) hd

end SpincBundle

end FurtherProofs.MonopoleKnot
