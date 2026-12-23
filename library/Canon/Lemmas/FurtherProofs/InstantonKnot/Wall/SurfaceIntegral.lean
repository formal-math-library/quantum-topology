/-
The integral of the square of the form of a surface near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PointIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceGauge

/-!
# The square of the form of a surface near the wall

Near the wall the connections modulo gauge are a bundle of spheres over a torus.  The integral of
the square of the form of a surface over such a family is determined by the degree of the line
bundle over the surface.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.setIntegral_wedge_surfaceForm`: the integral.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One-forms on the parameters under smooth changes of the parameters. -/
theorem parameterForm_comp {M : Type*} {n : ℕ} {P Q : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {φ : Q → P} {q : Q}
    (form : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ])
    (hB : ∀ x, DifferentiableAt ℝ (fun p => B p x) (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    QuaternionBundle.parameterForm form (fun q => B (φ q)) q =
      (QuaternionBundle.parameterForm form B (φ q)).comp (fderiv ℝ φ q) := by
  have h : variation (fun q => B (φ q)) q = variation B (φ q) ∘ₗ (fderiv ℝ φ q : Q →ₗ[ℝ] P) :=
    LinearMap.ext fun w => funext fun x => congrArg
      (fun l : Q →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] => l w)
        ((hB x).hasFDerivAt.comp q hφ.hasFDerivAt).fderiv
  refine ContinuousLinearMap.ext fun w => ?_
  show form _ (variation (fun q => B (φ q)) q w) = _
  rw [h]
  rfl

namespace LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {L : LineBundle T} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  [I.Boundaryless] [T2Space M] [T.HasGreen] [SigmaCompactSpace M]

/-- **The integral of the square of the form of a surface** over the connections near the wall. -/
theorem setIntegral_wedge_surfaceForm (hβ : IsClosedBivector T β) (hL : L.surfaceDegree β ≠ 0)
    {B B' : EuclideanSpace ℝ (Fin 4) → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hB : L.toQuaternionBundle.forms.IsSmoothFamily univ B)
    (hBi : ∀ p, B p ∈ L.toQuaternionBundle.irreducibles)
    (hB' : L.toQuaternionBundle.forms.IsSmoothFamily univ B')
    (hBi' : ∀ p, B' p ∈ L.toQuaternionBundle.irreducibles) {v : Fin 2 → M → ℂ}
    (hv : ∀ k, L.toQuaternionBundle.IsSmooth fun x => (v k x : ℍ[ℝ])) (hv1 : ∀ k x, ‖v k x‖ = 1)
    (hvβ : ∀ k x j, ∑ i, β x i j •
      L.toQuaternionBundle.deriv i (fun x => (v k x : ℍ[ℝ])) x = 0)
    (h0 : ∀ p, B (p + EuclideanSpace.single 0 2) = L.toQuaternionBundle.gaugeTransform
      (fun x => ((v 0 x * Circle.exp (-(2 * π * p 1)) : ℂ) : ℍ[ℝ])) (B p))
    (h1 : ∀ p, B (p + EuclideanSpace.single 1 2) = L.toQuaternionBundle.gaugeTransform
      (fun x => (v 1 x : ℍ[ℝ])) (B p))
    (h2 : ∀ p, planePart p ≠ 0 → ∃ (U : Set (EuclideanSpace ℝ (Fin 4)))
      (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U,
        g q ^ 2 * planePart q = ‖planePart q‖ ∧ B q = L.toQuaternionBundle.gaugeTransform
          (fun _ => (g q : ℍ[ℝ])) (B' (planeInversion q))) :
    IntegrableOn (fun p => ((L.toQuaternionBundle.surfaceForm β).wedge
      (L.toQuaternionBundle.surfaceForm β)).pullback B p fun i => EuclideanSpace.single i 1)
        {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} ∧
    ∫ p in {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2}, ((L.toQuaternionBundle.surfaceForm β).wedge
      (L.toQuaternionBundle.surfaceForm β)).pullback B p (fun i => EuclideanSpace.single i 1) =
        8 * (π * L.surfaceDegree β) ^ 2 := by
  have hU := isOpen_univ (X := EuclideanSpace ℝ (Fin 4))
  have hM : MapsTo B univ L.toQuaternionBundle.irreducibles := fun p _ => hBi p
  have hM' : MapsTo B' univ L.toQuaternionBundle.irreducibles := fun p _ => hBi' p
  set form := L.toQuaternionBundle.surfaceConnection β (L.surfaceDegree β)⁻¹ with hform
  have hd (p x) : DifferentiableAt ℝ (fun p => B p x) p :=
    ((hB.contDiffOn x).contDiffAt (hU.mem_nhds (mem_univ p))).differentiableAt (by simp)
  have hshift (e : EuclideanSpace ℝ (Fin 4)) :
      QuaternionBundle.parameterForm form (fun q => B (q + e)) =
        fun q => QuaternionBundle.parameterForm form B (q + e) := funext fun q => by
    rw [parameterForm_comp form (φ := fun q => q + e) (hd _) (by fun_prop), fderiv_add_const,
      fderiv_fun_id, ContinuousLinearMap.comp_id]
  have hθ : ContDiff ℝ ∞ (QuaternionBundle.parameterForm form B) := contDiffOn_univ.1
    (QuaternionBundle.contDiffOn_surfaceConnection hβ hU hB hM)
  have hθ' : ContDiff ℝ ∞ (QuaternionBundle.parameterForm form B') := contDiffOn_univ.1
    (QuaternionBundle.contDiffOn_surfaceConnection hβ hU hB' hM')
  have h0' (p) : IsGaugeAt (fun q => ((Circle.exp ((0 : Fin 2 → ℝ) 0 - 2 * π * q 1) : ℂ) : ℍ[ℝ]))
      (QuaternionBundle.parameterForm form B)
      (fun q => QuaternionBundle.parameterForm form B (q + EuclideanSpace.single 0 2)) p := by
    have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) =>
        (Circle.exp ((0 : Fin 2 → ℝ) 0 - 2 * π * q 1) : ℂ) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff))).mul contDiff_const).cexp
    rw [← hshift]
    exact isGaugeAt_surfaceConnection (B' := fun q => B (q + EuclideanSpace.single 0 2)) hβ hL hU hB
      hM (hv 0) (hv1 0) (hvβ 0) hg.contDiffOn (fun _ _ => Circle.norm_coe _)
        (fun q _ => by simp only [h0, Pi.zero_apply, zero_sub]) (mem_univ p)
  have h1' (p) : IsGaugeAt (fun q => ((Circle.exp ((0 : Fin 2 → ℝ) 1) : ℂ) : ℍ[ℝ]))
      (QuaternionBundle.parameterForm form B)
      (fun q => QuaternionBundle.parameterForm form B (q + EuclideanSpace.single 1 2)) p := by
    rw [← hshift]
    exact isGaugeAt_surfaceConnection (g := fun _ => (Circle.exp ((0 : Fin 2 → ℝ) 1) : ℂ)) hβ hL hU
      hB hM (hv 1) (hv1 1) (hvβ 1) contDiffOn_const (fun _ _ => Circle.norm_coe _)
        (fun q _ => by simp [h1]) (mem_univ p)
  obtain ⟨hi, he⟩ := setIntegral_pointForm hθ hθ' 0 h0' h1' fun p hp => by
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
    refine (isGaugeAt_surfaceConnection (B' := B) (v := 1) hβ hL hV hB'' (fun q _ => hBi' _)
      (isSmooth_ofComplex 1) (fun _ => by simp) (fun x j => Finset.sum_eq_zero fun i _ =>
        (congrArg _ (deriv_ofComplex i 1 x)).trans (smul_zero _)) (hg.mono inter_subset_left) hg1
          (fun q hq => ?_) ⟨hpU, hp⟩).congr_left
            (Filter.eventually_of_mem (hV.mem_nhds ⟨hpU, hp⟩) fun q hq => ?_)
    · rw [(h q hq.1).2]
      exact congrArg (L.toQuaternionBundle.gaugeTransform · _) (funext fun x => by simp)
    · exact parameterForm_comp form (fun x => ((hB'.contDiffOn x).contDiffAt
        (hU.mem_nhds (mem_univ _))).differentiableAt (by simp))
          ((contDiffAt_planeInversion hq.2).differentiableAt (by simp))
  have h3 (p : EuclideanSpace ℝ (Fin 4)) : ((L.toQuaternionBundle.surfaceForm β).wedge
      (L.toQuaternionBundle.surfaceForm β)).pullback B p (fun i => EuclideanSpace.single i 1) =
        2 * L.surfaceDegree β ^ 2 * pointForm (QuaternionBundle.parameterForm form B) p
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
            (EuclideanSpace.single 3 1) := by
    have h := QuaternionBundle.pullback_wedge_surfaceForm (c := (L.surfaceDegree β)⁻¹) hβ hU hB hM
      (mem_univ p) fun i => EuclideanSpace.single i 1
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 hL)] at h
    rw [h]
    ring
  simp only [h3]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  ring

end LineBundle

end FurtherProofs.InstantonKnot
