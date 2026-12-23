/-
The closed one-forms with integral periods, in the components of a frame.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.PeriodExact

/-!
# Closed one-forms with integral periods in the components of a frame

Let `F` be a smooth function of modulus one on a manifold with a smooth frame `e`.  The closed
one-form `Manifold.angularForm I F`, which is `(1 / 2π) Im (conj F dF)`, has the components
`η l = (1 / 2π) Im (conj F (e l F))` in the frame.

* `Manifold.contMDiff_angularForm_frame`: the components of the angular form are smooth.
* `Manifold.exists_isOpen_angularForm_eq_frameDeriv`: near every point the angular form is the
  differential of a real function `g`, a branch of `arg F / 2π`.
* `Manifold.frameCurl_angularForm`: the angular form is closed, in the components of the frame.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Frame

variable {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components in a frame of the angular form `(1 / 2π) Im (conj F dF)`. -/
theorem angularForm_apply_frame (F : M → ℂ) (l : Fin 3) (x : M) :
    angularForm I F x (fun _ => e l x) =
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F x) * frameDeriv e l F x).im :=
  rfl

/-- The components in a smooth frame of the angular form of a smooth function are smooth. -/
theorem contMDiff_angularForm_frame [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (l : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => angularForm I F x (fun _ => e l x) := by
  have hE := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h0 : (fun x => angularForm I F x (fun _ => e l x)) = fun x =>
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F x) * frameDeriv e l F x).im :=
    funext fun x => angularForm_apply_frame F l x
  rw [h0]
  have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ (frameDeriv e l F) := contMDiff_frameDeriv hE hF
  have h2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (F x) * frameDeriv e l F x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (Complex.conjCLE.contDiff.comp_contMDiff hF) h1
  have h3 : ContMDiff I 𝓘(ℝ) ∞ fun x => (starRingEnd ℂ (F x) * frameDeriv e l F x).im :=
    Complex.imCLM.contDiff.comp_contMDiff h2
  exact contMDiff_const.mul h3

/-- **A smooth function of modulus one is locally `exp (2 π i g)`.**  Every point `x₀` has an
open neighbourhood `V` and a real function `g`, smooth at the points of `V`, with
`F = exp (2 π i g)` on the whole manifold; on `V` the angular form of `F` is the differential of
`g`: its components in a frame are the derivatives of `g` along the frame. -/
theorem exists_isOpen_angularForm_eq_frameDeriv {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (h1 : ∀ x, ‖F x‖ = 1) (x₀ : M) :
    ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ x₀ ∈ V ∧ (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧
      ∀ y ∈ V, ∀ l : Fin 3, angularForm I F y (fun _ => e l y) = frameDeriv e l g y := by
  have hne : F x₀ ≠ 0 := fun h => by simpa [h] using h1 x₀
  set G : M → ℂ := fun y => F y * (F x₀)⁻¹ with hGdef
  have hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G :=
    (ContinuousLinearMap.mul ℝ ℂ).flip (F x₀)⁻¹ |>.contDiff.comp_contMDiff hF
  have hG1 : ∀ y, ‖G y‖ = 1 := fun y => by
    simp only [hGdef, norm_mul, norm_inv, h1, inv_one, mul_one]
  set g : M → ℝ := fun y => (2 * Real.pi)⁻¹ * ((F x₀).arg + (Complex.log (G y)).im) with hgdef
  set V : Set M := G ⁻¹' Complex.slitPlane with hVdef
  have hexp : ∀ y, F y = Complex.exp (2 * Real.pi * g y * Complex.I) := by
    intro y
    have h2 : (2 * Real.pi * g y : ℂ) = ((F x₀).arg : ℂ) + ((G y).arg : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [hgdef, Complex.log_im]
      push_cast
      field_simp
    rw [h2, add_mul, Complex.exp_add]
    have h3 : Complex.exp ((F x₀).arg * Complex.I) = F x₀ := by
      have := Complex.norm_mul_exp_arg_mul_I (F x₀)
      rwa [h1, Complex.ofReal_one, one_mul] at this
    have h4 : Complex.exp ((G y).arg * Complex.I) = G y := by
      have := Complex.norm_mul_exp_arg_mul_I (G y)
      rwa [hG1, Complex.ofReal_one, one_mul] at this
    rw [h3, h4]
    simp only [hGdef]
    field_simp
  have hgV : ∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y := by
    intro y hy
    have h2 : ContDiffAt ℝ ∞ Complex.log (G y) :=
      (Complex.contDiffAt_log hy).restrict_scalars ℝ
    have h3 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => Complex.log (G z)) y :=
      ContDiffAt.comp_contMDiffAt (f := G) (x := y) h2 (hG y)
    have h4 : ContDiff ℝ ∞ fun z : ℂ => (2 * Real.pi)⁻¹ * ((F x₀).arg + z.im) :=
      contDiff_const.mul (contDiff_const.add Complex.imCLM.contDiff)
    exact h4.comp_contMDiffAt h3
  refine ⟨g, V, Complex.isOpen_slitPlane.preimage hG.continuous, ?_, hgV, ?_⟩
  · show F x₀ * (F x₀)⁻¹ ∈ Complex.slitPlane
    rw [mul_inv_cancel₀ hne]
    exact Complex.one_mem_slitPlane
  · intro y hy l
    have hFg : F = fun y => Complex.exp (2 * Real.pi * g y * Complex.I) := funext hexp
    rw [hFg]
    exact angularForm_exp_apply I ((hgV y hy).mdifferentiableAt (by simp)) _

/-- **The angular form is closed, in the components of a frame.**  For a smooth function `F` of
modulus one, the exterior derivative of the one-form `(1 / 2π) Im (conj F dF)`, computed in the
components of the frame, vanishes: near every point the form is the differential of a
function. -/
theorem frameCurl_angularForm [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {F : M → ℂ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) (k : Fin 3) (x : M) :
    frameCurl he (fun l y => angularForm I F y (fun _ => e l y)) k x = 0 := by
  obtain ⟨g, V, hV, hxV, hgV, hηg⟩ := exists_isOpen_angularForm_eq_frameDeriv (e := e) hF h1 x
  obtain ⟨g', hg', hgg'⟩ := exists_contMDiff_eventuallyEq (I := I) (f := g) (x := x)
    (Filter.eventually_of_mem (hV.mem_nhds hxV) hgV)
  have hev : ∀ l, (fun y => angularForm I F y (fun _ => e l y)) =ᶠ[𝓝 x] frameDeriv e l g' := by
    intro l
    filter_upwards [hV.mem_nhds hxV, hgg'.eventually_nhds] with y hy hy'
    rw [hηg y hy l]
    have hy'' : g' =ᶠ[𝓝 y] g := hy'
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e l y)) hy''.mfderiv_eq).symm
  rw [frameCurl_congr he hev k]
  exact frameCurl_frameDeriv he hg' k x

end Frame

end FurtherProofs.RationalSurgery.Manifold
