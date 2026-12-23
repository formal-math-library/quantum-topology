/-
Integrals of a one-form along the lines of a family.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.OneFormBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals along a family of lines

A smooth map from the product of a manifold with the line gives a curve for each point of the
manifold.  The integral of a smooth one-form along a fixed piece of this curve is a continuous
function of the point.

## Main results

* `FurtherProofs.TautFoliation.contMDiff_form_vertical`: the integrand is smooth.
* `FurtherProofs.TautFoliation.eventually_abs_integral_sub_lt`: the integrals are continuous.
-/

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G' : Type*} [TopologicalSpace G'] {J : ModelWithCorners ℝ E' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G' M] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I P] in
/-- The direction of the line is a smooth field on the product. -/
theorem contMDiff_verticalField : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
    fun p : P × ℝ => (⟨p, ((0 : E), (1 : ℝ))⟩ : TangentBundle (I.prod 𝓘(ℝ)) (P × ℝ)) := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (contMDiff_equivTangentBundleProd_symm (I := I) (I' := 𝓘(ℝ)) (M := P) (M' := ℝ)).comp
    (((contMDiff_zeroSection ℝ (TangentSpace I : P → Type _)).comp contMDiff_fst).prodMk
      (h1.comp contMDiff_snd))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I P] [IsManifold I ∞ P] [IsManifold J ∞ M] in
/-- The differential on the direction of a line is the derivative along the line. -/
theorem mfderiv_vertical_eq {D : P × ℝ → M} (hD : ContMDiff (I.prod 𝓘(ℝ)) J ∞ D) {p : P} {t : ℝ}
    {A : ℝ →L[ℝ] E'} (hA : HasMFDerivAt 𝓘(ℝ) J (fun s => D (p, s)) t A) :
    mfderiv (I.prod 𝓘(ℝ)) J D (p, t) ((0 : E), (1 : ℝ)) = A 1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) t
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p t).prodMk (hasMFDerivAt_id t)
  have h2 := ((hD.mdifferentiable (by simp)) (p, t)).hasMFDerivAt.comp t h1
  exact congrArg (fun L : ℝ →L[ℝ] E' => L 1) (hasMFDerivAt_unique h2 hA)

/-- A one-form on the direction of the lines is a smooth function. -/
theorem contMDiff_form_vertical {D : P × ℝ → M} (hD : ContMDiff (I.prod 𝓘(ℝ)) J ∞ D)
    {l : (x : M) → TangentSpace J x [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm J l) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : P × ℝ =>
      l (D p) ![mfderiv (I.prod 𝓘(ℝ)) J D p ((0 : E), (1 : ℝ))] := by
  have h := (hl.pullback hD).contMDiff_apply_vectorField
    (contMDiff_verticalField (I := I) (P := P))
  refine h.congr fun p => ?_
  rw [Manifold.pullback_apply]
  exact congrArg (l (D p)) (funext fun i => by fin_cases i; rfl)

/-- The integral of a continuous function over a compact family of segments is uniformly continuous
in a parameter. -/
theorem eventually_abs_integral_sub_lt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {F : (ℝ × X) × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z, |(∫ t in a..b, F ((r, z), t)) - ∫ t in a..b, F ((0, z), t)| < ρ := by
  have h : Continuous fun p : ℝ × X => ∫ t in a..b, F (p, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p t => F (p, t)) hF a b
  have h' : Continuous fun p : ℝ × X =>
      |(∫ t in a..b, F (p, t)) - ∫ t in a..b, F ((0, p.2), t)| :=
    (h.sub (h.comp (continuous_const.prodMk continuous_snd))).abs
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_).mono
    fun r hr z => hr z (mem_univ z)
  exact h'.continuousAt.eventually_lt_const (by simpa using hρ)

end FurtherProofs.TautFoliation

end
