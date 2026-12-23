/-
Connections of the form `g⁻¹ dg` over a normed space and their pull-backs.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.FurtherTheory.BoundaryValues.Transport
import Canon.Lemmas.Gauge.ChernSimons.VectorSpace
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Connections `g⁻¹ dg`

Let `g` be a smooth map from a normed space `V` to the invertible elements of a normed algebra, and
`f` a smooth map from a manifold to `V`. The pull-back of `g⁻¹ dg` by `f` is a flat connection whose
holonomy along every loop is trivial.

## Main definition

* `FurtherTheory.BoundaryValues.pureGauge`: the pull-back of `g⁻¹ dg`.

## Main statements

* `FurtherTheory.BoundaryValues.isFlat_pureGauge`
* `FurtherTheory.BoundaryValues.hasHolonomy_pureGauge`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BoundaryValues

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {g h : V → 𝔸} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)

/-- The coefficients of the form `h dg`. -/
def gaugeCoeff (g h : V → 𝔸) (x : V) : V →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (h x)).comp (fderiv ℝ g x)

include hg hh in
theorem contDiff_gaugeCoeff : ContDiff ℝ ∞ (gaugeCoeff g h) :=
  ((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp hh).clm_comp (hg.fderiv_right (by simp))

variable (hG : ∀ x v, gaugeCoeff g h x v ∈ Gauge.lieAlgebra G)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)

/-- The pull-back of the form `h dg` by the map `f`. -/
def pureGauge : Gauge.Connection I M G where
  toFun := Manifold.pullback I 𝓘(ℝ, V) f
    (Gauge.Connection.ofContDiff (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh) hG).toFun
  smooth' := (Gauge.Connection.ofContDiff (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh)
    hG).smooth'.pullback hf
  mem_lieAlgebra' x v := hG (f x) (mfderiv I 𝓘(ℝ, V) f x (v 0))

theorem pureGauge_apply (x : M) (v : TangentSpace I x) :
    pureGauge hg hh hG hf x ![v] = h (f x) * fderiv ℝ g (f x) (mfderiv I 𝓘(ℝ, V) f x v) := rfl

variable (hhg : ∀ x, h x * g x = 1) (hgh : ∀ x, g x * h x = 1)

include hg hh hhg hgh in
/-- The derivative of `g⁻¹` is `-g⁻¹ dg g⁻¹`. -/
theorem fderiv_inverse_apply (x u : V) :
    fderiv ℝ h x u = -(h x * fderiv ℝ g x u * h x) := by
  have hgd := (hg.differentiable (by simp) x).hasFDerivAt
  have hhd := (hh.differentiable (by simp) x).hasFDerivAt
  have h0 := congrArg (fun L : V →L[ℝ] 𝔸 => L u)
    ((hhd.mul' hgd).unique ((hasFDerivAt_const (1 : 𝔸) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hhg)))
  have h1 : h x * fderiv ℝ g x u + fderiv ℝ h x u * g x = 0 := h0
  calc fderiv ℝ h x u = fderiv ℝ h x u * g x * h x := by rw [mul_assoc, hgh, mul_one]
    _ = -(h x * fderiv ℝ g x u * h x) := by
      rw [eq_neg_of_add_eq_zero_right h1, neg_mul]

include hhg hgh in
/-- The form `g⁻¹ dg` is flat. -/
theorem isFlat_ofContDiff_gaugeCoeff :
    (Gauge.Connection.ofContDiff (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh) hG).IsFlat := by
  have hd : ∀ x u v : V, fderiv ℝ (gaugeCoeff g h) x u v =
      fderiv ℝ h x u * fderiv ℝ g x v + h x * fderiv ℝ (fderiv ℝ g) x u v := by
    intro x u v
    have h1 := ((contDiff_gaugeCoeff hg hh).differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)
    have h2 := (hh.differentiable (by simp) x).hasFDerivAt.mul'
      (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const v x))
    have h3 := congrArg (fun L : V →L[ℝ] 𝔸 => L u) (h1.unique h2)
    simpa [add_comm] using h3
  set B := Gauge.Connection.ofContDiff (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh) hG
  have key : ∀ x u v : V, B.curvature x ![u, v] = 0 := by
    intro x u v
    have hs : fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ (fderiv ℝ g) x v u :=
      hg.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out) u v
    have he : Manifold.extDeriv 𝓘(ℝ, V) B.toFun x ![u, v] =
        fderiv ℝ (gaugeCoeff g h) x u v - fderiv ℝ (gaugeCoeff g h) x v u :=
      Gauge.Connection.extDeriv_ofContDiff_apply (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh) hG x
        u v
    have hc : B.curvature x ![u, v] = Manifold.extDeriv 𝓘(ℝ, V) B.toFun x ![u, v] +
        (h x * fderiv ℝ g x u * (h x * fderiv ℝ g x v) -
          h x * fderiv ℝ g x v * (h x * fderiv ℝ g x u)) :=
      congrArg (Manifold.extDeriv 𝓘(ℝ, V) B.toFun x ![u, v] + ·)
        (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸) B.toFun B.toFun x u v)
    rw [hc, he, hd, hd, hs, fderiv_inverse_apply hg hh hhg hgh,
      fderiv_inverse_apply hg hh hhg hgh]
    noncomm_ring
  intro x
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [show w = ![w 0, w 1] by funext i; fin_cases i <;> rfl]
  exact key x (w 0) (w 1)

include hhg hgh in
/-- The pull-back of `g⁻¹ dg` is flat. -/
theorem isFlat_pureGauge : (pureGauge hg hh hG hf).IsFlat := by
  have h1 := isFlat_ofContDiff_gaugeCoeff hg hh hG hhg hgh
  set B := Gauge.Connection.ofContDiff (gaugeCoeff g h) (contDiff_gaugeCoeff hg hh) hG
  have h2 : (pureGauge hg hh hG hf).curvature = Manifold.pullback I 𝓘(ℝ, V) f B.curvature := by
    unfold Gauge.Connection.curvature
    rw [Manifold.pullback_add, ← Manifold.extDeriv_pullback B.smooth' hf,
      Manifold.pullback_wedgeOne]
    rfl
  intro x
  rw [h2]
  refine ContinuousAlternatingMap.ext fun w => ?_
  exact congrArg (fun T : V [⋀^Fin 2]→L[ℝ] 𝔸 => T _) (h1 (f x))

include hhg hgh in
/-- The holonomy of the pull-back of `g⁻¹ dg` along every loop is trivial. -/
theorem hasHolonomy_pureGauge (x₀ : M) : (pureGauge hg hh hG hf).HasHolonomy x₀ 1 := by
  intro γ hγ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_apply_velocity (pureGauge hg hh hG hf).smooth' hγ)
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => h (f x₀) * g (f (γ.extend t))) (h (f x₀) * g (f (γ.extend t)) *
        pureGauge hg hh hG hf (γ.extend t)
          ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t := by
    intro t ht
    have h1 := Gauge.hasDerivWithinAt_comp_path
      ((hg.contMDiff.comp hf).mdifferentiableAt (by simp))
      ((hγ t ht).mdifferentiableWithinAt (by simp))
    refine (h1.const_mul (h (f x₀))).congr_deriv ?_
    rw [pureGauge_apply, mul_assoc, ← mul_assoc (g _), hgh, one_mul,
      mfderiv_comp _ (hg.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    rfl
  refine ⟨hγ, _, by simp [hhg], hsol, fun k hk0 hk => ?_, by simp [hhg]⟩
  exact Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right hK hk hsol (by simp [hhg, hk0])

end FurtherTheory.BoundaryValues
