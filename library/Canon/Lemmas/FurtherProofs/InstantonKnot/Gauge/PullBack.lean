/-
Pull-backs of one-forms on vector spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series

/-!
# Pull-backs of one-forms

The pull-back of a smooth one-form on a vector space along a smooth map of a Riemannian manifold is
a smooth form.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_pullForm`.
-/

open scoped Manifold ContDiff
open Manifold

namespace FurtherProofs.InstantonKnot.MetricBundle

/-- **The pull-back** of a smooth one-form on a vector space. -/
theorem isSmooth_pullForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
    {T : MetricFrame I N n} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {P : N → A}
    (hP : ContMDiff I 𝓘(ℝ, A) ∞ P) {Λ : A → A →L[ℝ] ℝ} (hΛ : ContDiff ℝ ∞ Λ) :
    (trivial T ℝ).forms.IsSmooth fun y =>
      WithLp.toLp 2 fun μ => Λ (P y) (Manifold.frameDeriv T.frame μ P y) := by
  let b := Module.finBasis ℝ A
  let c (j) : A →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  have h1 (j) : ContMDiff I 𝓘(ℝ) ∞ fun y => Λ (P y) (b j) :=
    (hΛ.clm_apply contDiff_const).comp_contMDiff hP
  have h2 (j) : ContMDiff I 𝓘(ℝ) ∞ fun y => c j (P y) := (c j).contDiff.comp_contMDiff hP
  have h3 := isSmooth_sum Finset.univ fun j =>
    (isSmooth_gradient
      (isSmooth_trivial (T := T).2 (h2 j))).smul (h1 j)
  refine (congrArg _ (funext fun y => PiLp.ext fun μ => ?_)).mpr h3
  change Λ (P y) (Manifold.frameDeriv T.frame μ P y) = _
  have h4 (j) : Manifold.frameDeriv T.frame μ (fun y => c j (P y)) y =
      b.repr (Manifold.frameDeriv T.frame μ P y) j :=
    frameDeriv_clm_apply T.frame μ (c j) (hP.mdifferentiableAt (by simp))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    gradient_apply, deriv_trivial, h4]
  conv_lhs => rw [← b.sum_repr (Manifold.frameDeriv T.frame μ P y), map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

end FurtherProofs.InstantonKnot.MetricBundle
