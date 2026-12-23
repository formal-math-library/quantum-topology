/-
Connections on the projective plane with the metric of Fubini and Study.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Plane
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Weitzenbock

/-!
# The geometry of the projective plane

The stability of the standard connection on the projective plane depends on three properties: the
Riemannian curvature, the functions of the distance to a point, which give a formula of Green, and
the curvature of the connection, which is a multiple of the Kähler form.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsFubiniStudy`: the Riemannian curvature.
* `FurtherProofs.InstantonKnot.MetricFrame.IsCosineSq`: the squared cosine of the distance.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsKaehler`: the curvature of the connection.

## Main result

* `FurtherProofs.InstantonKnot.isFubiniStudy_planeCover`: the curvature of the projective plane.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.MonopoleKnot (laplacian)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The Riemannian curvature is that of the projective plane with the metric of Fubini and Study,
with the orientation for which the Kähler form is anti-self-dual. -/
def MetricFrame.IsFubiniStudy (T : MetricFrame I M 4) : Prop :=
  ∀ k x, x ∈ T.source k → ∀ i j m l,
    T.riemann k i j x m l = symmetricCurvature kaehlerMatrix i j m l

/-- The function `r` is the squared cosine of the distance to the point `p`, for the metric of
Fubini and Study. -/
structure MetricFrame.IsCosineSq (T : MetricFrame I M 4) (p : M) (r : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ r
  apply_self : r p = 1
  lt_one : ∀ x ≠ p, r x < 1
  norm_sq_gradient : ∀ x, ‖(MetricBundle.trivial T ℝ).gradient r x‖ ^ 2 = 4 * r x * (1 - r x)
  laplacian_eq : ∀ x, laplacian (MetricBundle.trivial T ℝ) r x = 4 - 12 * r x

/-- The curvature of the reference connection is a multiple of the Kähler form. -/
def QuaternionBundle.IsKaehler (F : QuaternionBundle T) : Prop :=
  ∀ k x, x ∈ T.source k → ∃ J : ℍ[ℝ] →L[ℝ] ℍ[ℝ], (∀ v, ‖J v‖ ≤ 2 * ‖v‖) ∧
    ∀ i j, F.gaugeCurvature k i j x = (kaehlerMatrix i j : ℝ) • J

/-- **The curvature of the projective plane.** -/
theorem isFubiniStudy_planeCover : (planeCover.toMetricFrame (by simp)).IsFubiniStudy :=
  fun _ _ hk => planeCover.riemann_eq (by simp) (fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [planeBasis, kaehlerMatrix, EuclideanSpace.inner_single_left]) hk

end FurtherProofs.InstantonKnot
