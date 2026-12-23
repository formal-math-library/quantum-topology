/-
Small solutions of class `L²_1` near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallBound

/-!
# Small solutions near the wall

Over the product of a round sphere and a slightly smaller flat torus the solutions of the equation
of anti-self-duality near the reducible connection, of class `L²_1` and orthogonal to the harmonic
forms, are a sphere in the kernel of the linearised equation.

## Main definition

* `FurtherProofs.InstantonKnot.IsWallZero`: the solutions.

## Main result

* `FurtherProofs.InstantonKnot.exists_isWallZero`: the small solutions are a sphere.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {r : ℝ} {K : ℝ≥0}

/-- The form of class `L²_1` is orthogonal to the harmonic forms, and its sum with the reducible
connection solves the equation of anti-self-duality with gauge fixing. -/
structure IsWallZero (h : IsWallBound r K)
    (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets) : Prop where
  toForm_sliceMap : ∀ᵐ x ∂(wallMetric r).volume,
    toForm ((0 : Perturbation (wallLine r).toQuaternionBundle).sliceMap
      (wallLine r).toQuaternionBundle.isConnection_zero ⟨0, fun _ => norm_zero.le⟩
        h.isSliceBound.isEmbedded J x) =
      -selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x
  integral_eq_zero {j : Fin 4} (hj : 2 ≤ j) : ∫ x, (toForm
    ((wallLine r).toQuaternionBundle.imaginaryForms.jetValue J x) j).imI ∂(wallMetric r).volume = 0

/-- The right side of the equation. -/
private theorem neg_selfDualForm_eq (r : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    -selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x =
      toForm (realForm ((exp r ^ 2 - 1) • EuclideanSpace.single 1 1)) := by
  refine PiLp.ext fun i => Eq.trans ?_ (toForm_realForm _ i).symm
  refine Fin.cases ?_ (fun i => ?_) i
  · ext <;> simp [selfDualForm]
  · refine (congrArg Neg.neg (selfDualCurvature_wallLine r x i)).trans ?_
    generalize exp r ^ 2 = s
    fin_cases i <;> ext <;> simp

/-- The equation with its right side. -/
private theorem isWallZero_iff (h : IsWallBound r K)
    {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets} :
    IsWallZero h J ↔
      LineBundle.IsLineZero h.isSliceBound.isEmbedded (exp r ^ 2 - 1) J :=
  ⟨fun hJ => ⟨hJ.toForm_sliceMap.mono fun x hx => toForm.injective (hx.trans
    (neg_selfDualForm_eq r x)), fun _ => hJ.integral_eq_zero⟩,
    fun hJ => ⟨hJ.sliceMap_ae_eq.mono fun x hx => (congrArg toForm hx).trans
      (neg_selfDualForm_eq r x).symm, fun hj => hJ.integral_eq_zero _ hj⟩⟩

/-- The zeros for one area. -/
private theorem exists_isWallZero_of_lt (h : IsWallBound r K) (hr : 0 < r) {η : ℝ} (hη0 : 0 < η)
    (hη : 48 * LineBundle.zeroBound K ^ 3 * η ≤ 1)
    (ht : 16 * LineBundle.zeroBound K * ((exp r ^ 2 - 1) * (π / exp r)) < η ^ 2) :
    ∃ u : (wallLine r).toMetricBundle.formDeformation.ker →
      (wallLine r).toQuaternionBundle.imaginaryForms.jets, ContDiffOn ℝ ∞ u {0}ᶜ ∧
        (∀ ψ ≠ 0, ‖u ψ‖ < η ∧ IsWallZero h (u ψ) ∧ ∃ s > 0, ∀ χ,
          ⟪u ψ, MetricBundle.mapJets (wallLine r).isParallel_lineForm χ.1⟫ = s * ⟪ψ, χ⟫) ∧
        (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
        ∀ J, ‖J‖ < η → IsWallZero h J → ∃ ψ ≠ 0, u ψ = J := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have hr1 : 1 < exp r := one_lt_exp_iff.2 hr
  have hv : √((wallMetric r).volume.real univ) = π / exp r := by
    rw [volume_wallMetric, sqrt_sq (by positivity)]
  have h1 := LineBundle.exists_isLineZero h.isSliceBound.isEmbedded
    (isSurfaceTimesPlane_wallMetric r) (hasConstantCurvature_wallLine r) (by nlinarith)
    h.isSliceBound.isCurvatureBound h.norm_sq_le (hv.trans_le ((div_le_self pi_pos.le hr1.le).trans
      pi_le_four)) hη0 hη (t := exp r ^ 2 - 1) (by nlinarith) (by rwa [hv])
  exact h1.imp fun u hu => ⟨hu.1, fun ψ hψ => ⟨(hu.2.1 ψ hψ).1, (isWallZero_iff h).2
    (hu.2.1 ψ hψ).2.1, (hu.2.1 ψ hψ).2.2⟩, hu.2.2.1, fun J hJ hz =>
      hu.2.2.2 J hJ ((isWallZero_iff h).1 hz)⟩

/-- **The small solutions of class `L²_1`** are a sphere in the kernel of the linearised equation
for the line bundle. -/
theorem exists_isWallZero (K : ℝ≥0) : ∃ η₁ > 0, ∀ η ∈ Ioc (0 : ℝ) η₁, ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
    ∀ h : IsWallBound r K, ∃ u : (wallLine r).toMetricBundle.formDeformation.ker →
      (wallLine r).toQuaternionBundle.imaginaryForms.jets, ContDiffOn ℝ ∞ u {0}ᶜ ∧
        (∀ ψ ≠ 0, ‖u ψ‖ < η ∧ IsWallZero h (u ψ) ∧ ∃ s > 0, ∀ χ,
          ⟪u ψ, MetricBundle.mapJets (wallLine r).isParallel_lineForm χ.1⟫ = s * ⟪ψ, χ⟫) ∧
        (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
        ∀ J, ‖J‖ < η → IsWallZero h J → ∃ ψ ≠ 0, u ψ = J := by
  have hK : 0 < LineBundle.zeroBound K := zero_lt_one.trans_le (LineBundle.one_le_zeroBound K)
  refine ⟨1 / (48 * LineBundle.zeroBound K ^ 3), by positivity, fun η hη => ?_⟩
  have hη1 : 48 * LineBundle.zeroBound K ^ 3 * η ≤ 1 := (mul_comm _ _).trans_le
    ((le_div_iff₀ (by positivity)).1 hη.2)
  have h1 : Continuous fun r : ℝ =>
      16 * LineBundle.zeroBound K * ((exp r ^ 2 - 1) * (π / exp r)) := by
    fun_prop (disch := exact fun _ => exp_ne_zero _)
  have h2 := h1.continuousAt.eventually_lt (continuousAt_const (x := 0) (y := η ^ 2))
    (by simp [hη.1])
  exact (Metric.eventually_nhds_iff.1 h2).imp fun δ hδ => ⟨hδ.1, fun r hr h =>
    exists_isWallZero_of_lt h hr.1 hη.1 hη1 (hδ.2 (by
      rw [dist_zero_right, norm_of_nonneg hr.1.le]
      exact hr.2))⟩

end FurtherProofs.InstantonKnot
