/-
The energy of a connection for another Riemannian metric on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic

/-!
# The energy for another metric

The charge of a connection on a four-manifold does not depend on the Riemannian metric, up to the
ratio of the volumes.  So the charge and the self-dual part of the curvature for one metric bound
the energy for any other metric which is not far from it, up to a factor.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.distortion`: the distance of two metrics, which
  does not depend on factors.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity_le_distortion_mul`: the energy.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The components of a two-form in another frame. -/
theorem sum_norm_rotated_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ : Fin 4 → Fin 4 → V) :
    ∑ i, ∑ j, ‖PropertyP.rotated R Φ i j‖ ^ 2 ≤
      (∑ i, ∑ j, R i j ^ 2) ^ 2 * ∑ i, ∑ j, ‖Φ i j‖ ^ 2 := by
  have h (i j) : ‖PropertyP.rotated R Φ i j‖ ^ 2 ≤ (∑ k, R i k ^ 2) * (∑ l, R j l ^ 2) *
      ∑ k, ∑ l, ‖Φ k l‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
      (fun p => |R i p.1 * R j p.2|) fun p => ‖Φ p.1 p.2‖
    simp only [Fintype.sum_prod_type, sq_abs, mul_pow, ← Finset.sum_mul_sum] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans h1
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun l _ => by rw [norm_smul, Real.norm_eq_abs]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sq (∑ i, ∑ j, R i j ^ 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The distance of the metric `G` from the given one at the point `x`.  It does not change if `G`
is multiplied by a factor. -/
def MetricFrame.Stretch.distortion (G : T.Stretch) (x : M) : ℝ :=
  (∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2) ^ 2 * (G.toFun x).det

/-- **The energy for another metric.**  The charge and the self-dual part of the curvature for the
metric `G` bound the energy. -/
theorem QuaternionBundle.energyDensity_le_distortion_mul (F : QuaternionBundle T) (G : T.Stretch)
    {x : M} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsSmoothAt A x) :
    F.energyDensity A x ≤ G.distortion x * ((G.toFun x).det⁻¹ *
      ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x‖ ^ 2 +
        2 * F.chargeDensity A x) := by
  have hR := G.det_pos x
  have h3 (i j : Fin 4) : PropertyP.rotated (G.toFun x)⁻¹
      (fun i j => (F.stretch G).curvature (G.components A) i j x) i j = F.curvature A i j x := by
    simp only [F.curvature_stretch G hA]
    exact congrFun (congrFun ((PropertyP.rotated_rotated (G.toFun x)⁻¹ (G.toFun x)
      fun a b => F.curvature A a b x).trans (by
        rw [Matrix.nonsing_inv_mul _ hR.ne'.isUnit, PropertyP.rotated_one])) i) j
  have h4 := sum_norm_rotated_sq_le (G.toFun x)⁻¹ fun i j =>
    (F.stretch G).curvature (G.components A) i j x
  simp only [h3, ← two_mul_energyDensity] at h4
  have h5 := (F.stretch G).energyDensity_eq (G.components A) x
  have hq : (F.stretch G).chargeDensity (G.components A) x =
      (G.toFun x).det * F.chargeDensity A x := by
    rw [chargeDensity, chargeDensity, sum_inner_turn (G.toFun x)
      (F := fun i j => F.curvature A i j x) (fun i j => F.curvature_swap A j i x)
        fun i j => F.curvature_stretch G hA i j, mul_neg]
  rw [hq] at h5
  calc F.energyDensity A x ≤ (∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2) ^ 2 *
        (F.stretch G).energyDensity (G.components A) x := by linarith
    _ = _ := by
        rw [MetricFrame.Stretch.distortion, h5]
        field_simp

end FurtherProofs.InstantonKnot
