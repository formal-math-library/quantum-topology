/-
The volume of hyperbolic space is its Hausdorff measure, in every dimension.
-/
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.VolumeComparison

/-!
# The volume of hyperbolic space as a Hausdorff measure

The volume `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` of the upper half-space of dimension `n + 1` is the
`(n + 1)`-dimensional Hausdorff measure of the hyperbolic distance, normalised to be the Lebesgue
measure on Euclidean space: near a point of height `h` the hyperbolic distance is the Euclidean one
divided by `h`, up to a factor close to one.

## Main results

* `Hyperbolic.HalfSpaceModel.density_image_eq`: the equality, for arbitrary sets.
-/

open MeasureTheory Measure Metric Set Real Topology
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The heights of the points of a small ball. -/
theorem height_mem_of_mem_ball {x₀ x : HalfSpaceModel n} {δ : ℝ} (hx : x ∈ ball x₀ δ) :
    x₀.height * exp (-δ) ≤ x.height ∧ x.height ≤ x₀.height * exp δ := by
  have h0 : 0 < x₀.height := x₀.2
  have h1 : 0 < x.height := x.2
  refine ⟨(mul_le_mul_of_nonneg_left ?_ h0.le).trans (height_mul_exp_neg_dist_le x₀ x), ?_⟩
  · rw [dist_comm]
    exact exp_le_exp.2 (neg_le_neg (mem_ball.1 hx).le)
  · have h := (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mem_ball.1 hx).le)) h1.le).trans
      (height_mul_exp_neg_dist_le x x₀)
    rwa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos δ)] at h

variable (n) in
/-- The volume `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` on `ℝⁿ⁺¹`. -/
def density : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  volume.withDensity fun z => ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹

/-- On a small ball the volume is close to the Lebesgue measure divided by a power of the
height. -/
theorem density_le_mul_volume {x₀ : HalfSpaceModel n} {δ : ℝ} {A : Set (HalfSpaceModel n)}
    (hA : A ⊆ ball x₀ δ) (hm : MeasurableSet (euclidPoint '' A)) :
    density n (euclidPoint '' A) ≤
      ENNReal.ofReal ((exp δ / x₀.height) ^ (n + 1)) * volume (euclidPoint '' A) := by
  have h0 : 0 < x₀.height := x₀.2
  rw [density, withDensity_apply _ hm, ← setLIntegral_const]
  refine setLIntegral_mono' hm ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_pow]
  have hx0 : 0 < x.height := x.2
  refine pow_le_pow_left₀ (inv_nonneg.2 hx0.le) ?_ _
  change x.height⁻¹ ≤ _
  rw [inv_le_comm₀ hx0 (by positivity), inv_div, div_eq_mul_inv, ← exp_neg]
  exact (height_mem_of_mem_ball (hA hx)).1

theorem volume_le_mul_density {x₀ : HalfSpaceModel n} {δ : ℝ} {A : Set (HalfSpaceModel n)}
    (hA : A ⊆ ball x₀ δ) (hm : MeasurableSet (euclidPoint '' A)) :
    volume (euclidPoint '' A) ≤
      ENNReal.ofReal ((x₀.height * exp δ) ^ (n + 1)) * density n (euclidPoint '' A) := by
  have h0 : 0 < x₀.height := x₀.2
  rw [density, withDensity_apply _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_one]
  refine setLIntegral_mono' hm ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← inv_pow, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ?_)
  have hx0 : 0 < x.height := x.2
  change 1 ≤ _ * x.height⁻¹
  rw [← div_eq_mul_inv, one_le_div hx0]
  exact (height_mem_of_mem_ball (hA hx)).2

variable [MeasurableSpace (HalfSpaceModel n)] [BorelSpace (HalfSpaceModel n)]

/-- On a small ball the Hausdorff measure is at most the Lebesgue measure divided by a power of the
height, up to a factor close to one. -/
theorem hausdorffMeasure_le_mul_volume {x₀ : HalfSpaceModel n} {δ : ℝ}
    {A : Set (HalfSpaceModel n)} (hA : A ⊆ ball x₀ δ) :
    (μHE[n + 1] : Measure (HalfSpaceModel n)) A ≤
      ENNReal.ofReal ((exp δ / x₀.height) ^ (n + 1)) * volume (euclidPoint '' A) := by
  have h0 : 0 < x₀.height := x₀.2
  have : Nonempty (HalfSpaceModel n) := ⟨x₀⟩
  set inv := Function.invFun (euclidPoint : HalfSpaceModel n → _)
  have hleft : ∀ x : HalfSpaceModel n, inv (euclidPoint x) = x :=
    Function.leftInverse_invFun fun _ _ h => Subtype.ext h
  have hK0 : 0 ≤ exp δ / x₀.height := by positivity
  have hlip : LipschitzOnWith ⟨exp δ / x₀.height, hK0⟩ inv (euclidPoint '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hleft, hleft, dist_eq_norm]
    refine (dist_le_norm_sub_div x y).trans ?_
    have hxy : x₀.height * exp (-δ) ≤ √(x.height * y.height) := by
      have hp : 0 ≤ x₀.height * exp (-δ) := by positivity
      rw [← sqrt_sq hp, sq]
      exact sqrt_le_sqrt (mul_le_mul (height_mem_of_mem_ball (hA hx)).1
        (height_mem_of_mem_ball (hA hy)).1 hp x.2.le)
    calc ‖x.1 - y.1‖ / √(x.height * y.height) ≤ ‖x.1 - y.1‖ / (x₀.height * exp (-δ)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hxy
      _ = exp δ / x₀.height * ‖x.1 - y.1‖ := by
          rw [exp_neg]
          field_simp
  have h1 := euclideanHausdorffMeasure_image_le (n + 1) hlip
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, image_image,
    (image_congr fun x _ => hleft x).trans (image_id _)] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_pow hK0]
  congr 2
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨_, hK0⟩)).symm

/-- On a small ball the Lebesgue measure is at most the Hausdorff measure times a power of the
height, up to a factor close to one. -/
theorem volume_le_mul_hausdorffMeasure {x₀ : HalfSpaceModel n} {δ : ℝ}
    {A : Set (HalfSpaceModel n)} (hA : A ⊆ ball x₀ δ) :
    volume (euclidPoint '' A) ≤ ENNReal.ofReal ((x₀.height * exp (3 * δ)) ^ (n + 1)) *
      (μHE[n + 1] : Measure (HalfSpaceModel n)) A := by
  have h0 : 0 < x₀.height := x₀.2
  have hK0 : 0 ≤ x₀.height * exp (3 * δ) := by positivity
  have hlip : LipschitzOnWith ⟨x₀.height * exp (3 * δ), hK0⟩ euclidPoint A := by
    refine LipschitzOnWith.of_dist_le_mul fun (x : HalfSpaceModel n) hx (y : HalfSpaceModel n)
      hy => ?_
    rw [dist_eq_norm]
    have hd : dist x y ≤ 2 * δ := by
      linarith [dist_triangle_right x y x₀, mem_ball.1 (hA hx), mem_ball.1 (hA hy)]
    calc ‖x.1 - y.1‖ ≤ x.height * (exp (dist x y) - 1) := norm_sub_le_height_mul_exp_dist x y
      _ ≤ x.height * (dist x y * exp (dist x y)) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _) x.2.le
      _ ≤ (x₀.height * exp δ) * (dist x y * exp (2 * δ)) :=
          mul_le_mul (height_mem_of_mem_ball (hA hx)).2
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 hd) dist_nonneg)
            (by positivity) (by positivity)
      _ = x₀.height * exp (3 * δ) * dist x y := by
          rw [show 3 * δ = δ + 2 * δ by ring, exp_add]
          ring
  have h1 := euclideanHausdorffMeasure_image_le (n + 1) hlip
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_pow hK0]
  congr 2
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨_, hK0⟩)).symm

/-- The volume of hyperbolic space is the Hausdorff measure of its distance. -/
theorem comap_density_eq :
    (density n).comap euclidPoint = (μHE[n + 1] : Measure (HalfSpaceModel n)) := by
  have hemb : MeasurableEmbedding (euclidPoint : HalfSpaceModel n → _) :=
    isOpenEmbedding_euclidPoint.measurableEmbedding
  refine le_antisymm (Measure.le_iff.2 fun A hA => ?_) (Measure.le_iff.2 fun A hA => ?_)
  · refine UpperHalfSpace.le_of_forall_le_ofReal_exp_mul (k := 4 * (n + 1)) fun δ hδ =>
      Measure.le_mul_of_locally_le _ _ _ (fun x₀ => ⟨ball x₀ δ, ball_mem_nhds _ hδ,
        fun B hB hsub => ?_⟩) hA
    have h0 : 0 < x₀.height := x₀.2
    rw [hemb.comap_apply]
    refine (density_le_mul_volume hsub (hemb.measurableSet_image.2 hB)).trans
      ((mul_le_mul_right (volume_le_mul_hausdorffMeasure hsub) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_eq_mul_div,
      mul_left_comm, mul_div_cancel_left₀ _ h0.ne', ← exp_add, ← exp_nat_mul]
    congr 3
    push_cast
    ring
  · refine UpperHalfSpace.le_of_forall_le_ofReal_exp_mul (k := 2 * (n + 1)) fun δ hδ =>
      Measure.le_mul_of_locally_le _ _ _ (fun x₀ => ⟨ball x₀ δ, ball_mem_nhds _ hδ,
        fun B hB hsub => ?_⟩) hA
    have h0 : 0 < x₀.height := x₀.2
    rw [hemb.comap_apply]
    refine (hausdorffMeasure_le_mul_volume hsub).trans
      ((mul_le_mul_right (volume_le_mul_density hsub (hemb.measurableSet_image.2 hB))
        _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_eq_mul_div,
      mul_left_comm, mul_div_cancel_left₀ _ h0.ne', ← exp_add, ← exp_nat_mul]
    congr 3
    push_cast
    ring

/-- The volume of a set of hyperbolic space, measurable or not, is its Hausdorff measure. -/
theorem density_image_eq (A : Set (HalfSpaceModel n)) :
    density n (euclidPoint '' A) = (μHE[n + 1] : Measure (HalfSpaceModel n)) A := by
  rw [← comap_density_eq, isOpenEmbedding_euclidPoint.measurableEmbedding.comap_apply]

end Hyperbolic.HalfSpaceModel

end
