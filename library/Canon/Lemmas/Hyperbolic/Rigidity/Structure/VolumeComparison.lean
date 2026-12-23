/-
Hausdorff measure and hyperbolic volume density in every dimension.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Hausdorff measure of the hyperbolic distance and the volume density

On the upper half-space of dimension `n + 1` the Hausdorff measure of the hyperbolic distance is
invariant under all isometries, for arbitrary sets. Here it is compared with the volume
`dx₀ ⋯ dxₙ / xₙⁿ⁺¹`: it is at most a constant times that volume, and it is positive on balls.

* `Hyperbolic.HalfSpaceModel.exists_hausdorffMeasure_le_density`: the bound by the volume.
* `Hyperbolic.HalfSpaceModel.hausdorffMeasure_ball_pos`: balls have positive measure.
-/

open MeasureTheory Measure Metric Set Real Topology
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The point of `ℝⁿ⁺¹` that a point of the upper half-space is. -/
def euclidPoint (x : HalfSpaceModel n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  x.1

theorem isOpenEmbedding_euclidPoint :
    IsOpenEmbedding (euclidPoint : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) :=
  HalfSpaceModel.isOpenEmbedding_val

/-- The hyperbolic distance is at most the Euclidean one over the mean height. -/
theorem dist_le_norm_sub_div (x y : HalfSpaceModel n) :
    dist x y ≤ ‖x.1 - y.1‖ / √(x.height * y.height) := by
  set u := ‖x.1 - y.1‖ / (2 * √(x.height * y.height)) with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h : arsinh u ≤ u := by
    rw [← arsinh_sinh u, arsinh_le_arsinh, arsinh_sinh]
    exact self_le_sinh_iff.2 hu0
  calc dist x y = 2 * arsinh u := rfl
    _ ≤ 2 * u := by linarith
    _ = ‖x.1 - y.1‖ / √(x.height * y.height) := by rw [hu]; ring

/-- `exp t - 1 ≤ t exp t`. -/
theorem exp_sub_one_le_mul_exp (t : ℝ) : exp t - 1 ≤ t * exp t := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- A map that is Lipschitz on a set increases the Euclidean Hausdorff measure of its subsets by
at most a power of the constant. -/
theorem euclideanHausdorffMeasure_image_le {Y Z : Type*} [EMetricSpace Y] [EMetricSpace Z]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z] (d : ℕ)
    {K : ℝ≥0} {f : Y → Z} {A : Set Y} (h : LipschitzOnWith K f A) :
    (μHE[d] : Measure Z) (f '' A) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure Y) A := by
  rw [euclideanHausdorffMeasure_def, euclideanHausdorffMeasure_def, Measure.smul_apply,
    Measure.smul_apply, mul_smul_comm, ← ENNReal.rpow_natCast]
  gcongr
  exact h.hausdorffMeasure_image_le (Nat.cast_nonneg d)

variable [MeasurableSpace (HalfSpaceModel n)] [BorelSpace (HalfSpaceModel n)]

/-- The bound of the Hausdorff measure by the volume inside one unit ball. -/
theorem hausdorffMeasure_le_density_of_subset_ball (x₀ : HalfSpaceModel n)
    {A : Set (HalfSpaceModel n)} (hA : A ⊆ ball x₀ 1) :
    (μHE[n + 1] : Measure (HalfSpaceModel n)) A ≤ ENNReal.ofReal (exp 2 ^ (n + 1)) *
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (euclidPoint '' A) := by
  set h₀ := x₀.height with hh₀
  have hh₀' : 0 < h₀ := x₀.2
  have hlow : ∀ x ∈ ball x₀ 1, h₀ * exp (-1) ≤ x.height := fun x hx => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hh₀'.le) (height_mul_exp_neg_dist_le x₀ x)
    rw [dist_comm]
    exact exp_le_exp.2 (neg_le_neg (mem_ball.1 hx).le)
  have hhigh : ∀ x ∈ ball x₀ 1, x.height ≤ h₀ * exp 1 := fun x hx => by
    have hxp : 0 < x.height := x.2
    have h := height_mul_exp_neg_dist_le x x₀
    have h' : x.height * exp (-1) ≤ h₀ := le_trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg (mem_ball.1 hx).le)) hxp.le) h
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos 1)] at h'
    exact h'
  have : Nonempty (HalfSpaceModel n) := ⟨x₀⟩
  set inv := Function.invFun (euclidPoint : HalfSpaceModel n → _)
    with hinv
  have hleft : ∀ x : HalfSpaceModel n, inv (euclidPoint x) = x :=
    Function.leftInverse_invFun (fun _ _ h => Subtype.ext h)
  set K : ℝ≥0 := ⟨exp 1 / h₀, (div_pos (exp_pos 1) hh₀').le⟩ with hK
  have hlip : LipschitzOnWith K inv (euclidPoint '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hleft, hleft, dist_eq_norm]
    change dist (x : HalfSpaceModel n) y ≤ (K : ℝ) * ‖x.1 - y.1‖
    refine (dist_le_norm_sub_div x y).trans ?_
    have hxy : h₀ * exp (-1) ≤ √(x.height * y.height) := by
      have hp : 0 ≤ h₀ * exp (-1) := by positivity
      rw [← sqrt_sq hp, sq]
      exact sqrt_le_sqrt (mul_le_mul (hlow x (hA hx)) (hlow y (hA hy)) hp x.2.le)
    calc ‖x.1 - y.1‖ / √(x.height * y.height) ≤ ‖x.1 - y.1‖ / (h₀ * exp (-1)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hxy
      _ = exp 1 / h₀ * ‖x.1 - y.1‖ := by
          rw [exp_neg]
          field_simp
      _ = (K : ℝ) * ‖x.1 - y.1‖ := rfl
  have h1 := euclideanHausdorffMeasure_image_le (n + 1) hlip
  have himg : inv '' (euclidPoint '' A) = A := by
    rw [image_image]
    exact (image_congr fun x _ => hleft x).trans (image_id _)
  rw [himg] at h1
  set ν := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ with hν
  set T := toMeasurable ν (euclidPoint '' A) ∩ euclidPoint '' ball x₀ 1 with hT
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).inter
    (isOpenEmbedding_euclidPoint.isOpenMap _ isOpen_ball).measurableSet
  have h2 : volume (euclidPoint '' A) ≤ ENNReal.ofReal ((h₀ * exp 1) ^ (n + 1)) *
      ν (euclidPoint '' A) := by
    calc volume (euclidPoint '' A) ≤ volume T :=
          measure_mono (subset_inter (subset_toMeasurable _ _) (image_mono hA))
      _ = ∫⁻ _ in T, 1 := by simp
      _ ≤ ∫⁻ z in T, ENNReal.ofReal ((h₀ * exp 1) ^ (n + 1)) *
            ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ := by
          refine setLIntegral_mono' hTm ?_
          rintro _ ⟨-, x, hx, rfl⟩
          have hxh : (euclidPoint x) (Fin.last n) = x.height := rfl
          have hxp : 0 < x.height := x.2
          rw [hxh, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_left₀ hxp.le (hhigh x hx) _
      _ = ENNReal.ofReal ((h₀ * exp 1) ^ (n + 1)) * ν T := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hν, withDensity_apply _ hTm]
      _ ≤ ENNReal.ofReal ((h₀ * exp 1) ^ (n + 1)) * ν (toMeasurable ν (euclidPoint '' A)) := by
          gcongr
          exact inter_subset_left
      _ = _ := by rw [measure_toMeasurable]
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h1
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [show (K : ℝ≥0∞) = ENNReal.ofReal (exp 1 / h₀) from (ENNReal.ofReal_coe_nnreal (p := K)).symm,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 2
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  field_simp

/-- The Hausdorff measure of an arbitrary set is at most a constant times its volume. -/
theorem exists_hausdorffMeasure_le_density :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set (HalfSpaceModel n),
      (μHE[n + 1] : Measure (HalfSpaceModel n)) A ≤ C *
        (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (euclidPoint '' A) := by
  refine ⟨ENNReal.ofReal (exp 2 ^ (n + 1)), ENNReal.ofReal_ne_top, fun A => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun x : HalfSpaceModel n =>
    ball_mem_nhds x one_pos
  have hsne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp at hsU
      exact absurd (hsU ▸ mem_univ a₀ : a₀ ∈ (∅ : Set (HalfSpaceModel n))) (notMem_empty _)
    · exact h
  obtain ⟨f, rfl⟩ := hs.exists_eq_range hsne
  simp only [biUnion_range] at hsU
  set D := disjointed fun k => ball (f k) 1 with hD
  have hval : IsOpenEmbedding (euclidPoint : HalfSpaceModel n → _) :=
    isOpenEmbedding_euclidPoint
  have hDm : ∀ k, MeasurableSet (euclidPoint '' D k) := fun k => by
    refine disjointedRec (p := fun t => MeasurableSet (euclidPoint '' t))
      (fun {t i} ht => ?_) (hval.isOpenMap _ isOpen_ball).measurableSet
    rw [image_sdiff hval.injective]
    exact ht.diff (hval.isOpenMap _ isOpen_ball).measurableSet
  set ν := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ with hν
  have hA : A = ⋃ k, A ∩ D k := by rw [← inter_iUnion, iUnion_disjointed, hsU, inter_univ]
  calc (μHE[n + 1] : Measure (HalfSpaceModel n)) A
      ≤ ∑' k, (μHE[n + 1] : Measure (HalfSpaceModel n)) (A ∩ D k) :=
        (measure_mono hA.subset).trans (measure_iUnion_le _)
    _ ≤ ∑' k, ENNReal.ofReal (exp 2 ^ (n + 1)) * ν (euclidPoint '' (A ∩ D k)) :=
        ENNReal.tsum_le_tsum fun k => hausdorffMeasure_le_density_of_subset_ball (f k)
          (inter_subset_right.trans (disjointed_subset _ k))
    _ = ENNReal.ofReal (exp 2 ^ (n + 1)) *
          ∑' k, ν.restrict (euclidPoint '' A) (euclidPoint '' D k) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun k => ?_
        rw [Measure.restrict_apply (hDm k), image_inter hval.injective, inter_comm]
    _ = ENNReal.ofReal (exp 2 ^ (n + 1)) *
          ν.restrict (euclidPoint '' A) (⋃ k, euclidPoint '' D k) := by
        rw [measure_iUnion (fun i j hij => (disjoint_image_iff hval.injective).2
          (disjoint_disjointed _ hij)) hDm]
    _ ≤ ENNReal.ofReal (exp 2 ^ (n + 1)) * ν (euclidPoint '' A) := by
        refine mul_le_mul_right ((measure_mono (subset_univ _)).trans_eq ?_) _
        exact Measure.restrict_apply_univ _

/-- Balls have positive Hausdorff measure. -/
theorem hausdorffMeasure_ball_pos (x₀ : HalfSpaceModel n) {r : ℝ} (hr : 0 < r) :
    0 < (μHE[n + 1] : Measure (HalfSpaceModel n)) (ball x₀ r) := by
  have hrle : ball x₀ (min r 1) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
  have hrpos : 0 < min r 1 := lt_min hr one_pos
  set h₀ := x₀.height with hh₀
  have hh₀' : 0 < h₀ := x₀.2
  have hhigh : ∀ x ∈ ball x₀ (min r 1), x.height ≤ h₀ * exp 1 := fun x hx => by
    have hxp : 0 < x.height := x.2
    have h' : x.height * exp (-1) ≤ h₀ := le_trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg ((mem_ball.1 hx).le.trans (min_le_right _ _)))) hxp.le)
      (height_mul_exp_neg_dist_le x x₀)
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos 1)] at h'
    exact h'
  set K : ℝ≥0 := ⟨h₀ * exp 1 * exp 2, by positivity⟩ with hK
  have hlip : LipschitzOnWith K euclidPoint (ball x₀ (min r 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun (x : HalfSpaceModel n) hx (y : HalfSpaceModel n) hy => ?_
    rw [dist_eq_norm]
    have hd : dist x y ≤ 2 := by
      have h1 := (mem_ball.1 hx).le.trans (min_le_right r 1)
      have h2 := (mem_ball.1 hy).le.trans (min_le_right r 1)
      linarith [dist_triangle_right x y x₀]
    calc ‖x.1 - y.1‖ ≤ x.height * (exp (dist x y) - 1) := norm_sub_le_height_mul_exp_dist x y
      _ ≤ x.height * (dist x y * exp (dist x y)) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _) x.2.le
      _ ≤ (h₀ * exp 1) * (dist x y * exp 2) :=
          mul_le_mul (hhigh x hx) (mul_le_mul_of_nonneg_left (exp_le_exp.2 hd) dist_nonneg)
            (by positivity) (by positivity)
      _ = (K : ℝ) * dist x y := by
          change _ = h₀ * exp 1 * exp 2 * dist x y
          ring
  have h := euclideanHausdorffMeasure_image_le (n + 1) hlip
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
  have hpos : 0 < volume (euclidPoint '' ball x₀ (min r 1)) :=
    (isOpenEmbedding_euclidPoint.isOpenMap _ isOpen_ball).measure_pos _
      ((nonempty_ball.2 hrpos).image _)
  refine lt_of_lt_of_le ?_ (measure_mono hrle)
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at h
  exact hpos.not_ge h

end Hyperbolic.HalfSpaceModel
