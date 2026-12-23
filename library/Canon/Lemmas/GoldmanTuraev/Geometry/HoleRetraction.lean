/-
The plane without one point in each hole retracts onto a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Retraction onto a planar surface

The plane without a chosen point on the horizontal diameter of each open hole retracts onto the
surface: push radially to the outer disc, then away from the chosen point to the circle of its
hole.  The retraction is continuous jointly in the chosen points and the point that moves, and
both pushes run along segments that avoid the chosen points.

## Main results

* `GoldmanTuraev.exitTime`: the parameter at which a ray from inside a ball leaves it.
* `GoldmanTuraev.PlanarSurface.exists_retraction`: the retraction.
-/

open Set
open scoped InnerProductSpace

noncomputable section

namespace GoldmanTuraev

section Exit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The parameter at which the ray `u + t • w` leaves the ball of radius `r` at the origin. -/
def exitTime (u w : V) (r : ℝ) : ℝ :=
  (-⟪u, w⟫_ℝ + Real.sqrt (⟪u, w⟫_ℝ ^ 2 + ‖w‖ ^ 2 * (r ^ 2 - ‖u‖ ^ 2))) / ‖w‖ ^ 2

theorem norm_add_exitTime {u w : V} {r : ℝ} (hu : ‖u‖ < r) (hw : w ≠ 0) :
    ‖u + exitTime u w r • w‖ = r := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu.le
  have hw' : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
  have hD := Real.sq_sqrt (add_nonneg (sq_nonneg ⟪u, w⟫_ℝ)
    (mul_nonneg hw'.le (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg u) hu.le 2))))
  refine (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 ?_
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, exitTime]
  field_simp
  linear_combination hD

theorem exitTime_le_one {u w : V} {r : ℝ} (hu : ‖u‖ < r) (hw : w ≠ 0) (h : r ≤ ‖u + w‖) :
    exitTime u w r ≤ 1 := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu.le
  have hw' : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
  have h1 : r ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 :=
    (pow_le_pow_left₀ hr h 2).trans_eq (norm_add_sq_real u w)
  have h2 : ‖u‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hu (norm_nonneg u) two_ne_zero
  rw [exitTime, div_le_one hw', neg_add_le_iff_le_add,
    Real.sqrt_le_iff]
  constructor
  · nlinarith
  · nlinarith

theorem continuous_exitTime {X : Type*} [TopologicalSpace X] {u w : X → V} {r : ℝ}
    (hu : Continuous u) (hw : Continuous w) (hne : ∀ x, w x ≠ 0) :
    Continuous fun x => exitTime (u x) (w x) r := by
  unfold exitTime
  refine Continuous.div ?_ (hw.norm.pow 2) fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (hne x))
  fun_prop

end Exit

namespace PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The point of abscissa `x i` at the height of the centre of the hole `i`. -/
def footPoint (x : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x i, P.holeCentre i 1]

/-- The pairs of abscissas inside the holes and a point off the feet that they give. -/
def footDomain : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  {z | (∀ i, |z.1 i - P.holeCentre i 0| < P.holeRadius i) ∧ ∀ i, z.2 ≠ P.footPoint z.1 i}

theorem norm_footPoint_sub_holeCentre (x : Fin n → ℝ) (i : Fin n) :
    ‖P.footPoint x i - P.holeCentre i‖ = |x i - P.holeCentre i 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [footPoint, Real.sqrt_sq_eq_abs]

theorem footPoint_mem_ball {x : Fin n → ℝ} {i : Fin n}
    (h : |x i - P.holeCentre i 0| < P.holeRadius i) :
    P.footPoint x i ∈ Metric.ball (P.holeCentre i) (P.holeRadius i) := by
  rw [Metric.mem_ball, dist_eq_norm, P.norm_footPoint_sub_holeCentre]
  exact h

theorem footPoint_notMem_carrier {x : Fin n → ℝ} {i : Fin n}
    (h : |x i - P.holeCentre i 0| < P.holeRadius i) : P.footPoint x i ∉ P.carrier :=
  fun hc => hc.2 (mem_iUnion.2 ⟨i, P.footPoint_mem_ball h⟩)

/-- **The plane without one point in each hole retracts onto the surface**, continuously in
these points, along two segments that avoid them. -/
theorem exists_retraction :
    ∃ (ρ : C(P.footDomain, P.carrier)) (m : C(P.footDomain, EuclideanSpace ℝ (Fin 2))),
      (∀ z : P.footDomain, z.1.2 ∈ P.carrier → m z = z.1.2 ∧ (ρ z).1 = z.1.2) ∧
      ∀ (z : P.footDomain) (i : Fin n) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap z.1.2 (m z) u ≠ P.footPoint z.1.1 i ∧
          AffineMap.lineMap (m z) (ρ z).1 u ≠ P.footPoint z.1.1 i := by
  set C := P.centre
  set R := P.radius
  have hR : 0 < R := P.radius_pos
  let q : P.footDomain → EuclideanSpace ℝ (Fin 2) := fun z =>
    C + (R / max R ‖z.1.2 - C‖) • (z.1.2 - C)
  have hmax : ∀ z : P.footDomain, max R ‖z.1.2 - C‖ ≠ 0 := fun z =>
    (hR.trans_le (le_max_left _ _)).ne'
  have hq : Continuous q := by
    refine continuous_const.add ((continuous_const.div ?_ hmax).smul ?_) <;> fun_prop
  have hqR : ∀ z, q z ∈ Metric.closedBall C R ∧
      (z.1.2 ∈ Metric.closedBall C R → q z = z.1.2) ∧
      (z.1.2 ∉ Metric.closedBall C R → ‖q z - C‖ = R) := fun z => by
    have hn : ‖q z - C‖ = R / max R ‖z.1.2 - C‖ * ‖z.1.2 - C‖ := by
      rw [show q z - C = (R / max R ‖z.1.2 - C‖) • (z.1.2 - C) by simp [q], norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hR (hR.trans_le (le_max_left _ _)))]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, hn, div_mul_eq_mul_div,
        div_le_iff₀ (hR.trans_le (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
    · rw [Metric.mem_closedBall, dist_eq_norm] at h
      simp [q, max_eq_left h, hR.ne']
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
      rw [hn, max_eq_right h.le, div_mul_cancel₀]
      exact (hR.trans h).ne'
  have hne : ∀ (z : P.footDomain) i, q z - P.footPoint z.1.1 i ≠ 0 := fun z i h => by
    rw [sub_eq_zero] at h
    rcases em (z.1.2 ∈ Metric.closedBall C R) with hz | hz
    · exact z.2.2 i (((hqR z).2.1 hz).symm.trans h)
    · have h1 := (hqR z).2.2 hz
      have h2 := Metric.mem_ball.1
        (P.subset_ball i (Metric.ball_subset_closedBall (P.footPoint_mem_ball (z.2.1 i))))
      rw [dist_eq_norm, ← h] at h2
      exact h2.ne h1
  let t : Fin n → P.footDomain → ℝ := fun i z =>
    exitTime (P.footPoint z.1.1 i - P.holeCentre i) (q z - P.footPoint z.1.1 i) (P.holeRadius i)
  have hu : ∀ (z : P.footDomain) i, ‖P.footPoint z.1.1 i - P.holeCentre i‖ < P.holeRadius i :=
    fun z i => (P.norm_footPoint_sub_holeCentre _ i).trans_lt (z.2.1 i)
  let f : P.footDomain → EuclideanSpace ℝ (Fin 2) := fun z =>
    q z + ∑ i, (max 1 (t i z) - 1) • (q z - P.footPoint z.1.1 i)
  have hf : Continuous f := by
    have hft : ∀ i, Continuous fun z : P.footDomain => P.footPoint z.1.1 i := fun i => by
      unfold footPoint; fun_prop
    refine hq.add (continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_const.max (continuous_exitTime ((hft i).sub continuous_const)
      (hq.sub (hft i)) fun z => hne z i)).sub continuous_const).smul (hq.sub (hft i))
  have hout : ∀ z i, q z ∉ Metric.ball (P.holeCentre i) (P.holeRadius i) →
      (max 1 (t i z) - 1) • (q z - P.footPoint z.1.1 i) = 0 := fun z i hi => by
    rw [max_eq_left, sub_self, zero_smul]
    refine exitTime_le_one (hu z i) (hne z i) ?_
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hi
    rwa [sub_add_sub_cancel']
  have hfix : ∀ z, (∀ i, q z ∉ Metric.ball (P.holeCentre i) (P.holeRadius i)) → f z = q z :=
    fun z hz => by simp [f, Finset.sum_eq_zero fun i _ => hout z i (hz i)]
  have hcase : ∀ z, (∃ i, q z ∈ Metric.ball (P.holeCentre i) (P.holeRadius i)) →
      ∃ i, q z ∈ Metric.ball (P.holeCentre i) (P.holeRadius i) ∧ 1 ≤ t i z ∧
        f z = P.footPoint z.1.1 i + t i z • (q z - P.footPoint z.1.1 i) ∧
        dist (f z) (P.holeCentre i) = P.holeRadius i := fun z hz => by
    obtain ⟨i, hi⟩ := hz
    have hj : ∀ j, j ≠ i → q z ∉ Metric.ball (P.holeCentre j) (P.holeRadius j) := fun j hji h =>
      Set.disjoint_left.1 (P.disjoint hji) (Metric.ball_subset_closedBall h)
        (Metric.ball_subset_closedBall hi)
    have ht : 1 ≤ t i z := by
      by_contra! hlt
      have h1 := norm_add_exitTime (hu z i) (hne z i)
      rw [Metric.mem_ball, dist_eq_norm] at hi
      set u := P.footPoint z.1.1 i - P.holeCentre i
      set w := q z - P.footPoint z.1.1 i
      have hsum : u + w = q z - P.holeCentre i := sub_add_sub_cancel' _ _ _
      rcases le_or_gt (t i z) 0 with h0 | h0
      · have hpos : 0 < exitTime u w (P.holeRadius i) := by
          have hu' := pow_lt_pow_left₀ (hu z i) (norm_nonneg _) two_ne_zero
          have hw' : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 (hne z i)) 2
          refine div_pos ?_ hw'
          have hlt' : |⟪u, w⟫_ℝ| <
              Real.sqrt (⟪u, w⟫_ℝ ^ 2 + ‖w‖ ^ 2 * (P.holeRadius i ^ 2 - ‖u‖ ^ 2)) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
          linarith [le_abs_self ⟪u, w⟫_ℝ]
        exact absurd h0 (not_le.2 hpos)
      · have hs : u + t i z • w = (1 - t i z) • u + t i z • (u + w) := by module
        refine (norm_add_le _ _).trans_lt ?_ |>.ne (hs ▸ h1)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith), abs_of_pos h0]
        have := mul_lt_mul_of_pos_left (hu z i) (sub_pos.2 hlt)
        have := mul_lt_mul_of_pos_left (hsum ▸ hi) h0
        linarith
    have hval : f z = P.footPoint z.1.1 i + t i z • (q z - P.footPoint z.1.1 i) := by
      simp only [f]
      rw [Finset.sum_eq_single i (fun j _ hji => hout z j (hj j hji)) (by simp), max_eq_right ht]
      module
    have hcir : dist (f z) (P.holeCentre i) = P.holeRadius i := by
      rw [dist_eq_norm, hval, add_sub_right_comm]
      exact norm_add_exitTime (hu z i) (hne z i)
    exact ⟨i, hi, ht, hval, hcir⟩
  have hmem : ∀ z, f z ∈ P.carrier := fun z => by
    by_cases hz : ∀ i, q z ∉ Metric.ball (P.holeCentre i) (P.holeRadius i)
    · rw [hfix z hz]
      exact ⟨(hqR z).1, fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hz i hi⟩
    · push Not at hz
      obtain ⟨i, -, -, -, hcir⟩ := hcase z hz
      refine ⟨Metric.ball_subset_closedBall (P.subset_ball i hcir.le), fun h => ?_⟩
      obtain ⟨j, hj'⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i with rfl | hji
      · exact (Metric.mem_ball.1 hj').ne hcir
      · exact Set.disjoint_left.1 (P.disjoint hji) (Metric.ball_subset_closedBall hj') hcir.le
  refine ⟨⟨fun z => ⟨f z, hmem z⟩, hf.subtype_mk _⟩, ⟨q, hq⟩, fun z hz => ?_, fun z i u hu01 => ?_⟩
  · have hqz := (hqR z).2.1 hz.1
    refine ⟨hqz, ?_⟩
    show f z = z.1.2
    rw [hfix z fun i hi => hz.2 (mem_iUnion.2 ⟨i, hqz ▸ hi⟩), hqz]
  have hfoot : ‖P.footPoint z.1.1 i - C‖ < R := by
    have h := Metric.mem_ball.1
      (P.subset_ball i (Metric.ball_subset_closedBall (P.footPoint_mem_ball (z.2.1 i))))
    rwa [dist_eq_norm] at h
  constructor
  · show AffineMap.lineMap z.1.2 (q z) u ≠ P.footPoint z.1.1 i
    by_cases hz : z.1.2 ∈ Metric.closedBall C R
    · rw [(hqR z).2.1 hz, AffineMap.lineMap_same_apply]
      exact z.2.2 i
    · intro h
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      have hpos := hR.trans hz
      have hd : P.footPoint z.1.1 i - C =
          ((1 - u) + u * (R / ‖z.1.2 - C‖)) • (z.1.2 - C) := by
        rw [← h, AffineMap.lineMap_apply_module]
        simp only [q, max_eq_right hz.le]
        module
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        have := div_nonneg hR.le hpos.le
        nlinarith [hu01.1, hu01.2]), add_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hfoot
      nlinarith [mul_le_mul_of_nonneg_left hz.le (sub_nonneg.2 hu01.2)]
  · show AffineMap.lineMap (q z) (f z) u ≠ P.footPoint z.1.1 i
    by_cases hz : ∀ j, q z ∉ Metric.ball (P.holeCentre j) (P.holeRadius j)
    · rw [hfix z hz, AffineMap.lineMap_same_apply]
      exact sub_ne_zero.1 (hne z i)
    · push Not at hz
      obtain ⟨j, hj, ht, hval, hcir⟩ := hcase z hz
      intro h
      rcases eq_or_ne i j with rfl | hij
      · have hd : ((1 - u) + u * t i z) • (q z - P.footPoint z.1.1 i) = 0 := by
          rw [AffineMap.lineMap_apply_module, hval] at h
          linear_combination (norm := module) h
        rcases smul_eq_zero.1 hd with h' | h'
        · nlinarith [mul_le_mul_of_nonneg_left ht hu01.1]
        · exact hne z i h'
      · refine Set.disjoint_left.1 (P.disjoint hij)
          (Metric.ball_subset_closedBall (P.footPoint_mem_ball (z.2.1 i))) ?_
        rw [← h]
        exact (convex_closedBall _ _).lineMap_mem (Metric.ball_subset_closedBall hj)
          (Metric.mem_closedBall.2 hcir.le) hu01

end PlanarSurface

end GoldmanTuraev

end
