/-
The solid torus inside the Clifford torus as a double quotient of `D² × S¹`, in which the tube of
the trefoil is cut off by two vertical lines of the disc.
-/
import Canon.Lemmas.Knot.TrefoilCliffordAnnulus
import Canon.Lemmas.Knot.TrefoilPolarCoordinates
import Canon.Lemmas.Topology.CliffordSplitting

/-!
# The inner solid torus of the trefoil

The trefoil `T(2, 3)` lies on the Clifford torus `|z₁| = |z₂|` of the 3-sphere.  The solid torus
`|z₁| ≤ |z₂|` on its one side is covered twice by `D² × S¹`, with `D²` the closed unit disc of `ℂ`:
the map `Knot.TrefoilBand.fold` sends `(w, u)` to the point with
`z₁ = ρ(|w|) w u³ / √2` and `z₂` a positive multiple of `u²`, and takes the same value at `(w, u)`
and `(-w, -u)` only.  The trefoil is the image of the two lines `w = 1` and `w = -1`.

The factor `ρ`, which is `Knot.TrefoilBand.stretch`, is chosen so that the tube around the trefoil
gets a simple shape: a point of the solid torus lies in the exterior of the trefoil exactly when
`|re w| ≤ cut`, for a constant `0 < cut < 1`.  So every disc `D² × {u}` meets the exterior in a disc
between two vertical lines.

## Main definitions and results

* `Knot.TrefoilBand.fold`: the map from `D² × S¹` to the 3-sphere.
* `Knot.TrefoilBand.fold_eq_iff`: its fibres.
* `Knot.TrefoilBand.exists_fold_eq`: it is onto the solid torus `|z₁| ≤ |z₂|`.
* `Knot.TrefoilBand.fold_mem_exterior_iff`: the points in the exterior of the trefoil.
-/

open Set Metric Real Topology

noncomputable section

namespace Knot.TrefoilBand

open TorusKnotTube

/-- The radius `ε/√2` of the tube of the trefoil in the polar coordinate `c + i s`. -/
def tubeRadius : ℝ := eps 2 3 / √2

/-- The radius of the tube is positive. -/
theorem tubeRadius_pos : 0 < tubeRadius := eps_div_sqrt_two_pos

/-- The tube is thin. -/
theorem tubeRadius_lt : tubeRadius < π / 13 := eps_div_sqrt_two_lt

/-- The bound `cos (13 r / 2)` on the real part of the disc coordinate in the exterior of the
trefoil, with `r` the radius of the tube. -/
def cut : ℝ := cos (13 / 2 * tubeRadius)

/-- The bound on the real part is positive. -/
theorem cut_pos : 0 < cut := by
  have h1 := tubeRadius_pos
  have h2 := tubeRadius_lt
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

/-- The bound on the real part is less than the radius of the disc. -/
theorem cut_lt_one : cut < 1 := by
  have h1 := tubeRadius_pos
  have h2 := tubeRadius_lt
  rw [← cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) (by linarith)

/-- The distance `2/13 arccos (cut / y)` from the trefoil, along the Clifford torus, at which the
line `re w = cut` meets the circle `|w| = y`; it is `0` for `y ≤ cut`. -/
def gap (y : ℝ) : ℝ := 2 / 13 * arccos (cut / max cut y)

/-- The depth below the Clifford torus of the image of the circle `|w| = y`, chosen so that the line
`re w = cut` goes to the boundary of the tube. -/
def depth (y : ℝ) : ℝ := √(tubeRadius ^ 2 - gap y ^ 2)

/-- The factor by which the disc is stretched along the circle `|w| = y`: this circle goes to the
depth `depth y`, and inside the circle `|w| = cut` the factor is constant. -/
def stretch (y : ℝ) : ℝ := √2 * cos (π / 4 + depth y) / max cut y

/-- The denominators in `gap` and `stretch` are positive. -/
theorem max_pos (y : ℝ) : 0 < max cut y := lt_max_of_lt_left cut_pos

/-- The distance along the Clifford torus depends continuously on the radius. -/
theorem continuous_gap : Continuous gap := by
  unfold gap
  exact continuous_const.mul (Real.continuous_arccos.comp
    (continuous_const.div (by fun_prop) fun y => (max_pos y).ne'))

/-- The depth depends continuously on the radius. -/
theorem continuous_depth : Continuous depth := by
  unfold depth
  have := continuous_gap
  fun_prop

/-- The factor depends continuously on the radius. -/
theorem continuous_stretch : Continuous stretch := by
  unfold stretch
  have := continuous_depth
  exact (by fun_prop : Continuous fun y => √2 * cos (π / 4 + depth y)).div (by fun_prop)
    fun y => (max_pos y).ne'

/-- The distance along the Clifford torus is not negative. -/
theorem gap_nonneg (y : ℝ) : 0 ≤ gap y := mul_nonneg (by norm_num) (arccos_nonneg _)

/-- The distance along the Clifford torus is at most the radius of the tube. -/
theorem gap_le {y : ℝ} (hy : y ≤ 1) : gap y ≤ tubeRadius := by
  have h1 := tubeRadius_pos
  have h2 := tubeRadius_lt
  have h3 : arccos (cut / max cut y) ≤ 13 / 2 * tubeRadius := by
    rw [← Real.arccos_cos (x := 13 / 2 * tubeRadius) (by positivity) (by linarith [pi_pos])]
    refine Real.arccos_le_arccos ?_
    rw [le_div_iff₀ (max_pos y)]
    exact mul_le_of_le_one_right cut_pos.le (max_le cut_lt_one.le hy)
  unfold gap
  linarith

/-- The depth is not negative. -/
theorem depth_nonneg (y : ℝ) : 0 ≤ depth y := Real.sqrt_nonneg _

/-- The depth is at most the radius of the tube. -/
theorem depth_le (y : ℝ) : depth y ≤ tubeRadius := by
  unfold depth
  rw [Real.sqrt_le_left tubeRadius_pos.le]
  linarith [sq_nonneg (gap y)]

/-- The depth and the distance along the Clifford torus belong to a point on the boundary of the
tube. -/
theorem depth_sq {y : ℝ} (hy : y ≤ 1) : depth y ^ 2 + gap y ^ 2 = tubeRadius ^ 2 := by
  have h := gap_le hy
  have h0 := gap_nonneg y
  unfold depth
  rw [Real.sq_sqrt (by nlinarith [tubeRadius_pos])]
  ring

/-- Up to the radius `cut` the depth is the radius of the tube. -/
theorem depth_of_le {y : ℝ} (hy : y ≤ cut) : depth y = tubeRadius := by
  have h : gap y = 0 := by
    unfold gap
    rw [max_eq_left hy, div_self cut_pos.ne', arccos_one, mul_zero]
  unfold depth
  rw [h, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq tubeRadius_pos.le]

/-- At the boundary of the disc the distance along the Clifford torus is the radius of the tube. -/
theorem gap_one : gap 1 = tubeRadius := by
  unfold gap cut
  have h1 := tubeRadius_pos
  have h2 := tubeRadius_lt
  have h3 : max (cos (13 / 2 * tubeRadius)) 1 = 1 := max_eq_right (Real.cos_le_one _)
  rw [h3, div_one, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
  ring

/-- The boundary of the disc goes to the Clifford torus. -/
theorem depth_one : depth 1 = 0 := by
  unfold depth
  rw [gap_one, sub_self, Real.sqrt_zero]

/-- The depth stays above the core of the solid torus. -/
theorem cos_depth_pos (y : ℝ) : 0 < cos (π / 4 + depth y) := by
  have h := depth_le y
  have h0 := depth_nonneg y
  have h2 := tubeRadius_lt
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- The factor is positive. -/
theorem stretch_pos (y : ℝ) : 0 < stretch y :=
  div_pos (mul_pos (by positivity) (cos_depth_pos y)) (max_pos y)

/-- The boundary of the disc is not stretched. -/
theorem stretch_one : stretch 1 = 1 := by
  unfold stretch
  rw [depth_one, add_zero, max_eq_right cut_lt_one.le, cos_pi_div_four, div_one]
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- The distance along the Clifford torus grows with the radius. -/
theorem gap_le_gap {y y' : ℝ} (h : y ≤ y') : gap y ≤ gap y' := by
  unfold gap
  have h1 : arccos (cut / max cut y) ≤ arccos (cut / max cut y') :=
    Real.arccos_le_arccos (div_le_div_of_nonneg_left cut_pos.le (max_pos y) (max_le_max_left _ h))
  linarith

/-- The depth falls with the radius. -/
theorem depth_le_depth {y y' : ℝ} (h : y ≤ y') : depth y' ≤ depth y := by
  unfold depth
  refine Real.sqrt_le_sqrt ?_
  have h1 := gap_le_gap h
  nlinarith [gap_nonneg y]

/-- From the radius `cut` on the distance along the Clifford torus grows strictly. -/
theorem gap_lt_gap {y y' : ℝ} (hy : cut ≤ y) (h : y < y') : gap y < gap y' := by
  unfold gap
  have hy' : cut ≤ y' := hy.trans h.le
  have hp : 0 < y := cut_pos.trans_le hy
  have hp' : 0 < y' := cut_pos.trans_le hy'
  have h1 : arccos (cut / max cut y) < arccos (cut / max cut y') := by
    rw [max_eq_right hy, max_eq_right hy']
    refine Real.strictAntiOn_arccos ⟨?_, ?_⟩ ⟨?_, ?_⟩ (div_lt_div_of_pos_left cut_pos hp h)
    · have := div_nonneg cut_pos.le hp'.le; linarith
    · exact (div_le_one hp').2 hy'
    · have := div_nonneg cut_pos.le hp.le; linarith
    · exact (div_le_one hp).2 hy
  linarith

/-- Stretching the disc is strictly increasing in the radius. -/
theorem strictMonoOn_profile : StrictMonoOn (fun y => stretch y * y) (Icc 0 1) := by
  intro y hy y' hy' h
  show stretch y * y < stretch y' * y'
  have hcos : ∀ {a b : ℝ}, depth b ≤ depth a → cos (π / 4 + depth a) ≤ cos (π / 4 + depth b) := by
    intro a b hab
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ (by linarith)
    · linarith [depth_nonneg b, pi_pos]
    · linarith [depth_le a, tubeRadius_lt, pi_pos]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsplit : ∀ y, stretch y * y = √2 * (cos (π / 4 + depth y) * (y / max cut y)) := fun y => by
    unfold stretch; ring
  rw [hsplit, hsplit]
  refine mul_lt_mul_of_pos_left ?_ h2
  by_cases hc : y < cut
  · have h3 : y / max cut y < y' / max cut y' := by
      rw [max_eq_left hc.le]
      by_cases hc' : y' < cut
      · rw [max_eq_left hc'.le]
        exact div_lt_div_of_pos_right h cut_pos
      · rw [max_eq_right (not_lt.1 hc'), div_self (hy.1.trans_lt h).ne', div_lt_one cut_pos]
        exact hc
    exact mul_lt_mul' (hcos (depth_le_depth h.le)) h3 (div_nonneg hy.1 (max_pos y).le)
      (cos_depth_pos y')
  · have hc := not_lt.1 hc
    have hp : 0 < y := cut_pos.trans_le hc
    rw [max_eq_right hc, max_eq_right (hc.trans h.le), div_self hp.ne', div_self (hp.trans h).ne',
      mul_one, mul_one]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [depth_nonneg y', pi_pos])
      (by linarith [depth_le y, tubeRadius_lt, pi_pos]) ?_
    have h3 := gap_lt_gap hc h
    have h4 := depth_sq hy.2
    have h5 := depth_sq hy'.2
    have h6 : depth y' ^ 2 < depth y ^ 2 := by nlinarith [gap_nonneg y]
    have := lt_of_pow_lt_pow_left₀ 2 (depth_nonneg y) h6
    linarith

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- The points of the disc have norm at most `1`. -/
theorem norm_le_one (w : Disc) : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2

/-- The norm of a stretched point. -/
theorem norm_stretch_mul (w : ℂ) : ‖(stretch ‖w‖ : ℂ) * w‖ = stretch ‖w‖ * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stretch_pos _).le]

/-- A stretched point stays in the disc. -/
theorem stretch_mul_le_one {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stretch y * y ≤ 1 := by
  have h := strictMonoOn_profile.monotoneOn hy ⟨zero_le_one, le_rfl⟩ hy.2
  simpa [stretch_one] using h

/-- The map from `D² × S¹` to the 3-sphere that sends `(w, u)` to the point with first coordinate
`ρ w u³ / √2`, for the factor `ρ = stretch |w|`, and with second coordinate a positive multiple
of `u²`. -/
def fold (p : Disc × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Complex.cliffordInner (⟨(stretch ‖(p.1 : ℂ)‖ : ℂ) * p.1 * (p.2 : ℂ) ^ 3, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one,
      norm_stretch_mul]
    exact stretch_mul_le_one ⟨norm_nonneg _, norm_le_one p.1⟩⟩, p.2 ^ 2)

/-- The map from `D² × S¹` to the 3-sphere is continuous. -/
theorem continuous_fold : Continuous fold := by
  unfold fold
  refine Complex.continuous_cliffordInner.comp (Continuous.prodMk ?_ (by fun_prop))
  refine Continuous.subtype_mk ?_ _
  have := continuous_stretch
  fun_prop

/-- Stretching the disc is injective. -/
theorem stretch_mul_injective {w w' : Disc}
    (h : (stretch ‖(w : ℂ)‖ : ℂ) * w = (stretch ‖(w' : ℂ)‖ : ℂ) * w') : w = w' := by
  have h1 : ‖(w : ℂ)‖ = ‖(w' : ℂ)‖ := by
    refine strictMonoOn_profile.injOn ⟨norm_nonneg _, norm_le_one w⟩
      ⟨norm_nonneg _, norm_le_one w'⟩ ?_
    show stretch ‖(w : ℂ)‖ * ‖(w : ℂ)‖ = stretch ‖(w' : ℂ)‖ * ‖(w' : ℂ)‖
    rw [← norm_stretch_mul, ← norm_stretch_mul, h]
  rw [h1] at h
  have h2 : ((stretch ‖(w' : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (stretch_pos _).ne'
  exact Subtype.ext (mul_left_cancel₀ h2 h)

/-- Two points of the circle with the same square are equal or opposite. -/
theorem sq_eq_sq_circle {u v : Circle} (h : u ^ 2 = v ^ 2) : u = v ∨ u = -v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (congrArg (Subtype.val : Circle → ℂ) h) with h1 | h1
  · exact Or.inl (Circle.ext h1)
  · exact Or.inr (Circle.ext h1)

/-- **The map from `D² × S¹` takes the same value at `(w, u)` and `(-w, -u)` only.** -/
theorem fold_eq_iff {w w' : Disc} {u u' : Circle} :
    fold (w, u) = fold (w', u') ↔ (w' = w ∧ u' = u) ∨ (w' = -w ∧ u' = -u) := by
  constructor
  · intro h
    have h1 := Complex.cliffordInner_injective h
    have h2 : u' ^ 2 = u ^ 2 := (congrArg Prod.snd h1).symm
    have h3 : (stretch ‖(w : ℂ)‖ : ℂ) * w * (u : ℂ) ^ 3 =
        (stretch ‖(w' : ℂ)‖ : ℂ) * w' * (u' : ℂ) ^ 3 :=
      congrArg (fun q : Disc × Circle => (q.1 : ℂ)) h1
    rcases sq_eq_sq_circle h2 with rfl | rfl
    · exact Or.inl ⟨(stretch_mul_injective (mul_right_cancel₀ (pow_ne_zero 3 (Circle.coe_ne_zero _))
        h3)).symm, rfl⟩
    · refine Or.inr ⟨?_, rfl⟩
      have h4 : (stretch ‖((-w : Disc) : ℂ)‖ : ℂ) * ((-w : Disc) : ℂ) =
          (stretch ‖(w' : ℂ)‖ : ℂ) * w' := by
        refine mul_right_cancel₀ (pow_ne_zero 3 (Circle.coe_ne_zero (-u))) ?_
        rw [← h3]
        simp
        ring
      exact (stretch_mul_injective h4).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · unfold fold
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp
        ring
      · simp

/-- Stretching the disc is onto the disc. -/
theorem exists_stretch_eq (z : Disc) : ∃ w : Disc, (stretch ‖(w : ℂ)‖ : ℂ) * w = z := by
  rcases eq_or_ne (z : ℂ) 0 with hz | hz
  · exact ⟨⟨0, by simp⟩, by simp [hz]⟩
  · have hc : ContinuousOn (fun y => stretch y * y) (Icc (0 : ℝ) 1) :=
      (continuous_stretch.mul continuous_id).continuousOn
    have hm : ‖(z : ℂ)‖ ∈ Icc (stretch 0 * 0) (stretch 1 * 1) := by
      rw [mul_zero, stretch_one, mul_one]
      exact ⟨norm_nonneg _, norm_le_one z⟩
    obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc zero_le_one hc hm
    have hz' : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hn : ‖((y / ‖(z : ℂ)‖ : ℝ) : ℂ) * z‖ = y := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hy.1 (norm_nonneg _)),
        div_mul_cancel₀ _ hz']
    refine ⟨⟨((y / ‖(z : ℂ)‖ : ℝ) : ℂ) * z, mem_closedBall_zero_iff.2 (hn.trans_le hy.2)⟩, ?_⟩
    show (stretch ‖((y / ‖(z : ℂ)‖ : ℝ) : ℂ) * z‖ : ℂ) * (((y / ‖(z : ℂ)‖ : ℝ) : ℂ) * z) = z
    rw [hn, ← mul_assoc, ← Complex.ofReal_mul, ← mul_div_assoc]
    have : stretch y * y / ‖(z : ℂ)‖ = 1 := by
      rw [div_eq_one_iff_eq hz']
      exact hyz
    rw [this, Complex.ofReal_one, one_mul]

/-- The first coordinate of a point of the inner solid torus has squared modulus `|q|² / 2`. -/
theorem cliffordInner_sq_add_sq (q : Disc × Circle) :
    (Complex.cliffordInner q).1 0 ^ 2 + (Complex.cliffordInner q).1 1 ^ 2 =
      ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
  have h : ((q.1 : ℂ) / ((√2 : ℝ) : ℂ)).re ^ 2 + ((q.1 : ℂ) / ((√2 : ℝ) : ℂ)).im ^ 2 =
      ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
    have h1 : ‖(q.1 : ℂ) / ((√2 : ℝ) : ℂ)‖ ^ 2 = ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact h

/-- The first coordinate of a point of the outer solid torus has squared modulus `1 - |q|² / 2`. -/
theorem cliffordOuter_sq_add_sq (q : Disc × Circle) :
    (Complex.cliffordOuter q).1 0 ^ 2 + (Complex.cliffordOuter q).1 1 ^ 2 =
      1 - ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
  have h : (((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ)).re ^ 2 +
      (((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ)).im ^ 2 = 1 - ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
    have h1 : ‖((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ)‖ ^ 2 =
        1 - ‖(q.1 : ℂ)‖ ^ 2 / 2 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
        Complex.cliffordRadius_sq]
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact h

/-- The squared modulus of the first coordinate of `fold (w, u)`. -/
theorem fold_sq_add_sq (p : Disc × Circle) :
    (fold p).1 0 ^ 2 + (fold p).1 1 ^ 2 = (stretch ‖(p.1 : ℂ)‖ * ‖(p.1 : ℂ)‖) ^ 2 / 2 := by
  unfold fold
  rw [cliffordInner_sq_add_sq]
  simp only
  rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, norm_stretch_mul]

/-- **The map from `D² × S¹` is onto the solid torus `|z₁| ≤ |z₂|`.** -/
theorem exists_fold_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2) : ∃ p, fold p = x := by
  obtain ⟨q, rfl⟩ : ∃ q, Complex.cliffordInner q = x := by
    rcases (Complex.range_cliffordInner_union.ge (mem_univ x)) with ⟨q, hq⟩ | ⟨q, rfl⟩
    · exact ⟨q, hq⟩
    · rw [cliffordOuter_sq_add_sq] at hx
      have h1 : ‖(q.1 : ℂ)‖ = 1 := by
        have h2 := norm_le_one q.1
        nlinarith [norm_nonneg (q.1 : ℂ)]
      exact ⟨(⟨q.2, mem_closedBall_zero_iff.2 (Circle.norm_coe q.2).le⟩,
        ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩), Complex.cliffordInner_eq_cliffordOuter_iff.2
          ⟨Circle.norm_coe q.2, rfl, rfl⟩⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective q.2
  have hu : Circle.exp (t / 2) ^ 2 = q.2 := by
    rw [← ht, sq, ← Circle.exp_add, add_halves]
  have hn : ‖(q.1 : ℂ) * ((Circle.exp (t / 2))⁻¹ : Circle) ^ 3‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
    exact norm_le_one q.1
  obtain ⟨w, hw⟩ := exists_stretch_eq ⟨_, mem_closedBall_zero_iff.2 hn⟩
  refine ⟨(w, Circle.exp (t / 2)), congrArg Complex.cliffordInner (Prod.ext (Subtype.ext ?_) hu)⟩
  show (stretch ‖(w : ℂ)‖ : ℂ) * w * (Circle.exp (t / 2) : ℂ) ^ 3 = q.1
  rw [hw, mul_assoc, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow, mul_one]

/-- The point of the inner solid torus with given moduli and arguments of its two coordinates. -/
theorem coe_cliffordInner_eq_torusPoint {q : Disc × Circle} {r₁ r₂ θ ψ : ℝ}
    (h1 : (q.1 : ℂ) / ((√2 : ℝ) : ℂ) = r₁ * Complex.exp (θ * Complex.I))
    (h2 : q.2 = Circle.exp ψ) (h : r₁ ^ 2 + r₂ ^ 2 = 1) (hr : 0 ≤ r₂) :
    (Complex.cliffordInner q : EuclideanSpace ℝ (Fin 4)) = torusPoint r₁ r₂ θ ψ := by
  have hn : Complex.cliffordRadius q.1 = r₂ := by
    refine (sq_eq_sq₀ (Complex.cliffordRadius_pos q.1).le hr).1 ?_
    have h3 := congrArg (fun z => ‖z‖ ^ 2) h1
    simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one, div_pow, sq_abs, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at h3
    rw [Complex.cliffordRadius_sq]
    linarith
  have h4 : ((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ) =
      r₂ * Complex.exp (ψ * Complex.I) := by rw [hn, h2, Circle.coe_exp]
  rw [euclidean_four_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((q.1 : ℂ) / ((√2 : ℝ) : ℂ)).re = r₁ * cos θ
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · show ((q.1 : ℂ) / ((√2 : ℝ) : ℂ)).im = r₁ * sin θ
    rw [h1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  · show (((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ)).re = r₂ * cos ψ
    rw [h4, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · show (((Complex.cliffordRadius q.1 : ℝ) : ℂ) * (q.2 : ℂ)).im = r₂ * sin ψ
    rw [h4, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The polar coordinates near the trefoil of the point `fold (w, u)`, in terms of the argument `φ`
of `w` and the depth `d`. -/
theorem coe_fold_eq_polar {w : Disc} {y φ β d : ℝ} (hy : 0 ≤ y)
    (hw : (w : ℂ) = y * Complex.exp (φ * Complex.I)) (hd : cos (π / 4 + d) = stretch y * y / √2)
    (hd' : 0 ≤ sin (π / 4 + d)) :
    (fold (w, Circle.exp β) : EuclideanSpace ℝ (Fin 4)) =
      polar 2 3 (β + 3 * φ / 13, ⟨-(2 * φ / 13), -d⟩) := by
  have hn : ‖(w : ℂ)‖ = y := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hy]
  have hpol : polar 2 3 (β + 3 * φ / 13, ⟨-(2 * φ / 13), -d⟩) =
      torusPoint (cos (π / 4 + d)) (sin (π / 4 + d)) (3 * β + φ) (2 * β) := by
    unfold polar
    simp only [sub_neg_eq_add]
    congr 1 <;> push_cast <;> ring
  rw [hpol]
  refine coe_cliffordInner_eq_torusPoint ?_ ?_ (Real.cos_sq_add_sin_sq _) hd'
  · show (stretch ‖(w : ℂ)‖ : ℂ) * w * (Circle.exp β : ℂ) ^ 3 / ((√2 : ℝ) : ℂ) = _
    rw [hn, hw, Circle.coe_exp, ← Complex.exp_nat_mul, hd]
    push_cast
    rw [show (3 * (β : ℂ) + φ) * Complex.I = φ * Complex.I + 3 * (β * Complex.I) by ring,
      Complex.exp_add]
    ring
  · show Circle.exp β ^ 2 = Circle.exp (2 * β)
    rw [sq, ← Circle.exp_add, two_mul]

/-- From the radius `cut` on the stretched circle lies at the depth `depth y`. -/
theorem stretch_mul_eq {y : ℝ} (hy : cut ≤ y) : stretch y * y / √2 = cos (π / 4 + depth y) := by
  have h : y ≠ 0 := (cut_pos.trans_le hy).ne'
  unfold stretch
  rw [max_eq_right hy]
  field_simp

/-- The stretched circle of radius `y` lies at some depth `d` below the Clifford torus, which is
`depth y` for `cut ≤ y` and at least the radius of the tube otherwise. -/
theorem exists_depth {y : ℝ} (h0 : 0 < y) :
    ∃ d, 0 ≤ d ∧ d < π / 4 ∧ cos (π / 4 + d) = stretch y * y / √2 ∧
      (y ≤ cut → tubeRadius ≤ d) ∧ (cut ≤ y → d = depth y) := by
  have hr := tubeRadius_lt
  have hr0 := tubeRadius_pos
  have hπ := pi_pos
  by_cases hy : cut ≤ y
  · refine ⟨depth y, depth_nonneg y, by linarith [depth_le y], (stretch_mul_eq hy).symm,
      fun h => ?_, fun _ => rfl⟩
    rw [depth_of_le h]
  · have hy' := not_le.1 hy
    have h2 : stretch y * y / √2 = cos (π / 4 + tubeRadius) * (y / cut) := by
      unfold stretch
      rw [max_eq_left hy'.le, depth_of_le hy'.le]
      field_simp
    have hc : 0 < cos (π / 4 + tubeRadius) := by
      rw [← depth_of_le hy'.le]
      exact cos_depth_pos y
    have h3 : 0 < stretch y * y / √2 := div_pos (mul_pos (stretch_pos y) h0) (by positivity)
    have h4 : stretch y * y / √2 ≤ cos (π / 4 + tubeRadius) := by
      rw [h2]
      exact mul_le_of_le_one_right hc.le ((div_le_one cut_pos).2 hy'.le)
    have h5 : π / 4 + tubeRadius ≤ arccos (stretch y * y / √2) := by
      rw [← Real.arccos_cos (x := π / 4 + tubeRadius) (by linarith) (by linarith)]
      exact Real.arccos_le_arccos h4
    refine ⟨arccos (stretch y * y / √2) - π / 4, by linarith, ?_, ?_, fun _ => by linarith,
      fun h => absurd h hy⟩
    · have := Real.arccos_lt_pi_div_two.2 h3
      linarith
    · rw [add_sub_cancel, Real.cos_arccos (by linarith) (h4.trans (Real.cos_le_one _))]

/-- The squared distance from a strand of the trefoil in polar coordinates. -/
theorem norm_sub_sq (φ d : ℝ) (j : ℤ) :
    ‖(⟨-(2 * φ / 13), -d⟩ : ℂ) - ((j * (2 * π / 13) : ℝ) : ℂ)‖ ^ 2 =
      (2 / 13 * |φ + j * π|) ^ 2 + d ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
  simp
  ring

/-- The points of `D² × S¹` off the core that go to the exterior of the trefoil. -/
theorem fold_mem_exterior_iff_of_ne (h : Int.gcd 2 3 = 1) (k : ℤ) {w : Disc} (hw : (w : ℂ) ≠ 0)
    (u : Circle) : fold (w, u) ∈ (tube 2 3 h k).exterior ↔ |(w : ℂ).re| ≤ cut := by
  have hr0 := tubeRadius_pos
  have hπ := pi_pos
  obtain ⟨β, rfl⟩ := Circle.exp_surjective u
  have hy : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 hw
  have hy1 := norm_le_one w
  set y := ‖(w : ℂ)‖ with hyd
  set φ := Complex.arg (w : ℂ) with hφ
  have hre : |(w : ℂ).re| = y * |cos φ| := by
    rw [hφ, Complex.cos_arg hw, abs_div, abs_norm, ← hyd]
    field_simp
  obtain ⟨d, hd0, hd1, hd, hle, hge⟩ := exists_depth hy
  have hd' : 0 ≤ sin (π / 4 + d) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hwe : (w : ℂ) = y * Complex.exp (φ * Complex.I) := (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [polar_mem_exterior_iff h k _ (t := β + 3 * φ / 13) (z := ⟨-(2 * φ / 13), -d⟩)
    (by simpa [abs_of_nonneg hd0] using hd1) (coe_fold_eq_polar hy.le hwe hd hd')]
  have key : ∀ j : ℤ, eps 2 3 / √2 ≤ ‖(⟨-(2 * φ / 13), -d⟩ : ℂ) - ((j * (2 * π / 13) : ℝ) : ℂ)‖ ↔
      tubeRadius ^ 2 ≤ (2 / 13 * |φ + j * π|) ^ 2 + d ^ 2 := fun j => by
    rw [← norm_sub_sq]
    exact (sq_le_sq₀ tubeRadius_pos.le (norm_nonneg _)).symm
  simp only [key]
  have hcos : ∀ j : ℤ, |cos (φ + j * π)| = |cos φ| := fun j => by
    rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hre]
  constructor
  · intro hall
    by_contra hlt
    rw [not_le] at hlt
    have hcy : cut ≤ y := hlt.le.trans (mul_le_of_le_one_right hy.le (Real.abs_cos_le_one _))
    -- bring the angle to the interval from `-π/2` to `π/2`
    set j : ℤ := -round (φ / π) with hj
    have hψ : |φ + j * π| ≤ π / 2 := by
      have h1 := abs_sub_round (φ / π)
      have h2 : φ + j * π = (φ / π - round (φ / π)) * π := by
        rw [hj]
        push_cast
        field_simp
        ring
      rw [h2, abs_mul, abs_of_pos hπ]
      nlinarith
    have h3 : cut / max cut y < cos |φ + j * π| := by
      rw [max_eq_right hcy, div_lt_iff₀ hy, Real.cos_abs, mul_comm]
      have h4 : 0 ≤ cos (φ + j * π) := by
        rw [← Real.cos_abs]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg (φ + j * π)]) hψ
      rw [← abs_of_nonneg h4, hcos j]
      exact hlt
    have h5 : |φ + j * π| < arccos (cut / max cut y) := by
      rw [← Real.arccos_cos (abs_nonneg (φ + j * π)) (by linarith)]
      refine Real.arccos_lt_arccos ?_ h3 (Real.cos_le_one _)
      have := div_nonneg cut_pos.le (max_pos y).le
      linarith
    have h6 := hall j
    rw [hge hcy, ← depth_sq hy1] at h6
    have h7 : 2 / 13 * |φ + j * π| < gap y := by
      unfold gap
      linarith
    have h8 := pow_lt_pow_left₀ h7 (by positivity) two_ne_zero
    linarith
  · intro hle' j
    by_cases hcy : y ≤ cut
    · have h1 := pow_le_pow_left₀ hr0.le (hle hcy) 2
      linarith [sq_nonneg (2 / 13 * |φ + j * π|)]
    · have hcy' := (not_le.1 hcy).le
      rw [hge hcy', ← depth_sq hy1]
      have h2 : gap y ≤ 2 / 13 * |φ + j * π| := by
        unfold gap
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hψ : |φ + j * π| ≤ π
        · rw [← Real.arccos_cos (abs_nonneg (φ + j * π)) hψ]
          refine Real.arccos_le_arccos ?_
          rw [Real.cos_abs, max_eq_right hcy', le_div_iff₀ hy, mul_comm]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hy.le) hle'
          rw [← hcos j]
          exact le_abs_self _
        · exact (Real.arccos_le_pi _).trans (not_le.1 hψ).le
      have h3 := pow_le_pow_left₀ (gap_nonneg y) h2 2
      linarith

/-- The core `z₁ = 0` of the solid torus lies in the exterior of the trefoil. -/
theorem mem_exterior_of_eq_zero (h : Int.gcd 2 3 = 1) (k : ℤ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ^ 2 + x.1 1 ^ 2 = 0) :
    x ∈ (tube 2 3 h k).exterior := by
  intro hopen
  obtain ⟨i, ⟨t, w⟩, -, hT⟩ := mem_iUnion.1 hopen
  have h1 := polar_sq_add_sq 2 3 t (bend 2 3 k (t, w))
  rw [← tubeFun_eq_polar 2 3 k (t, w), ← coe_tube 2 3 h k i (t, w), hT, hx] at h1
  have h2 := abs_lt.1 (abs_im_bend_lt 2 3 k (t, w))
  have h3 := eps_le_half 2 3
  have h4 := Real.two_le_pi
  have h5 : sin (-(π / 2)) < sin (2 * (bend 2 3 k (t, w)).im) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by linarith) (by linarith)
  rw [Real.sin_neg, Real.sin_pi_div_two] at h5
  linarith

/-- **The points of `D² × S¹` that go to the exterior of the trefoil** are those with
`|re w| ≤ cut`. -/
theorem fold_mem_exterior_iff (h : Int.gcd 2 3 = 1) (k : ℤ) (w : Disc) (u : Circle) :
    fold (w, u) ∈ (tube 2 3 h k).exterior ↔ |(w : ℂ).re| ≤ cut := by
  by_cases hw : (w : ℂ) = 0
  · refine iff_of_true (mem_exterior_of_eq_zero h k ?_) ?_
    · rw [fold_sq_add_sq]
      simp [hw]
    · rw [hw, Complex.zero_re, abs_zero]
      exact cut_pos.le
  · exact fold_mem_exterior_iff_of_ne h k hw u

end Knot.TrefoilBand
