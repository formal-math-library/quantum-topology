/-
The framed tangle of nested cups in a tube.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesTube
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# The framed tangle of nested cups in a tube

The parallel strands in the bottom of a U-shaped tube are nested cups with the blackboard framing.

## Main definitions

* `FurtherTheorems.SLnInjective.cupCurve`: the curve of a cup.
* `FurtherTheorems.SLnInjective.cupTangle`: the framed tangle of nested cups.

## Main results

* `FurtherTheorems.SLnInjective.tanglePicture_cupTangle`: its picture.
-/

open scoped Manifold ContDiff
open Set Skein WebPicture TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-! ### The curve of a cup -/

/-- A line in the U-shaped tube at the distance `u` from its middle, in the plane of the pictures of
tangles.  It runs from the right to the left if `e = 1` and from the left to the right if
`e = -1`. -/
def cupCurve (e u t : ℝ) : ℝ × ℝ × ℝ :=
  (2 - e * u * tubeSide t, 0, 1 / 2 + (t * tubeSide t - u * (1 - tubeSide t ^ 2)) / 16)

/-- The side of the tube is smooth. -/
theorem contDiff_tubeSide : ContDiff ℝ ∞ tubeSide :=
  SLnCounit.contDiff_bendSide _

/-- The side of the tube has a derivative. -/
theorem hasDerivAt_tubeSide (t : ℝ) : HasDerivAt tubeSide (deriv tubeSide t) t :=
  (contDiff_tubeSide.differentiable (by simp) t).hasDerivAt

/-- The sign of the side of the tube. -/
theorem tubeSide_sign : tubeSide 0 = 0 ∧ (∀ t, 0 < t → 0 < tubeSide t) ∧
    ∀ t, t < 0 → tubeSide t < 0 :=
  SLnCounit.bendSide_sign (by norm_num)

/-- The side of the tube does not decrease. -/
theorem deriv_tubeSide_nonneg (t : ℝ) : 0 ≤ deriv tubeSide t :=
  SLnCounit.deriv_bendSide_nonneg (by norm_num) t

/-- The side of the tube is monotone. -/
theorem monotone_tubeSide : Monotone tubeSide :=
  monotone_of_deriv_nonneg (contDiff_tubeSide.differentiable (by simp)) deriv_tubeSide_nonneg

/-- From `1/2` on the side of the tube is `1`. -/
theorem tubeSide_of_le {t : ℝ} (h : 1 / 2 ≤ t) : tubeSide t = 1 :=
  SLnCounit.bendSide_of_le (by norm_num) h

/-- Up to `-1/2` the side of the tube is `-1`. -/
theorem tubeSide_of_le_neg {t : ℝ} (h : t ≤ -(1 / 2)) : tubeSide t = -1 :=
  SLnCounit.bendSide_of_le_neg (by norm_num) h

/-- The side of the tube lies between `-1` and `1`. -/
theorem abs_tubeSide_le_one (t : ℝ) : |tubeSide t| ≤ 1 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← tubeSide_of_le_neg (min_le_right t (-(1 / 2)))]
    exact monotone_tubeSide (min_le_left _ _)
  · rw [← tubeSide_of_le (le_max_right t (1 / 2))]
    exact monotone_tubeSide (le_max_left _ _)

/-- The side of the tube has the sign of the parameter. -/
theorem mul_tubeSide_nonneg (t : ℝ) : 0 ≤ t * tubeSide t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (mul_pos_of_neg_of_neg h (tubeSide_sign.2.2 t h)).le
  · simp
  · exact (mul_pos h (tubeSide_sign.2.1 t h)).le

/-- The velocity of a cup. -/
theorem hasDerivAt_cupCurve (e u t : ℝ) : HasDerivAt (cupCurve e u)
    (-(e * u * deriv tubeSide t), 0,
      (tubeSide t + t * deriv tubeSide t + 2 * u * tubeSide t * deriv tubeSide t) / 16) t := by
  have h := hasDerivAt_tubeSide t
  have h1 : HasDerivAt (fun t => 2 - e * u * tubeSide t) (-(e * u * deriv tubeSide t)) t :=
    (h.const_mul (e * u)).const_sub 2
  have h2 : HasDerivAt (fun t => 1 / 2 + (t * tubeSide t - u * (1 - tubeSide t ^ 2)) / 16)
      ((tubeSide t + t * deriv tubeSide t + 2 * u * tubeSide t * deriv tubeSide t) / 16) t := by
    refine (((((hasDerivAt_id t).mul h).sub (((h.pow 2).const_sub 1).const_mul u)).div_const
      16).const_add (1 / 2)).congr_deriv ?_
    simp
    ring
  exact h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h2)

/-- A cup descends before its minimum and rises after it. -/
theorem mul_height_cupCurve_pos (e : ℝ) {u t : ℝ} (hu : 0 < u) (ht : t ≠ 0) :
    0 < t * (deriv (cupCurve e u) t).2.2 := by
  rw [(hasDerivAt_cupCurve e u t).deriv]
  have h0 := deriv_tubeSide_nonneg t
  have h1 : 0 < t * tubeSide t := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact mul_pos_of_neg_of_neg h (tubeSide_sign.2.2 t h)
    · exact mul_pos h (tubeSide_sign.2.1 t h)
  have h2 := mul_nonneg (sq_nonneg t) h0
  have h3 := mul_nonneg (mul_nonneg hu.le h1.le) h0
  show 0 < t * ((tubeSide t + t * deriv tubeSide t + 2 * u * tubeSide t * deriv tubeSide t) / 16)
  nlinarith

/-- A cup passes every point once. -/
theorem injective_cupCurve {e u : ℝ} (he : e ≠ 0) (hu : 0 < u) :
    Function.Injective (cupCurve e u) := by
  intro t t' h
  have h1 : 2 - e * u * tubeSide t = 2 - e * u * tubeSide t' := congrArg Prod.fst h
  have h2 : 1 / 2 + (t * tubeSide t - u * (1 - tubeSide t ^ 2)) / 16 =
      1 / 2 + (t' * tubeSide t' - u * (1 - tubeSide t' ^ 2)) / 16 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  have h3 : tubeSide t = tubeSide t' :=
    mul_left_cancel₀ (mul_ne_zero he hu.ne') (sub_right_injective h1)
  rw [h3] at h2
  have h4 : t * tubeSide t' = t' * tubeSide t' := by linarith
  rcases eq_or_ne t' 0 with rfl | h0
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((h3.trans tubeSide_sign.1) ▸ tubeSide_sign.2.2 t h).false
    · exact ((h3.trans tubeSide_sign.1) ▸ tubeSide_sign.2.1 t h).false
  · refine mul_right_cancel₀ (b := tubeSide t') ?_ h4
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (tubeSide_sign.2.2 t' h).ne
    · exact (tubeSide_sign.2.1 t' h).ne'

/-- A cup lies inside the cups farther from the middle of the tube. -/
theorem cupCurve_ne {e u u' : ℝ} (he : e ≠ 0) (hu : 0 < u) (hu' : u < u') (t t' : ℝ) :
    cupCurve e u t ≠ cupCurve e u' t' := by
  intro h
  have h1 : 2 - e * u * tubeSide t = 2 - e * u' * tubeSide t' := congrArg Prod.fst h
  have h2 : 1 / 2 + (t * tubeSide t - u * (1 - tubeSide t ^ 2)) / 16 =
      1 / 2 + (t' * tubeSide t' - u' * (1 - tubeSide t' ^ 2)) / 16 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  have h3 : u * tubeSide t = u' * tubeSide t' := mul_left_cancel₀ he (by linarith)
  have h4 : t * tubeSide t + (u * tubeSide t) * tubeSide t - u =
      t' * tubeSide t' + (u * tubeSide t) * tubeSide t' - u' := by
    linear_combination 16 * h2 - tubeSide t' * h3
  have hm : ∀ {a b : ℝ}, tubeSide a < tubeSide b → a < b := fun {a b} h =>
    lt_of_not_ge fun h' => h.not_ge (monotone_tubeSide h')
  rcases lt_trichotomy t' 0 with ht | rfl | ht
  · have h5 := tubeSide_sign.2.2 t' ht
    have h6 : tubeSide t < tubeSide t' := by nlinarith
    have h7 := hm h6
    nlinarith [mul_pos (sub_pos.2 h7) (neg_pos.2 (h6.trans h5)),
      mul_pos (neg_pos.2 ht) (sub_pos.2 h6),
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hu (h6.trans h5)) (sub_neg.2 h6)]
  · rw [tubeSide_sign.1] at h3 h4
    have h5 : tubeSide t = 0 := by
      rw [mul_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left hu.ne'
    rw [h5] at h4
    linarith
  · have h5 := tubeSide_sign.2.1 t' ht
    have h6 : tubeSide t' < tubeSide t := by nlinarith
    have h7 := hm h6
    nlinarith [mul_pos (sub_pos.2 h7) (h5.trans h6), mul_pos ht (sub_pos.2 h6),
      mul_pos (mul_pos hu (h5.trans h6)) (sub_pos.2 h6)]

/-! ### The framed tangle -/

/-- The distance of a strand from the middle of the tube. -/
def cupRadius (n : ℕ) (i : Fin n) : ℝ :=
  1 + strandPos n i / 4

variable {n : ℕ}

/-- The bounds of the distances. -/
theorem cupRadius_mem (i : Fin n) : cupRadius n i ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_strandPos_lt_one i)
  constructor <;> simp only [cupRadius] <;> linarith

/-- The strands are in the order of their distances. -/
theorem strictMono_cupRadius (n : ℕ) : StrictMono (cupRadius n) := fun i j h => by
  have := strandPos_lt h
  simp only [cupRadius]
  linarith

/-- The distances are positive. -/
theorem cupRadius_pos (i : Fin n) : 0 < cupRadius n i :=
  (cupRadius_mem i).1.trans' (by norm_num)

/-- The sign of an orientation is not zero. -/
theorem dirSign_ne_zero (b : Bool) : dirSign b ≠ 0 := by
  cases b <;> norm_num [dirSign]

/-- The sign of an orientation is `1` or `-1`. -/
theorem abs_dirSign (b : Bool) : |dirSign b| = 1 := by
  cases b <;> norm_num [dirSign]

/-- The cups lie between the sides of the box. -/
theorem cupCurve_fst_mem (b : Bool) (i : Fin n) (t : ℝ) :
    (cupCurve (dirSign b) (cupRadius n i) t).1 ∈ Ioo (0 : ℝ) 4 := by
  have h1 : |dirSign b * cupRadius n i * tubeSide t| < 2 := by
    rw [abs_mul, abs_mul, abs_dirSign, one_mul, abs_of_pos (cupRadius_pos i)]
    exact (mul_le_of_le_one_right (cupRadius_pos i).le (abs_tubeSide_le_one t)).trans_lt
      ((cupRadius_mem i).2.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  exact ⟨by simp only [cupCurve]; linarith, by simp only [cupCurve]; linarith⟩

/-- The cups lie between the bottom and the top of the box. -/
theorem cupCurve_height_mem (b : Bool) (i : Fin n) {t : ℝ} (ht : |t| < 2) :
    (cupCurve (dirSign b) (cupRadius n i) t).2.2 ∈ Ioo (0 : ℝ) (5 / 8) := by
  have h1 := mul_tubeSide_nonneg t
  have h2 : t * tubeSide t ≤ |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_tubeSide_le_one t)
  have h3 : tubeSide t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_tubeSide_le_one t)
  have h4 := mul_nonneg (cupRadius_pos i).le (sub_nonneg.2 h3)
  have h5 := mul_nonneg (cupRadius_pos i).le (sq_nonneg (tubeSide t))
  have h6 := (cupRadius_mem i).2
  constructor <;> simp only [cupCurve] <;> nlinarith

/-- After the turn the cups are vertical. -/
theorem cupCurve_of_le (e u : ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    cupCurve e u t = (2 - e * u, 0, 1 / 2 + t / 16) := by
  simp [cupCurve, tubeSide_of_le ht]

/-- Before the turn the cups are vertical. -/
theorem cupCurve_of_le_neg (e u : ℝ) {t : ℝ} (ht : t ≤ -(1 / 2)) :
    cupCurve e u t = (2 + e * u, 0, 1 / 2 - t / 16) := by
  simp [cupCurve, tubeSide_of_le_neg ht]
  ring

/-- A cup moves sideways or up and down. -/
theorem deriv_cupCurve_ne_zero {e u : ℝ} (he : e ≠ 0) (hu : 0 < u) (t : ℝ) :
    deriv (cupCurve e u) t ≠ 0 := by
  intro h
  rcases eq_or_ne t 0 with rfl | ht
  · rw [(hasDerivAt_cupCurve e u 0).deriv] at h
    have h1 : -(e * u * deriv tubeSide 0) = 0 := congrArg Prod.fst h
    have h2 : 0 < deriv tubeSide 0 := SLnCounit.deriv_bendSide_pos (by norm_num)
    exact mul_ne_zero (mul_ne_zero he hu.ne') h2.ne' (neg_eq_zero.1 h1)
  · have := mul_height_cupCurve_pos e hu ht
    rw [h] at this
    simp at this

/-- The curve of a cup is smooth. -/
theorem contDiff_cupCurve (e u : ℝ) : ContDiff ℝ ∞ (cupCurve e u) := by
  have h := contDiff_tubeSide
  exact (contDiff_const.sub (contDiff_const.mul h)).prodMk (contDiff_const.prodMk
    (contDiff_const.add (((contDiff_id.mul h).sub
      (contDiff_const.mul (contDiff_const.sub (h.pow 2)))).div_const 16)))

/-- The arc of a cup, over the unit interval. -/
def cupArc (b : Bool) (i : Fin n) (t : ℝ) : ℝ × ℝ × ℝ :=
  cupCurve (dirSign b) (cupRadius n i) (4 * t - 2)

/-- The velocity of an arc. -/
theorem hasDerivAt_cupArc (b : Bool) (i : Fin n) (t : ℝ) : HasDerivAt (cupArc b i)
    ((4 : ℝ) • deriv (cupCurve (dirSign b) (cupRadius n i)) (4 * t - 2)) t := by
  have h : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul 4).sub_const 2
  exact ((contDiff_cupCurve _ _).differentiable (by simp) _).hasDerivAt.scomp t h

/-- The nested cups in the box of width `4` and height `5/8`. -/
def cupTangle (n : ℕ) (b : Bool) : FramedTangleB n 0 where
  width := 4
  height := 5 / 8
  width_pos := by norm_num
  height_pos := by norm_num
  arc := cupArc b
  circle := fun j => j.elim0
  arc_contDiff i :=
    (contDiff_cupCurve _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := by
    rw [(hasDerivAt_cupArc b i t).deriv]
    exact smul_ne_zero (by norm_num)
      (deriv_cupCurve_ne_zero (dirSign_ne_zero b) (cupRadius_pos i) _)
  circle_deriv_ne_zero j := j.elim0
  arc_injective i j t _ t' _ h := by
    obtain h' | rfl | h' := lt_trichotomy i j
    · exact absurd h (cupCurve_ne (dirSign_ne_zero b) (cupRadius_pos i)
        (strictMono_cupRadius n h') _ _)
    · refine ⟨rfl, ?_⟩
      have := injective_cupCurve (dirSign_ne_zero b) (cupRadius_pos i) h
      linarith
    · exact absurd h.symm (cupCurve_ne (dirSign_ne_zero b) (cupRadius_pos j)
        (strictMono_cupRadius n h') _ _)
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i t ht := by
    have h1 := cupCurve_fst_mem b i (4 * t - 2)
    have h2 := cupCurve_height_mem b i (t := 4 * t - 2)
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨h1.1, h1.2, by norm_num [cupArc, cupCurve], by norm_num [cupArc, cupCurve], h2.1, h2.2⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := by
    have h1 := cupCurve_fst_mem b i (4 * 0 - 2)
    refine ⟨h1.1, h1.2, rfl, Or.inr ?_⟩
    rw [cupArc, cupCurve_of_le_neg _ _ (by norm_num)]
    norm_num
  arc_one_mem i := by
    have h1 := cupCurve_fst_mem b i (4 * 1 - 2)
    refine ⟨h1.1, h1.2, rfl, Or.inr ?_⟩
    rw [cupArc, cupCurve_of_le _ _ (by norm_num)]
    norm_num
  arcFrame _ _ := (0, -1, 0)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent i t _ c h := by
    change _ = c • deriv (cupArc b i) t at h
    rw [(hasDerivAt_cupArc b i t).deriv, (hasDerivAt_cupCurve _ _ _).deriv] at h
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    simp at this
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

/-- The nested cups have the blackboard framing. -/
theorem isBlackboard_cupTangle (b : Bool) : (cupTangle n b).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- Near its ends an arc is vertical. -/
theorem cupArc_ends (b : Bool) (i : Fin n) :
    (∀ t ≤ 3 / 8, cupArc b i t = (2 + dirSign b * cupRadius n i, 0, 5 / 8 - t / 4)) ∧
      ∀ t, 5 / 8 ≤ t → cupArc b i t = (2 - dirSign b * cupRadius n i, 0, 3 / 8 + t / 4) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [cupArc, cupCurve_of_le_neg _ _ (by linarith)]
    ring_nf
  · rw [cupArc, cupCurve_of_le _ _ (by linarith)]
    ring_nf

/-- The velocity near the ends. -/
theorem deriv_cupArc_ends (b : Bool) (i : Fin n) :
    (∀ t < 3 / 8, deriv (cupArc b i) t = (0, 0, -(1 / 4))) ∧
      ∀ t, 5 / 8 < t → deriv (cupArc b i) t = (0, 0, 1 / 4) := by
  have key : ∀ x c r t : ℝ,
      HasDerivAt (fun t => ((x, 0, c + t * r) : ℝ × ℝ × ℝ)) (0, 0, r) t := fun x c r t =>
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      (by simpa using ((hasDerivAt_id t).mul_const r).const_add c))
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · refine HasDerivAt.deriv ((key (2 + dirSign b * cupRadius n i) (5 / 8) (-(1 / 4)) t
      ).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [(cupArc_ends b i).1 s (le_of_lt hs)]
    ring_nf
  · refine HasDerivAt.deriv ((key (2 - dirSign b * cupRadius n i) (3 / 8) (1 / 4) t
      ).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(cupArc_ends b i).2 s (le_of_lt hs)]
    ring_nf

/-- The nested cups have plain ends. -/
theorem isPlain_cupTangle (b : Bool) : IsPlain (cupTangle n b) where
  straight i := by
    show (∃ ε > 0, ∀ t : ℝ, |t| < ε → cupArc b i t = cupArc b i 0 + t • deriv (cupArc b i) 0 ∧
      cupArc b i (1 + t) = cupArc b i 1 + t • deriv (cupArc b i) 1) ∧
        ‖deriv (cupArc b i) 0‖ = ‖deriv (cupArc b i) 1‖
    obtain ⟨h1, h2⟩ := cupArc_ends b i
    obtain ⟨h3, h4⟩ := deriv_cupArc_ends b i
    rw [h3 0 (by norm_num), h4 1 (by norm_num)]
    refine ⟨⟨3 / 8, by norm_num, fun t ht => ?_⟩, by simp [Prod.norm_def]⟩
    obtain ⟨h5, h6⟩ := abs_lt.1 ht
    rw [h1 t h6.le, h1 0 (by norm_num), h2 1 (by norm_num), h2 (1 + t) (by linarith)]
    constructor <;> ext <;> simp <;> ring
  vertical i := ⟨1 / 4, by norm_num, fun t ht => by
    show (deriv (cupArc b i) t).1 = 0 ∧ (deriv (cupArc b i) t).2.1 = 0
    rcases ht with ht | ht
    · rw [(deriv_cupArc_ends b i).1 t (ht.2.trans_lt (by norm_num))]
      exact ⟨rfl, rfl⟩
    · rw [(deriv_cupArc_ends b i).2 t (lt_of_lt_of_le (by norm_num) ht.1)]
      exact ⟨rfl, rfl⟩⟩
  blackboard := (isBlackboard_cupTangle b).hasBlackboardEnds

/-! ### The picture -/

/-- The oriented framed points of arcs with the blackboard framing. -/
theorem tanglePicture_of_isBlackboard {a : ℕ} {T : FramedTangleB a 0} (hT : T.IsBlackboard) :
    tanglePicture T = ⋃ i, ⋃ t : Icc (0 : ℝ) 1,
      upRay (boxCoord (T.arc i t)) (boxCoord (deriv (T.arc i) t)) := by
  have hup : boxCoord (0, -1, 0) = upVector := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, v, f, ⟨i, t, ht, k, hk, e⟩ | ⟨j, -⟩, ⟨i', t', ht', e'⟩ | ⟨j, -⟩, b, r, hb, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      refine ⟨i, ⟨t, ht⟩, k, b, r * k, hk, hb, ?_⟩
      rw [hT.1 i' t' ht', hup, map_smul, smul_smul]
    all_goals exact j.elim0
  · rintro ⟨i, ⟨t, ht⟩, k, b, r, hk, hb, rfl⟩
    refine ⟨_, _, _, Or.inl ⟨i, t, ht, k, hk, rfl⟩, Or.inl ⟨i, t, ht, rfl⟩, b, r / k, hb, ?_⟩
    rw [hT.1 i t ht, hup, map_smul, smul_smul, div_mul_cancel₀ r hk.ne']

/-- The lines in the tube are cups. -/
theorem tubeMap_line (b : Bool) (s t : ℝ) : tubeMap b !₂[t, s, 0] =
    boxCoord (cupCurve (dirSign b) (1 + dirSign b * s / 4) t) + !₂[0, 2, 0] := by
  ext i
  fin_cases i
  · simp [tubeMap, boxCoord_apply, cupCurve]
  · have h : dirSign b * dirSign b = 1 := by cases b <;> norm_num [dirSign]
    simp [tubeMap, boxCoord_apply, cupCurve]
    exact Or.inl (by linear_combination (-(s / 4)) * h)
  · simp [tubeMap, boxCoord_apply, cupCurve]

/-- The coordinates of the tube are smooth. -/
theorem contDiff_tubeMap (b : Bool) : ContDiff ℝ ∞ (tubeMap b) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ fun q : Space => tubeSide (q 0) := contDiff_tubeSide.comp (hp 0)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add ((((hp 0).mul hs).sub ((contDiff_const.add
      ((contDiff_const.mul (hp 1)).div_const 4)).mul (contDiff_const.sub (hs.pow 2)))).div_const 16)
  · exact (contDiff_const.add ((hp 1).div_const 4)).mul hs
  · exact (hp 2).div_const 4

/-- The differential of the tube in the upward direction. -/
theorem fderiv_tubeMap_upVector (b : Bool) (p : Space) :
    fderiv ℝ (tubeMap b) p upVector = (1 / 4 : ℝ) • upVector := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • upVector) upVector 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const upVector).const_add p
  have h2 : HasDerivAt (fun s : ℝ => tubeMap b (p + s • upVector))
      (fderiv ℝ (tubeMap b) p upVector) 0 := by
    have hd : HasFDerivAt (tubeMap b) (fderiv ℝ (tubeMap b) p) (p + (0 : ℝ) • upVector) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_tubeMap b).differentiable (by simp) p).hasFDerivAt
    exact hd.comp_hasDerivAt 0 h1
  have h3 : (fun s : ℝ => tubeMap b (p + s • upVector)) =
      fun s : ℝ => tubeMap b p + s • (1 / 4 : ℝ) • upVector := by
    funext s
    ext i
    fin_cases i <;> simp [tubeMap]
    ring
  rw [h3] at h2
  refine h2.unique ?_
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / 4 : ℝ) • upVector)).const_add (tubeMap b p)

/-- The differential of the tube along a line. -/
theorem fderiv_tubeMap_line (b : Bool) (s t : ℝ) :
    fderiv ℝ (tubeMap b) !₂[t, s, 0] !₂[1, 0, 0] =
      boxCoord (deriv (cupCurve (dirSign b) (1 + dirSign b * s / 4)) t) := by
  have h1 : HasDerivAt (fun t => tubeMap b !₂[t, s, 0])
      (fderiv ℝ (tubeMap b) !₂[t, s, 0] !₂[1, 0, 0]) t :=
    ((contDiff_tubeMap b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_id t) (hasDerivAt_const t s)
        (hasDerivAt_const t 0))
  simp only [tubeMap_line] at h1
  exact h1.unique ((boxCoord.hasFDerivAt.comp_hasDerivAt t
    ((contDiff_cupCurve _ _).differentiable (by simp) t).hasDerivAt).add_const _)

/-- The strands of the picture are the cups, in one of the two orders. -/
theorem exists_cupRadius_eq (b : Bool) :
    Function.Surjective (fun i : Fin n => bif b then i else i.rev) ∧
      ∀ i : Fin n, cupRadius n (bif b then i else i.rev) = 1 + dirSign b * strandPos n i / 4 := by
  cases b
  · refine ⟨Fin.rev_surjective, fun i => ?_⟩
    show 1 + strandPos n i.rev / 4 = 1 + dirSign false * strandPos n i / 4
    rw [strandPos_rev]
    simp [dirSign]
  · refine ⟨Function.surjective_id, fun i => ?_⟩
    show 1 + strandPos n i / 4 = 1 + dirSign true * strandPos n i / 4
    simp [dirSign]

/-- The height at which the cups leave the box. -/
theorem cupCurve_height_le_iff (b : Bool) (i : Fin n) (t : ℝ) :
    (cupCurve (dirSign b) (cupRadius n i) t).2.2 ≤ 5 / 8 ↔ t ∈ Icc (-2 : ℝ) 2 := by
  rcases lt_trichotomy |t| 2 with h | h | h
  · exact iff_of_true (cupCurve_height_mem b i h).2.le (abs_le.1 h.le)
  · refine iff_of_true ?_ (abs_le.1 h.le)
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · rw [cupCurve_of_le _ _ (by norm_num)]
      norm_num
    · rw [cupCurve_of_le_neg _ _ (by norm_num)]
      norm_num
  · refine iff_of_false (not_le.2 ?_) fun h' => h.not_ge (abs_le.2 h')
    rcases lt_abs.1 h with h | h
    · rw [cupCurve_of_le _ _ (by linarith)]
      show (5 / 8 : ℝ) < 1 / 2 + t / 16
      linarith
    · rw [cupCurve_of_le_neg _ _ (by linarith)]
      show (5 / 8 : ℝ) < 1 / 2 - t / 16
      linarith

/-- **The picture of the nested cups** is the part of the strands in the tube below `5/8`. -/
theorem tanglePicture_cupTangle (b : Bool) :
    tanglePicture (cupTangle n b) = tangentPairMap (J' := 𝓡 3) (fun q => q - !₂[0, 2, 0]) ''
      (tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
        (⋃ i, framedPoints (spaceCurve fun t => !₂[t, strandPos n i, 0]) univ) ∩
          pairsOver {q | q 0 ≤ 5 / 8}) := by
  have hray : ∀ (i : Fin n) (t : ℝ), tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (tubeMap b) ''
      upRay !₂[t, strandPos n i, 0] !₂[1, 0, 0] =
        upRay (boxCoord (cupCurve (dirSign b) (1 + dirSign b * strandPos n i / 4) t) + !₂[0, 2, 0])
          (boxCoord (deriv (cupCurve (dirSign b) (1 + dirSign b * strandPos n i / 4)) t)) :=
    fun i t => by
      rw [tangentPairMap_image_upRay (b := 1 / 4) (c := 0) (by norm_num)
        (by rw [fderiv_tubeMap_upVector, zero_smul, add_zero]), tubeMap_line, fderiv_tubeMap_line]
  have hshift : ∀ p d : Space, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
      (fun q => q - !₂[0, 2, 0]) '' upRay p d = upRay (p - !₂[0, 2, 0]) d := fun p d => by
    have hf : fderiv ℝ (fun q : Space => q - !₂[0, 2, 0]) p = .id ℝ Space := by
      rw [fderiv_sub_const]
      exact fderiv_fun_id
    rw [tangentPairMap_image_upRay (b := 1) (c := 0) one_pos (by rw [hf]; simp), hf]
    rfl
  have hlines : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (tubeMap b) ''
      (⋃ i : Fin n, framedPoints (spaceCurve fun t => !₂[t, strandPos n i, 0]) univ) =
        ⋃ p : Fin n × ℝ, upRay
          (boxCoord (cupCurve (dirSign b) (1 + dirSign b * strandPos n p.1 / 4) p.2) + !₂[0, 2, 0])
          (boxCoord (deriv (cupCurve (dirSign b) (1 + dirSign b * strandPos n p.1 / 4)) p.2)) := by
    rw [image_iUnion, iUnion_prod']
    refine iUnion_congr fun i => ?_
    rw [← upLine, upLine_eq, image_iUnion]
    exact iUnion_congr fun t => hray i t
  rw [hlines, iUnion_upRay_inter_pairsOver, image_iUnion,
    tanglePicture_of_isBlackboard (isBlackboard_cupTangle b)]
  simp only [hshift, add_sub_cancel_right]
  have harc : ∀ (i : Fin n) (t : ℝ), upRay (boxCoord ((cupTangle n b).arc i t))
      (boxCoord (deriv ((cupTangle n b).arc i) t)) =
        upRay (boxCoord (cupCurve (dirSign b) (cupRadius n i) (4 * t - 2)))
          (boxCoord (deriv (cupCurve (dirSign b) (cupRadius n i)) (4 * t - 2))) := fun i t => by
    change upRay (boxCoord (cupArc b i t)) (boxCoord (deriv (cupArc b i) t)) = _
    rw [(hasDerivAt_cupArc b i t).deriv, map_smul, upRay_smul _ _ (by norm_num)]
    rfl
  obtain ⟨hs, hr⟩ := exists_cupRadius_eq (n := n) b
  ext x
  simp only [mem_iUnion, harc, Subtype.exists, Prod.exists, ← hr]
  have hbox : ∀ (i : Fin n) (t : ℝ), boxCoord (cupCurve (dirSign b) (cupRadius n i) t) +
      !₂[0, 2, 0] ∈ {q : Space | q 0 ≤ 5 / 8} ↔ t ∈ Icc (-2 : ℝ) 2 := fun i t => by
    rw [← cupCurve_height_le_iff b i t]
    simp [boxCoord_apply]
  simp only [hbox]
  constructor
  · rintro ⟨i, t, ht, hx⟩
    obtain ⟨j, rfl⟩ := hs i
    exact ⟨j, 4 * t - 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
  · rintro ⟨j, t, ht, hx⟩
    refine ⟨bif b then j else j.rev, (t + 2) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rwa [show 4 * ((t + 2) / 4) - 2 = t by ring]

end FurtherTheorems.SLnInjective
