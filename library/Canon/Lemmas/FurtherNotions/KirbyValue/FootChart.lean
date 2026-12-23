/-
Coordinates of the cone over a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cube
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellBox
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Coordinates of the cone over a foot

A cube is mapped into a ball round a foot of a 1-handle in such a way that radial segments in the
plane of the picture are vertical where the chart is conical, and the square of a coupon is a
rectangle.

The coordinates are those of `KirbyValue.ShellBox`: the first one is the depth in the picture, the
second one runs from left to right, and the third one is the height.  The first two give the slopes
of a direction.  The height determines two radii, one for the horizontal plane and one for the
vertical direction; where they are equal the chart is conical.

## Main definitions

* `FurtherNotions.RelativeHandlebody.coneChart k l`: the map with the radii `k` and `l`.
* `FurtherNotions.RelativeHandlebody.IsConeProfile k l`: conditions under which this map is an
  orientation preserving embedding.
* `FurtherNotions.RelativeHandlebody.IsFootProfile`: conditions under which one half is conical and the
  other half contains a coupon.
* `FurtherNotions.RelativeHandlebody.footCube`: the chart in the cube of the picture.

## Main results

* `FurtherNotions.RelativeHandlebody.IsConeProfile.injective`: the chart is injective.
* `FurtherNotions.RelativeHandlebody.IsConeProfile.det_pos`: it preserves the orientation.
* `FurtherNotions.RelativeHandlebody.exists_isFootProfile`: there is a chart that is conical in one of
  its halves and in which the coupon of a given radius is a rectangle in the other half.
-/

open Set Function RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The length of the vectors of height `1` and `-1` with the slopes given by a point of the
cube. -/
def boxLength (q : ℝ × ℝ × ℝ) : ℝ :=
  √((4 * q.2.1 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1)

/-- The map of the cube into a ball with the horizontal radius `k` and the vertical radius `l`. -/
def coneChart (k l : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  (boxLength q)⁻¹ • !₂[k q.2.2 * (4 * q.2.1 - 2), k q.2.2 * (2 - 4 * q.1), l q.2.2]

/-- The horizontal radius `k` is positive and grows with the distance from the equator, and the
vertical radius `l` increases with the height. -/
structure IsConeProfile (k l : ℝ → ℝ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ k
  contDiff_snd : ContDiff ℝ ∞ l
  pos : ∀ t, 0 < k t
  deriv_pos : ∀ t, 0 < deriv l t
  deriv_mul_nonneg : ∀ t, 0 ≤ deriv k t * l t

/-- The square of the length of the vector given by a point of the cube. -/
theorem boxLength_sq (q : ℝ × ℝ × ℝ) :
    boxLength q ^ 2 = 1 + (4 * q.2.1 - 2) ^ 2 + (4 * q.1 - 2) ^ 2 := by
  rw [boxLength, Real.sq_sqrt (by positivity)]
  ring

/-- The length of the vector given by a point of the cube is positive. -/
theorem boxLength_pos (q : ℝ × ℝ × ℝ) : 0 < boxLength q :=
  Real.sqrt_pos.2 (by positivity)

/-- The length of the vector depends smoothly on the point of the cube. -/
theorem contDiff_boxLength : ContDiff ℝ ∞ boxLength :=
  ContDiff.sqrt (by fun_prop) fun q => by positivity

/-- The vector given by a point of the cube, divided by its length, has length one. -/
theorem boxLength_inv_sq_mul (q : ℝ × ℝ × ℝ) :
    (boxLength q)⁻¹ ^ 2 * (1 + (4 * q.2.1 - 2) ^ 2 + (4 * q.1 - 2) ^ 2) = 1 := by
  rw [← boxLength_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (boxLength_pos q).ne')]

variable {k l : ℝ → ℝ}

/-- The first coordinate of the chart. -/
@[simp]
theorem coneChart_zero (q : ℝ × ℝ × ℝ) :
    coneChart k l q 0 = (boxLength q)⁻¹ * (k q.2.2 * (4 * q.2.1 - 2)) := rfl

/-- The second coordinate of the chart. -/
@[simp]
theorem coneChart_one (q : ℝ × ℝ × ℝ) :
    coneChart k l q 1 = (boxLength q)⁻¹ * (k q.2.2 * (2 - 4 * q.1)) := rfl

/-- The third coordinate of the chart. -/
@[simp]
theorem coneChart_two (q : ℝ × ℝ × ℝ) : coneChart k l q 2 = (boxLength q)⁻¹ * l q.2.2 := rfl

/-- Where both radii are equal the chart is conical. -/
theorem coneChart_eq_smul {top : Bool} {q : ℝ × ℝ × ℝ} (h : l q.2.2 = outward top * k q.2.2) :
    coneChart k l q = k q.2.2 • boxDirection top (q.1, q.2.1) := by
  ext i
  fin_cases i
  · exact mul_left_comm _ _ _
  · exact mul_left_comm _ _ _
  · show (boxLength q)⁻¹ * l q.2.2 = k q.2.2 * ((boxLength q)⁻¹ * outward top)
    rw [h]
    ring

/-- A chart and its picture upside down differ by the reflection in the equator. -/
theorem coneChart_flip (q : ℝ × ℝ × ℝ) :
    coneChart (fun t => k (1 - t)) (fun t => -l (1 - t)) q =
      !₂[coneChart k l (q.1, q.2.1, 1 - q.2.2) 0, coneChart k l (q.1, q.2.1, 1 - q.2.2) 1,
        -coneChart k l (q.1, q.2.1, 1 - q.2.2) 2] := by
  ext i
  fin_cases i <;> simp [boxLength]

namespace IsConeProfile

/-- The chart is smooth. -/
theorem contDiff (h : IsConeProfile k l) : ContDiff ℝ ∞ (coneChart k l) := by
  have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => k q.2.2 := h.contDiff_fst.comp (by fun_prop)
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => l q.2.2 := h.contDiff_snd.comp (by fun_prop)
  refine (contDiff_boxLength.inv fun q => (boxLength_pos q).ne').smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact hk.mul (by fun_prop)
  · exact hk.mul (by fun_prop)
  · exact hl

/-- The vertical radius increases strictly with the height. -/
theorem strictMono (h : IsConeProfile k l) : StrictMono l :=
  strictMono_of_deriv_pos h.deriv_pos

/-- On the upper side of the equator the horizontal radius does not decrease. -/
theorem le_of_pos (h : IsConeProfile k l) {t t' : ℝ} (ht : t ≤ t') (hl : 0 < l t) : k t ≤ k t' := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc t t') h.contDiff_fst.continuous.continuousOn
    (h.contDiff_fst.differentiable (by simp)).differentiableOn (fun a ha => ?_)
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  exact nonneg_of_mul_nonneg_left (h.deriv_mul_nonneg a)
    (hl.trans_le (h.strictMono.monotone (interior_subset ha).1))

/-- The same chart seen upside down. -/
theorem flip (h : IsConeProfile k l) : IsConeProfile (fun t => k (1 - t)) fun t => -l (1 - t) where
  contDiff_fst := h.contDiff_fst.comp (by fun_prop)
  contDiff_snd := (h.contDiff_snd.comp (by fun_prop)).neg
  pos t := h.pos _
  deriv_pos t := by
    rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
    exact h.deriv_pos _
  deriv_mul_nonneg t := by
    rw [deriv_comp_const_sub, neg_mul_neg]
    exact h.deriv_mul_nonneg _

private theorem height_le (h : IsConeProfile k l) {q q' : ℝ × ℝ × ℝ}
    (e : coneChart k l q = coneChart k l q') (hpos : 0 < l q'.2.2) : q'.2.2 ≤ q.2.2 := by
  by_contra! hlt
  have h1 := inv_pos.2 (boxLength_pos q)
  have h2 := inv_pos.2 (boxLength_pos q')
  have e0 := congrArg (fun v : Space => v 0) e
  have e1 := congrArg (fun v : Space => v 1) e
  have e2 := congrArg (fun v : Space => v 2) e
  simp only [coneChart_zero, coneChart_one, coneChart_two] at e0 e1 e2
  have hq := boxLength_inv_sq_mul q
  have hq' := boxLength_inv_sq_mul q'
  set G := (boxLength q)⁻¹
  set G' := (boxLength q')⁻¹
  have hl : 0 < l q.2.2 := pos_of_mul_pos_right (e2 ▸ mul_pos h2 hpos) h1.le
  have hk := h.le_of_pos hlt.le hl
  have hk0 := h.pos q.2.2
  have hG : G' < G := by
    by_contra! hG
    nlinarith [h.strictMono hlt]
  have key : k q.2.2 ^ 2 * (1 - G ^ 2) = k q'.2.2 ^ 2 * (1 - G' ^ 2) := by
    linear_combination (G * (k q.2.2 * (4 * q.2.1 - 2)) + G' * (k q'.2.2 * (4 * q'.2.1 - 2))) * e0 +
      (G * (k q.2.2 * (2 - 4 * q.1)) + G' * (k q'.2.2 * (2 - 4 * q'.1))) * e1 -
      k q.2.2 ^ 2 * hq + k q'.2.2 ^ 2 * hq'
  have h3 : 0 ≤ 1 - G ^ 2 := by
    nlinarith [sq_nonneg (G * (4 * q.2.1 - 2)), sq_nonneg (G * (4 * q.1 - 2))]
  have h4 : 1 - G ^ 2 < 1 - G' ^ 2 := by nlinarith
  have h5 : k q.2.2 ^ 2 ≤ k q'.2.2 ^ 2 := pow_le_pow_left₀ hk0.le hk 2
  have h6 : 0 < k q'.2.2 ^ 2 := pow_pos (h.pos _) 2
  nlinarith

/-- The chart is injective. -/
theorem injective (h : IsConeProfile k l) : Injective (coneChart k l) := by
  have key : ∀ q q' : ℝ × ℝ × ℝ, coneChart k l q = coneChart k l q' → q'.2.2 ≤ q.2.2 := by
    intro q q' e
    rcases lt_or_ge 0 (l q'.2.2) with h1 | h1
    · exact h.height_le e h1
    by_contra! hlt
    have h2 : 0 < -l (1 - (1 - q.2.2)) := by
      rw [sub_sub_cancel]
      linarith [h.strictMono hlt]
    refine hlt.not_ge ((sub_le_sub_iff_left 1).1 (h.flip.height_le (q := (q'.1, q'.2.1, 1 - q'.2.2))
      (q' := (q.1, q.2.1, 1 - q.2.2)) ?_ h2))
    rw [coneChart_flip, coneChart_flip, sub_sub_cancel, sub_sub_cancel, e]
  intro q q' e
  have ht := (key q' q e.symm).antisymm (key q q' e)
  have e0 := congrArg (fun v : Space => v 0) e
  have e1 := congrArg (fun v : Space => v 1) e
  simp only [coneChart_zero, coneChart_one, ← ht] at e0 e1
  have h1 := inv_pos.2 (boxLength_pos q)
  have h2 := inv_pos.2 (boxLength_pos q')
  have hq := boxLength_inv_sq_mul q
  have hq' := boxLength_inv_sq_mul q'
  set G := (boxLength q)⁻¹
  set G' := (boxLength q')⁻¹
  have hk := (h.pos q.2.2).ne'
  have e2 : G * (4 * q.2.1 - 2) = G' * (4 * q'.2.1 - 2) :=
    mul_left_cancel₀ hk (by linear_combination e0)
  have e3 : G * (4 * q.1 - 2) = G' * (4 * q'.1 - 2) :=
    mul_left_cancel₀ hk (by linear_combination -e1)
  have hG : G = G' := (sq_eq_sq₀ h1.le h2.le).1 <| by
    linear_combination hq - hq' - (G * (4 * q.2.1 - 2) + G' * (4 * q'.2.1 - 2)) * e2 -
      (G * (4 * q.1 - 2) + G' * (4 * q'.1 - 2)) * e3
  rw [hG] at e2 e3
  refine Prod.ext ?_ (Prod.ext ?_ ht)
  · linarith [mul_left_cancel₀ h2.ne' e3]
  · linarith [mul_left_cancel₀ h2.ne' e2]

end IsConeProfile

/-- The image of a point lies in a ball that contains both radii. -/
theorem norm_coneChart_le {q : ℝ × ℝ × ℝ} {b : ℝ} (hk : |k q.2.2| ≤ b) (hl : |l q.2.2| ≤ b) :
    ‖coneChart k l q‖ ≤ b := by
  have hb := (abs_nonneg _).trans hk
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hb]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, coneChart_zero, coneChart_one,
    coneChart_two]
  have hq := boxLength_inv_sq_mul q
  have h1 := sq_le_sq.2 (hk.trans (le_abs_self b))
  have h2 := sq_le_sq.2 (hl.trans (le_abs_self b))
  have h3 := mul_le_mul_of_nonneg_left h1
    (sq_nonneg ((boxLength q)⁻¹ * (4 * q.2.1 - 2)))
  have h4 := mul_le_mul_of_nonneg_left h1
    (sq_nonneg ((boxLength q)⁻¹ * (4 * q.1 - 2)))
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (boxLength q)⁻¹)
  linarith [congrArg (b ^ 2 * ·) hq]

/-! ### Charts in which a coupon is a rectangle -/

/-- Between the heights `u` and `v` the chart carries rectangles to squares of coupons of radius
`c`, and nowhere in the cube is the vertical radius as large as twice the horizontal one. -/
structure IsCouponProfile (c u v : ℝ) (k l : ℝ → ℝ) : Prop extends IsConeProfile k l where
  zero_lt : 0 < u
  lt : u < v
  lt_one : v < 1
  fst_eq : ∀ t ∈ Icc u v, k t = c
  snd_eq : ∀ t ∈ Icc u v, l t * (v - u) = c * (2 * t - u - v)
  abs_lt : ∀ t ∈ Icc (0 : ℝ) 1, |l t| < 2 * k t

/-- The same chart seen upside down. -/
theorem IsCouponProfile.flip {c u v : ℝ} (h : IsCouponProfile c u v k l) :
    IsCouponProfile c (1 - v) (1 - u) (fun t => k (1 - t)) fun t => -l (1 - t) where
  toIsConeProfile := h.toIsConeProfile.flip
  zero_lt := by linarith [h.lt_one]
  lt := by linarith [h.lt]
  lt_one := by linarith [h.zero_lt]
  fst_eq t ht := h.fst_eq _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  snd_eq t ht := by
    linear_combination -h.snd_eq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  abs_lt t ht := by
    rw [abs_neg]
    exact h.abs_lt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- One half of a chart. -/
theorem IsConeProfile.half (h : IsConeProfile k l) (top : Bool) :
    IsConeProfile (fun t => k ((level top + t) / 2)) fun t => l ((level top + t) / 2) := by
  have h0 : ∀ t, HasDerivAt (fun t => (level top + t) / 2) (1 / 2) t := fun t =>
    ((hasDerivAt_id t).const_add _).div_const 2
  have hk : ∀ t, deriv (fun t => k ((level top + t) / 2)) t =
      deriv k ((level top + t) / 2) * (1 / 2) := fun t =>
    ((h.contDiff_fst.differentiable (by simp) _).hasDerivAt.comp t (h0 t)).deriv
  have hl : ∀ t, deriv (fun t => l ((level top + t) / 2)) t =
      deriv l ((level top + t) / 2) * (1 / 2) := fun t =>
    ((h.contDiff_snd.differentiable (by simp) _).hasDerivAt.comp t (h0 t)).deriv
  refine ⟨h.contDiff_fst.comp (by fun_prop), h.contDiff_snd.comp (by fun_prop), fun t => h.pos _,
    fun t => ?_, fun t => ?_⟩
  · rw [hl]
    exact mul_pos (h.deriv_pos _) (by norm_num)
  · rw [hk, mul_right_comm]
    exact mul_nonneg (h.deriv_mul_nonneg _) (by norm_num)

/-- One half of a chart, when it contains the coupon. -/
theorem IsCouponProfile.half {c u v : ℝ} (h : IsCouponProfile c u v k l) {top : Bool}
    (hu : level top < 2 * u) (hv : 2 * v < level top + 1) :
    IsCouponProfile c (2 * u - level top) (2 * v - level top)
      (fun t => k ((level top + t) / 2)) fun t => l ((level top + t) / 2) where
  toIsConeProfile := h.toIsConeProfile.half top
  zero_lt := by linarith
  lt := by linarith [h.lt]
  lt_one := by linarith
  fst_eq t ht := h.fst_eq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  snd_eq t ht := by
    linear_combination 2 * h.snd_eq ((level top + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  abs_lt t ht := by
    have h0 := level_mem_Icc top
    exact h.abs_lt _ ⟨by linarith [h0.1, ht.1], by linarith [h0.2, ht.2]⟩

/-- **A chart that is conical in its upper half** and in which the coupon of radius `c` is a
rectangle. -/
theorem exists_isCouponProfile {c a b : ℝ} (hc : 0 < c) (hca : c < a) (hab : a < b)
    (ha : a < 2 * c) :
    ∃ k l u, IsCouponProfile c u (1 / 4) k l ∧ -a < l 0 ∧
      (∃ t₁ < (1 / 2 : ℝ), ∀ t, t₁ ≤ t → k t = boxRadius a b (2 * t - 1) ∧ l t = k t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, k t ≤ b ∧ |l t| ≤ b := by
  have ha0 : 0 < a := hc.trans hca
  have hb0 : 0 < b := ha0.trans hab
  -- the radii in the upper half
  set g : ℝ → ℝ := fun t => boxRadius a b (2 * t - 1) with hg
  have hgc : ContDiff ℝ ∞ g := (contDiff_boxRadius a b).comp (by fun_prop)
  have hg' : ∀ t, 0 < deriv g t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt g _ t := (hasDerivAt_boxRadius a b _).comp t h1
    have := Real.log_lt_log ha0 hab
    rw [h2.deriv]
    exact mul_pos (mul_pos (boxRadius_pos _ _ _) (by linarith)) (by norm_num)
  have hg2 : g (1 / 2) = a := by norm_num [hg, boxRadius_zero ha0]
  have hg1 : g 1 = b := by norm_num [hg, boxRadius_one a hb0]
  obtain ⟨t₁, ht₁, ht₁', hgt⟩ : ∃ t₁ : ℝ, 1 / 4 < t₁ ∧ t₁ < 1 / 2 ∧ c < g t₁ := by
    have h1 : ∀ᶠ t in nhdsWithin (1 / 2 : ℝ) (Iio (1 / 2)), c < g t ∧ 1 / 4 < t :=
      ((hgc.continuous.continuousAt.eventually (lt_mem_nhds (hca.trans_eq hg2.symm))).and
        (lt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h4, h2⟩
  -- the vertical radius
  set d := (a + c) / 2 with hd
  have hcd : 0 < c + d := by linarith
  obtain ⟨l, hl, hl', hl1, hl2⟩ := exists_smooth_increasing_glue (f := fun t => 4 * (c + d) * t - d)
    (g := g) (by fun_prop) hgc (fun t => by
      have h1 : HasDerivAt (fun t => 4 * (c + d) * t - d) (4 * (c + d) * 1) t :=
        ((hasDerivAt_id t).const_mul (4 * (c + d))).sub_const d
      rw [h1.deriv]
      linarith) hg' ht₁ (lt_of_eq_of_lt (by ring) hgt)
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  have hl0 : l 0 = -d := by rw [hl1 0 (by norm_num)]; ring
  have hl4 : l (1 / 4) = c := by rw [hl1 _ le_rfl]; ring
  have hlc : ∀ t, 1 / 4 ≤ t → c ≤ l t := fun t ht => hl4 ▸ hmono.monotone ht
  have hl12 : l (1 / 2) = a := (hl2 _ ht₁'.le).trans hg2
  have hl11 : l 1 = b := (hl2 _ (by linarith)).trans hg1
  -- the horizontal radius
  set χ := smoothStep (1 / 4) t₁
  have hχ := contDiff_smoothStep (1 / 4) t₁
  set k : ℝ → ℝ := fun t => c + χ t * (l t - c) with hk
  have hk1 : ∀ t ≤ 1 / 4, k t = c := fun t ht => by
    simp only [hk, χ, smoothStep_of_le ht₁ ht, zero_mul, add_zero]
  have hk2 : ∀ t, t₁ ≤ t → k t = l t := fun t ht => by
    simp only [hk, χ, smoothStep_of_ge ht₁ ht, one_mul, add_sub_cancel]
  have hkc : ∀ t, c ≤ k t := fun t => by
    rcases le_total t (1 / 4) with h | h
    · exact (hk1 t h).ge
    · exact le_add_of_nonneg_right (mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (hlc t h)))
  have hkl : ∀ t, 1 / 4 ≤ t → k t ≤ l t := fun t h => by
    have := mul_le_mul_of_nonneg_right (smoothStep_le_one (1 / 4) t₁ t) (sub_nonneg.2 (hlc t h))
    simp only [hk]
    linarith
  have hk' : ∀ t, deriv k t = deriv χ t * (l t - c) + χ t * deriv l t := fun t =>
    (((hχ.differentiable (by simp) t).hasDerivAt.mul
      ((hl.differentiable (by simp) t).hasDerivAt.sub_const c)).const_add c).deriv
  refine ⟨k, l, (d - c) / (4 * (c + d)), ⟨⟨contDiff_const.add (hχ.mul (hl.sub contDiff_const)), hl,
    fun t => hc.trans_le (hkc t), hl', fun t => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases lt_or_ge t (1 / 4) with h | h
    · have h1 : deriv χ t = 0 := deriv_smoothStep_of_lt ht₁ h
      have h2 : χ t = 0 := smoothStep_of_le ht₁ h.le
      rw [hk', h1, h2]
      simp
    · rw [hk']
      exact mul_nonneg (add_nonneg (mul_nonneg (deriv_smoothStep_nonneg ht₁ t)
        (sub_nonneg.2 (hlc t h))) (mul_nonneg (smoothStep_nonneg _ _ _) (hl' t).le))
        (hc.le.trans (hlc t h))
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · norm_num
  · exact fun t ht => hk1 t ht.2
  · intro t ht
    rw [hl1 t ht.2]
    field_simp
    ring
  · intro t ht
    have h1 := hmono.monotone ht.1
    have h2 := hkc t
    refine abs_lt.2 ⟨by linarith, ?_⟩
    rcases le_total t (1 / 2) with h | h
    · linarith [hmono.monotone h]
    · linarith [hk2 t (ht₁'.le.trans h)]
  · linarith
  · exact ⟨t₁, ht₁', fun t ht => ⟨(hk2 t ht).trans (hl2 t ht), (hk2 t ht).symm⟩⟩
  · intro t ht
    have h1 := hmono.monotone ht.1
    have h2 := hmono.monotone ht.2
    refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rcases le_total t (1 / 4) with h | h
    · linarith [hk1 t h]
    · linarith [hkl t h]

/-- The chart is conical in one of its halves, in the upper one for `top = true`, where it is the
part of a shell between the radii `a` and `b`.  The other half contains the coupon of radius `c`. -/
structure IsFootProfile (top : Bool) (c a b : ℝ) (k l : ℝ → ℝ) : Prop where
  exists_isCouponProfile : ∃ u v, IsCouponProfile c u v k l ∧ level (!top) < 2 * u ∧
    2 * v < level (!top) + 1
  exists_radius : ∃ δ > 0, ∀ z ∈ Ioo (-δ) (1 + δ),
    k ((level top + z) / 2) = (if top then boxRadius a b z else boxRadius b a z) ∧
      l ((level top + z) / 2) = outward top * k ((level top + z) / 2)
  le : ∀ t ∈ Icc (0 : ℝ) 1, k t ≤ b ∧ |l t| ≤ b
  mem : outward (!top) * l (level !top) ∈ Ioo c a

/-- The conical half of the chart. -/
theorem IsFootProfile.exists_eq_shellBox {top : Bool} {c a b : ℝ}
    (h : IsFootProfile top c a b k l) : ∃ δ > 0, ∀ q : ℝ × ℝ × ℝ, q.2.2 ∈ Ioo (-δ) (1 + δ) →
      coneChart k l (squeeze top q) = shellBox top a b q := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_radius
  refine ⟨δ, hδ, fun q hq => ?_⟩
  obtain ⟨h2, h3⟩ := h1 _ hq
  rw [coneChart_eq_smul (top := top) h3]
  exact congrArg (· • boxDirection top (q.1, q.2.1)) h2

/-- **There are such charts.** -/
theorem exists_isFootProfile (top : Bool) {c a b : ℝ} (hc : 0 < c) (hca : c < a) (hab : a < b)
    (ha : a < 2 * c) : ∃ k l, IsFootProfile top c a b k l := by
  obtain ⟨k, l, u, h, h0, ⟨t₁, ht₁, h1⟩, h2⟩ := exists_isCouponProfile hc hca hab ha
  have hu := h.zero_lt
  have h3 : l 0 < -c := by
    have := h.strictMono h.zero_lt
    have := h.snd_eq u (left_mem_Icc.2 h.lt.le)
    have h4 : l u = -c := mul_right_cancel₀ (sub_pos.2 h.lt).ne' (this.trans (by ring))
    linarith
  cases top
  · refine ⟨_, _, ⟨_, _, h.flip, ?_, ?_⟩, ⟨1 - 2 * t₁, by linarith, fun z hz => ?_⟩, fun t ht => ?_,
      ?_⟩
    · norm_num [level]
    · simp only [level, Bool.not_false, if_true]
      linarith
    · have h4 := h1 (1 - (level false + z) / 2) (by
        simp only [level, Bool.false_eq_true, if_false]
        linarith [hz.2])
      refine ⟨?_, by rw [h4.2]; simp [outward]⟩
      rw [h4.1, if_neg (by simp), boxRadius_comm]
      congr 1
      simp only [level, Bool.false_eq_true, if_false]
      ring
    · rw [abs_neg]
      exact h2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp only [Bool.not_false, outward, level, if_true, sub_self, one_mul]
      constructor <;> linarith
  · refine ⟨k, l, ⟨_, _, h, ?_, ?_⟩, ⟨1 - 2 * t₁, by linarith, fun z hz => ?_⟩, h2, ?_⟩
    · simpa [level] using hu
    · norm_num [level]
    · have h4 := h1 ((level true + z) / 2) (by
        simp only [level, if_true]
        linarith [hz.1])
      refine ⟨?_, by rw [h4.2]; simp [outward]⟩
      rw [h4.1, if_pos rfl]
      congr 1
      simp only [level, if_true]
      ring
    · simp only [Bool.not_true, outward, level, Bool.false_eq_true, if_false]
      constructor <;> linarith

/-! ### The cube of the picture -/

/-- The chart round the point `p`, enlarged by the factor `r`, in the cube of the picture. -/
def footCube (h : ℝ) (p : Space) (r : ℝ) (k l : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCube h (p + r • coneChart k l q)

/-- The chart in the cube of the picture is smooth. -/
theorem IsConeProfile.contDiff_footCube (hkl : IsConeProfile k l) (h : ℝ) (p : Space) (r : ℝ) :
    ContDiff ℝ ∞ (footCube h p r k l) :=
  (contDiff_toCube h).comp (contDiff_const.add (hkl.contDiff.const_smul r))

/-- The chart in the cube of the picture is injective. -/
theorem IsConeProfile.injective_footCube (hkl : IsConeProfile k l) {h : ℝ} (hh : 0 < h) (p : Space)
    {r : ℝ} (hr : r ≠ 0) : Injective (footCube h p r k l) := fun q q' e => by
  have h1 := congrArg (fromCube h) e
  rw [footCube, footCube, fromCube_toCube hh, fromCube_toCube hh, add_right_inj] at h1
  exact hkl.injective (smul_right_injective _ hr h1)

private theorem hasDerivAt_boxLength {A : ℝ} (hA : 0 < A) (s : ℝ) :
    HasDerivAt (fun s => (√(A + (4 * s - 2) ^ 2))⁻¹)
      (-(4 * (4 * s - 2)) * (√(A + (4 * s - 2) ^ 2))⁻¹ ^ 3) s := by
  have h0 : 0 < A + (4 * s - 2) ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => A + (4 * s - 2) ^ 2) (8 * (4 * s - 2)) s := by
    have h2 := (((hasDerivAt_id s).const_mul 4).sub_const 2).pow 2
    refine (h2.const_add A).congr_deriv ?_
    simp
    ring
  refine ((h1.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').congr_deriv ?_
  have h3 := (Real.sqrt_pos.2 h0).ne'
  field_simp
  ring

/-- The length changes with the depth as follows. -/
theorem hasDerivAt_inv_boxLength (q : ℝ × ℝ × ℝ) : HasDerivAt (fun s => (boxLength (s, q.2))⁻¹)
    (-(4 * (4 * q.1 - 2)) * (boxLength q)⁻¹ ^ 3) q.1 := by
  have e : ∀ s, boxLength (s, q.2) = √(1 + (4 * q.2.1 - 2) ^ 2 + (4 * s - 2) ^ 2) := fun s => by
    rw [boxLength]
    congr 1
    ring
  have h := hasDerivAt_boxLength (A := 1 + (4 * q.2.1 - 2) ^ 2) (by positivity) q.1
  simp only [← e] at h
  exact h

/-- The coordinates of the chart in the cube of the picture. -/
theorem footCube_apply (h : ℝ) (p : Space) (r : ℝ) (q : ℝ × ℝ × ℝ) : footCube h p r k l q =
    (toUnitInterval (-p 1 + r * ((boxLength q)⁻¹ * (k q.2.2 * (4 * q.1 - 2)))),
      toUnitInterval (p 0 + r * ((boxLength q)⁻¹ * (k q.2.2 * (4 * q.2.1 - 2)))),
      (p 2 + r * ((boxLength q)⁻¹ * l q.2.2) + 1) / (h + 2)) := by
  refine Prod.ext (congrArg toUnitInterval ?_) rfl
  show -(p 1 + r * ((boxLength q)⁻¹ * (k q.2.2 * (2 - 4 * q.1)))) = _
  ring

/-- **The chart preserves the orientation.** -/
theorem IsConeProfile.det_pos (hkl : IsConeProfile k l) {h : ℝ} (hh : 0 < h) (p : Space) {r : ℝ}
    (hr : 0 < r) (q : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (footCube h p r k l) q (1, 0, 0)) (fderiv ℝ (footCube h p r k l) q (0, 1, 0))
      (fderiv ℝ (footCube h p r k l) q (0, 0, 1)) := by
  obtain ⟨y, x, t⟩ := q
  have hΦ := ((hkl.contDiff_footCube h p r).differentiable (by simp) (y, x, t)).hasFDerivAt
  have hk := ((hkl.contDiff_fst.differentiable (by simp)) t).hasDerivAt
  have hl := ((hkl.contDiff_snd.differentiable (by simp)) t).hasDerivAt
  have hG1 := boxLength_inv_sq_mul (y, x, t)
  have hG0 : 0 < (boxLength (y, x, t))⁻¹ := inv_pos.2 (boxLength_pos _)
  have hy : HasDerivAt (fun s => (boxLength (s, x, t))⁻¹)
      (-(4 * (4 * y - 2)) * (boxLength (y, x, t))⁻¹ ^ 3) y := hasDerivAt_inv_boxLength (y, x, t)
  have hx : HasDerivAt (fun s => (boxLength (y, s, t))⁻¹)
      (-(4 * (4 * x - 2)) * (boxLength (y, x, t))⁻¹ ^ 3) x := by
    have e : ∀ s, boxLength (y, s, t) = √(1 + (4 * y - 2) ^ 2 + (4 * s - 2) ^ 2) := fun s => by
      rw [boxLength]
      congr 1
      ring
    simpa only [e] using hasDerivAt_boxLength (A := 1 + (4 * y - 2) ^ 2) (by positivity) x
  have hid : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 4 * s - 2) 4 s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul 4).sub_const 2
  have hU : ∀ a, ∃ u > 0, HasDerivAt toUnitInterval u a := fun a =>
    ⟨_, by positivity, hasDerivAt_toUnitInterval a⟩
  have c1 := hΦ.comp_hasDerivAt (f := fun s => (s, x, t)) y
    ((hasDerivAt_id y).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_const y t)))
  have c2 := hΦ.comp_hasDerivAt (f := fun s => (y, s, t)) x
    ((hasDerivAt_const x y).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))
  have c3 := hΦ.comp_hasDerivAt (f := fun s => (y, x, s)) t
    ((hasDerivAt_const t y).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  simp only [comp_def, footCube_apply] at c1 c2 c3
  set G := (boxLength (y, x, t))⁻¹
  obtain ⟨u, hu, hu'⟩ := hU (-p 1 + r * (G * (k t * (4 * y - 2))))
  obtain ⟨v, hv, hv'⟩ := hU (p 0 + r * (G * (k t * (4 * x - 2))))
  have f1 := c1.unique ((hu'.comp y
    (((hy.mul ((hid y).const_mul (k t))).const_mul r).const_add (-p 1))).prodMk
    ((hv'.comp y (((hy.mul_const (k t * (4 * x - 2))).const_mul r).const_add (p 0))).prodMk
      (((((hy.mul_const (l t)).const_mul r).const_add (p 2)).add_const 1).div_const (h + 2))))
  have f2 := c2.unique ((hu'.comp x
    (((hx.mul_const (k t * (4 * y - 2))).const_mul r).const_add (-p 1))).prodMk
    ((hv'.comp x (((hx.mul ((hid x).const_mul (k t))).const_mul r).const_add (p 0))).prodMk
      (((((hx.mul_const (l t)).const_mul r).const_add (p 2)).add_const 1).div_const (h + 2))))
  have f3 := c3.unique ((hu'.comp t
    ((((hk.mul_const (4 * y - 2)).const_mul G).const_mul r).const_add (-p 1))).prodMk
    ((hv'.comp t ((((hk.mul_const (4 * x - 2)).const_mul G).const_mul r).const_add (p 0))).prodMk
      (((((hl.const_mul G).const_mul r).const_add (p 2)).add_const 1).div_const (h + 2))))
  rw [f1, f2, f3, show (boxLength (y, x, t))⁻¹ = G from rfl]
  have hk0 := hkl.pos t
  have hl' := hkl.deriv_pos t
  have hkl' := hkl.deriv_mul_nonneg t
  have key : 0 < 16 * (u * v * (h + 2)⁻¹ * r ^ 3 * G ^ 7 * k t *
      (1 + (4 * x - 2) ^ 2 + (4 * y - 2) ^ 2)) *
      (k t * deriv l t + deriv k t * l t * ((4 * x - 2) ^ 2 + (4 * y - 2) ^ 2)) := by
    positivity
  refine lt_of_lt_of_eq key ?_
  have a1 : -(4 * (4 * y - 2)) * G ^ 3 * (k t * (4 * y - 2)) + G * (k t * 4) =
      4 * k t * G ^ 3 * (1 + (4 * x - 2) ^ 2) := by linear_combination -4 * k t * G * hG1
  have a2 : -(4 * (4 * x - 2)) * G ^ 3 * (k t * (4 * x - 2)) + G * (k t * 4) =
      4 * k t * G ^ 3 * (1 + (4 * y - 2) ^ 2) := by linear_combination -4 * k t * G * hG1
  simp only [det3, a1, a2]
  ring

end FurtherNotions.RelativeHandlebody

end
