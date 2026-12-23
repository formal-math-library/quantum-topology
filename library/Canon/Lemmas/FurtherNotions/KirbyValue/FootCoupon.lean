/-
A coupon in the chart of a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.DiscCoupon
import Canon.Lemmas.FurtherNotions.KirbyValue.FootChart

/-!
# A coupon in the chart of a foot

In the chart of a foot (`KirbyValue.FootChart`) the coupon in this foot is a rectangle, and its
radial legs are graphs over the height.  A smooth family of drawings straightens the legs.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footStage`: the drawings of the family.

## Main results

* `FurtherNotions.RelativeHandlebody.IsFootEnds.isGood_footStage`: they are ribbon diagrams.
-/

open Set RibbonGraphB RibbonDiagramB CategoryTheory FurtherNotions.KirbyStack
open FurtherNotions.KirbyStack.Column (mix_mem)
open scoped ContDiff Topology

universe u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {C : Type u₀} {X Y : FreeMonoidalCategory (C × Bool)}

/-- The height of a leg of a coupon between the heights `u` and `v`. -/
def rayHeight (u v : ℝ) (p : Leg X Y) (s : ℝ) : ℝ :=
  if side p then v + (1 - v) * s else u * s

/-- The quotient of the two radii of a chart at a height above or below the equator. -/
def radiusRatio (k l : ℝ → ℝ) (top : Bool) (t : ℝ) : ℝ :=
  outward top * l t / k t

/-- The coupon in the chart with the radii `k` and `l`, between the heights `u` and `v`, with legs
that end over the points `y`.  For `w = 0` the legs are radial, for `w = 1` they are vertical. -/
def footStage (k l : ℝ → ℝ) (u v : ℝ) (y : Leg X Y → ℝ) (w : ℝ) : PlaneCoupon X Y where
  place p s := (1 - w) * (1 / 2 + (y p - 1 / 2) * radiusRatio k l (side p) (rayHeight u v p s)) +
    w * y p
  height := rayHeight u v
  across x := (1 - w) * (1 / 2 + KirbyStack.slope x / 4) + w * (1 / 4 + x / 2)
  half _ := (v - u) / 2
  middle := (u + v) / 2

/-- The points over which the legs end.  A leg that is not vertical ends where the chart is
conical. -/
structure IsFootEnds (k l : ℝ → ℝ) (y : Leg X Y → ℝ) : Prop where
  mem : ∀ p, y p ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  strictMono_inl : StrictMono fun j => y (Sum.inl j)
  strictMono_inr : StrictMono fun j => y (Sum.inr j)
  eventually_eq : ∀ p, y p = 1 / 2 ∨ ∀ᶠ t in 𝓝 (level (side p)), radiusRatio k l (side p) t = 1

variable {k l : ℝ → ℝ} {c u v w : ℝ} {y : Leg X Y → ℝ}

namespace IsCouponProfile

/-- The radius of the coupon is positive. -/
theorem radius_pos (h : IsCouponProfile c u v k l) : 0 < c :=
  h.fst_eq u (left_mem_Icc.2 h.lt.le) ▸ h.pos u

/-- The bases of the coupon lie at the radius `c`. -/
theorem snd_eq_left (h : IsCouponProfile c u v k l) : l u = -c :=
  mul_right_cancel₀ (sub_pos.2 h.lt).ne' ((h.snd_eq u (left_mem_Icc.2 h.lt.le)).trans (by ring))

/-- At the upper base of the coupon the vertical radius is the radius of the coupon. -/
theorem snd_eq_right (h : IsCouponProfile c u v k l) : l v = c :=
  mul_right_cancel₀ (sub_pos.2 h.lt).ne' ((h.snd_eq v (right_mem_Icc.2 h.lt.le)).trans (by ring))

/-- The heights above or below the coupon. -/
theorem le_outward_mul (h : IsCouponProfile c u v k l) {top : Bool} {t : ℝ}
    (ht : if top then v ≤ t else t ≤ u) : c ≤ outward top * l t := by
  cases top
  · have := h.strictMono.monotone (show t ≤ u from ht)
    rw [h.snd_eq_left] at this
    simpa [outward] using le_neg.1 this
  · have := h.strictMono.monotone (show v ≤ t from ht)
    rw [h.snd_eq_right] at this
    simpa [outward] using this

/-- Outside the coupon the quotient of the two radii lies between `0` and `2`. -/
theorem radiusRatio_mem (h : IsCouponProfile c u v k l) {top : Bool} {t : ℝ}
    (ht : if top then v ≤ t else t ≤ u) (ht' : t ∈ Icc (0 : ℝ) 1) :
    radiusRatio k l top t ∈ Ioo (0 : ℝ) 2 := by
  have h1 := h.radius_pos.trans_le (h.le_outward_mul ht)
  have h2 := h.abs_lt t ht'
  refine ⟨div_pos h1 (h.pos t), (div_lt_iff₀ (h.pos t)).2 (lt_of_le_of_lt ?_ h2)⟩
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, show |outward top| = 1 by cases top <;> simp [outward], one_mul]

/-- At the bases of the coupon the two radii are equal. -/
theorem radiusRatio_base (h : IsCouponProfile c u v k l) (top : Bool) :
    radiusRatio k l top (if top then v else u) = 1 := by
  cases top
  · simp [radiusRatio, outward, h.snd_eq_left, h.fst_eq u (left_mem_Icc.2 h.lt.le),
      h.radius_pos.ne']
  · simp [radiusRatio, outward, h.snd_eq_right, h.fst_eq v (right_mem_Icc.2 h.lt.le),
      h.radius_pos.ne']

/-- The quotient of the two radii depends smoothly on the height. -/
theorem contDiff_radiusRatio (h : IsCouponProfile c u v k l) (top : Bool) :
    ContDiff ℝ ∞ (radiusRatio k l top) :=
  (contDiff_const.mul h.contDiff_snd).div h.contDiff_fst fun t => (h.pos t).ne'

/-- The heights of a leg. -/
theorem rayHeight_mem (h : IsCouponProfile c u v k l) (p : Leg X Y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : rayHeight u v p s ∈ Icc (0 : ℝ) 1 ∧
      if side p then v ≤ rayHeight u v p s else rayHeight u v p s ≤ u := by
  have h1 := h.zero_lt
  have h2 := h.lt
  have h3 := h.lt_one
  obtain ⟨h4, h5⟩ := hs
  rw [rayHeight]
  cases side p
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · simp only [if_true]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

end IsCouponProfile

/-- A leg runs from the base of the coupon to the face of the cube on its side. -/
theorem rayHeight_level (u v : ℝ) (p : Leg X Y) : rayHeight u v p (level (side p)) =
    level (side p) ∧ rayHeight u v p (level !(side p)) = if side p then v else u := by
  rw [rayHeight, rayHeight]
  cases side p <;> simp [level]

/-- The derivative of the height along a leg. -/
theorem hasDerivAt_rayHeight (u v : ℝ) (p : Leg X Y) (s : ℝ) :
    HasDerivAt (rayHeight u v p) (if side p then 1 - v else u) s := by
  unfold rayHeight
  cases side p
  · simpa using (hasDerivAt_id s).const_mul u
  · simpa using ((hasDerivAt_id s).const_mul (1 - v)).const_add v

/-- The height depends smoothly on the parameter of a leg. -/
theorem contDiff_rayHeight (u v : ℝ) (p : Leg X Y) : ContDiff ℝ ∞ (rayHeight u v p) := by
  unfold rayHeight
  split_ifs <;> fun_prop

/-- The derivative of the horizontal coordinate of the coupon. -/
theorem hasDerivAt_across_footStage {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (footStage k l u v y w).across
      ((1 - w) * (Real.pi / 2 / Real.cos (angle x) ^ 2 / 4) + w * (1 / 2)) x :=
  ((((hasDerivAt_slope hx).div_const 4).const_add (1 / 2)).const_mul (1 - w)).add
    ((((hasDerivAt_id x).div_const 2).const_add (1 / 4)).const_mul w)

/-- The width of the coupon is the interval from `1 / 4` to `3 / 4`. -/
theorem across_footStage (hw : w ∈ Icc (0 : ℝ) 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (footStage k l u v y w).across x) ∧
      StrictMonoOn (footStage k l u v y w).across (Icc 0 1) ∧
      (footStage k l u v y w).across 0 = 1 / 4 ∧ (footStage k l u v y w).across 1 = 3 / 4 := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (footStage k l u v y w).across x := fun x hx => by
    have h2 : 0 < Real.cos (angle x) := cos_angle_pos hx
    rw [(hasDerivAt_across_footStage hx).deriv]
    simpa using combo_lt_combo hw (show 0 < Real.pi / 2 / Real.cos (angle x) ^ 2 / 4 by positivity)
      (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨h1, strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun x hx =>
    (hasDerivAt_across_footStage hx).continuousAt.continuousWithinAt) fun x hx =>
      h1 x (interior_subset hx), ?_, ?_⟩
  · have h2 : KirbyStack.slope 0 = -1 := by
      rw [slope_eq (by norm_num), angle, show (2 * (0 : ℝ) - 1) * (Real.pi / 4) = -(Real.pi / 4) by
        ring, Real.tan_neg, Real.tan_pi_div_four]
    simp only [footStage, h2]
    ring
  · have h2 : KirbyStack.slope 1 = 1 := by
      rw [slope_eq (by norm_num), angle, show (2 * (1 : ℝ) - 1) * (Real.pi / 4) = Real.pi / 4 by
        ring, Real.tan_pi_div_four]
    simp only [footStage, h2]
    ring

/-- **The stages are ribbon diagrams.** -/
theorem IsFootEnds.isGood_footStage (hy : IsFootEnds k l y) (h : IsCouponProfile c u v k l)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    (footStage k l u v y w).IsGood (fun j => y (Sum.inl j)) fun j => y (Sum.inr j) := by
  obtain ⟨hd, hmono, h0, h1⟩ := across_footStage (k := k) (l := l) (u := u) (v := v) (y := y) hw
  have hu := h.zero_lt
  have huv := h.lt
  have hv := h.lt_one
  have hcont : ContDiff ℝ ∞ (footStage k l u v y w).across :=
    (contDiff_const.mul (contDiff_const.add (contDiff_slope.div_const 4))).add
      (contDiff_const.mul (contDiff_const.add (contDiff_id.div_const 2)))
  have hbase : ∀ p : Leg X Y, (footStage k l u v y w).place p (level !(side p)) = y p := fun p => by
    simp only [footStage, (rayHeight_level u v p).2, h.radiusRatio_base]
    ring
  refine {
    contDiff_place := fun p => (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      ((h.contDiff_radiusRatio _).comp (contDiff_rayHeight u v p))))).add contDiff_const
    contDiff_height := contDiff_rayHeight u v
    contDiff_across := hcont
    contDiff_half := contDiff_const
    deriv_across_pos := hd
    half_pos := fun _ _ => by simpa [footStage] using huv
    across_mem := fun x hx => ?_
    half_lt := fun _ _ => by constructor <;> simp only [footStage] <;> linarith
    deriv_height_pos := fun p s _ => ?_
    place_mem := fun p s hs => ?_
    height_free := fun p => (rayHeight_level u v p).1
    height_side := fun p s hs => ?_
    eq_of_curve_eq := fun p p' hp s hs s' hs' e1 e2 => ?_
    exists_attached := ?_
    eq_level := fun p s hs x hx e1 e2 => ?_
    place_free := fun p => ?_ }
  · have h2 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1
    have h3 := hmono.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2
    constructor <;> linarith
  · rw [(show HasDerivAt ((footStage k l u v y w).height p) _ s from
      hasDerivAt_rayHeight u v p s).deriv]
    split_ifs <;> linarith
  · obtain ⟨h2, h3⟩ := h.rayHeight_mem p hs
    have h4 := h.radiusRatio_mem h3 h2
    have h5 := hy.mem p
    refine mix_mem hw ?_ ⟨by linarith [h5.1], by linarith [h5.2]⟩
    have h6 : |(y p - 1 / 2) * radiusRatio k l (side p) (rayHeight u v p s)| < 1 / 4 * 2 := by
      rw [abs_mul, abs_of_pos h4.1]
      exact mul_lt_mul'' (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩) h4.2 (abs_nonneg _)
        h4.1.le
    obtain ⟨h7, h8⟩ := abs_lt.1 h6
    constructor <;> linarith
  · obtain ⟨h2, h3⟩ := h.rayHeight_mem p hs
    simp only [footStage]
    revert h3
    cases side p
    · simp only [Bool.false_eq_true, if_false, outward]
      intro h3
      linarith
    · simp only [if_true, outward]
      intro h3
      linarith
  · obtain ⟨h2, h3⟩ := h.rayHeight_mem p hs
    have h4 := h.radiusRatio_mem h3 h2
    have e3 : rayHeight u v p' s' = rayHeight u v p s := e2.symm
    simp only [footStage, e3, ← hp] at e1
    have h5 : 0 < (1 - w) * radiusRatio k l (side p) (rayHeight u v p s) + w := by
      simpa using combo_lt_combo hw h4.1 one_pos
    have h6 : y p = y p' := mul_left_cancel₀ h5.ne' (by linear_combination e1)
    rcases p with i | i <;> rcases p' with j | j <;> simp only [side, Sum.isRight_inl,
      Sum.isRight_inr, Bool.false_eq_true, Bool.true_eq_false] at hp
    · exact congrArg _ (hy.strictMono_inl.injective h6)
    · exact congrArg _ (hy.strictMono_inr.injective h6)
  · have h2 : ∀ p : Leg X Y, ∃ x ∈ Ioo (0 : ℝ) 1, (footStage k l u v y w).across x = y p := fun p =>
      intermediate_value_Ioo zero_le_one hcont.continuous.continuousOn
        (by rw [h0, h1]; exact hy.mem p)
    choose x hx hxy using h2
    have h3 : ∀ p p' : Leg X Y, y p < y p' → x p < x p' := fun p p' hp =>
      (hmono.lt_iff_lt (Ioo_subset_Icc_self (hx p)) (Ioo_subset_Icc_self (hx p'))).1
        (by rw [hxy, hxy]; exact hp)
    refine ⟨x, hx, fun i j hij => h3 _ _ (hy.strictMono_inl hij), fun i j hij =>
      h3 _ _ (hy.strictMono_inr hij), fun p => ⟨(hbase p).trans (hxy p).symm, ?_, ?_⟩⟩
    · show rayHeight u v p _ = (u + v) / 2 + _ * ((v - u) / 2)
      rw [(rayHeight_level u v p).2]
      cases side p <;> simp [outward] <;> ring
    · have h4 : deriv (footStage k l u v y w).half (x p) = 0 := deriv_const _ _
      rw [h4, mul_zero, mul_zero]
      refine mul_pos ?_ (hd _ (Ioo_subset_Icc_self (hx p)))
      rw [(show HasDerivAt ((footStage k l u v y w).height p) _ _ from
        hasDerivAt_rayHeight u v p _).deriv]
      split_ifs <;> linarith
  · obtain ⟨h2, h3⟩ := abs_le.1 e2
    simp only [footStage] at h2 h3
    obtain ⟨h4, h5⟩ := hs
    simp only [rayHeight] at h2 h3
    revert h2 h3
    cases side p
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, level, if_true]
      intro h2 h3
      exact le_antisymm h5 (le_of_mul_le_mul_left (by linarith) hu)
    · simp only [if_true, Bool.not_true, level, Bool.false_eq_true, if_false]
      intro h2 h3
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) (sub_pos.2 hv)) h4
  · have h2 : ∀ᶠ s in 𝓝 (level (side p)), y p = 1 / 2 ∨
        radiusRatio k l (side p) (rayHeight u v p s) = 1 := by
      rcases hy.eventually_eq p with h2 | h2
      · exact Filter.Eventually.of_forall fun _ => Or.inl h2
      · have h3 := (contDiff_rayHeight u v p).continuous.continuousAt (x := level (side p))
        rw [ContinuousAt, (rayHeight_level u v p).1] at h3
        exact (h3.eventually h2).mono fun _ => Or.inr
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with s hs
    have h3 : (footStage k l u v y w).place p s = y p := by
      rcases hs with hs | hs
      · simp only [footStage, hs]
        ring
      · simp only [footStage, hs]
        ring
    rw [h3]
    cases p <;> rfl

end FurtherNotions.RelativeHandlebody

end
