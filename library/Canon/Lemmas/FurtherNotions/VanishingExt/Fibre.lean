/-
The fibre of a tube about the zeros of a function, and its product neighbourhood.
-/
import Canon.Lemmas.FurtherNotions.VanishingExt.Tube

/-!
# The fibre of a tube

The fibre of a tube consists of points with a given value of `f` and a limit near the centre.  The
flows of the tube lead from the fibre to the points near the centre, to the zeros, to the other
fibres, and to a product neighbourhood.

## Main definitions

* `FurtherNotions.VanishingExt.Tube.fibre`, `FurtherNotions.VanishingExt.Tube.point`,
  `FurtherNotions.VanishingExt.Tube.foot`: the fibre, and the maps from it and to it.

## Main results

* `FurtherNotions.VanishingExt.Tube.map_point_and_norm_sub_le`,
  `FurtherNotions.VanishingExt.Tube.exists_norm_point_sub_limit_lt`: the value of `f`, and the distance
  from the limit.
* `FurtherNotions.VanishingExt.Tube.foot_mem_fibre`: the points near the centre come from the fibre.
* `FurtherNotions.VanishingExt.Tube.isProperMap_limit`: the limit is a proper map.
* `FurtherNotions.VanishingExt.Tube.exists_isOpen_image_stretch`: the image of the fibre is open in the
  closer fibre.
* `FurtherNotions.VanishingExt.Tube.exists_isOpenEmbedding_point`: the flows give an open embedding of
  the product of the fibre and a disc.
-/

open Set Filter Topology Metric

namespace FurtherNotions.VanishingExt

/-! ### The points that come from the fibre

Let `F` be the part of the fibre `f = η` of a tube whose points have a limit in the ball of radius
`ρ`. For a logarithm `s` with `Re s + |Im s| ≤ log η` the flows take a point `a` of `F` to a point
where `f` is `exp s`: first towards the zeros, then by the angle. It is close to the limit of `a`
when `Re s` is small, and every point near the centre arises in this way, from exactly one `a`. -/

namespace Tube

variable {E : Type*} [NormedAddCommGroup E] {f : E → ℂ} {x : E} (T : Tube f x) (η : ℝ)

/-- The **fibre** of a tube over `η` and the ball of radius `ρ` about the centre: the points where
`f` is `η` and whose limit lies in the ball. -/
def fibre (ρ : ℝ) : Set E := {a | a ∈ T.core ∧ f a = η ∧ T.limit a ∈ ball x ρ}

/-- A bound for the distance between the points of the tube over `η` that the flows join. -/
noncomputable def reach : ℝ := T.K * (2 + 2 / T.κ) * η ^ T.κ

/-- The logarithms `s` with `Re s + |Im s| ≤ log η`. -/
def sector (η : ℝ) : Set ℂ := {s | s.re + |s.im| ≤ Real.log η}

/-- The point over the logarithm `s` that comes from the point `a` over `η`: first stretch, then
turn. -/
noncomputable def point (a : E) (s : ℂ) : E := T.turn s.im (T.stretch (s.re - Real.log η) a)

/-- The point over `η` that comes from the point `b` over the logarithm `s`. -/
noncomputable def foot (b : E) (s : ℂ) : E := T.stretch (Real.log η - s.re) (T.turn (-s.im) b)

/-- The point over `η` that comes from the point over `s` that comes from `a` is `a`. -/
theorem foot_point (a : E) (s : ℂ) : T.foot η (T.point η a s) s = a := by
  rw [foot, point, ← T.turn_add, neg_add_cancel, T.turn_zero, ← T.stretch_add,
    sub_add_sub_cancel, sub_self, T.stretch_zero]

/-- The point over `s` that comes from the point over `η` that comes from `b` is `b`. -/
theorem point_foot (b : E) (s : ℂ) : T.point η (T.foot η b s) s = b := by
  rw [foot, point, ← T.stretch_add, sub_add_sub_cancel, sub_self, T.stretch_zero, ← T.turn_add,
    add_neg_cancel, T.turn_zero]

/-- The point over a logarithm depends continuously on the logarithm and the point of the fibre. -/
theorem continuous_point : Continuous fun p : E × ℂ => T.point η p.1 p.2 :=
  T.continuous_turn.comp ((Complex.continuous_im.comp continuous_snd).prodMk
    (T.continuous_stretch.comp (((Complex.continuous_re.comp continuous_snd).sub
      continuous_const).prodMk continuous_fst)))

/-- The point over `η` depends continuously on the logarithm and the point over it. -/
theorem continuous_foot : Continuous fun p : E × ℂ => T.foot η p.1 p.2 :=
  T.continuous_stretch.comp ((continuous_const.sub (Complex.continuous_re.comp
    continuous_snd)).prodMk (T.continuous_turn.comp
      ((Complex.continuous_im.comp continuous_snd).neg.prodMk continuous_fst)))

variable {T η} {ρ : ℝ} {a b : E} {s : ℂ}

/-- The logarithms of the sector have real part at most `log η`. -/
theorem re_le_log (hs : s ∈ sector η) : s.re ≤ Real.log η :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans hs

variable (T) in
/-- The reach is as small as one likes. -/
theorem exists_reach_lt {c : ℝ} (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ T.reach η < c := by
  have h1 : Tendsto T.reach (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto T.reach (𝓝 0) (𝓝 (T.reach 0)) :=
      ((Real.continuousAt_rpow_const 0 T.κ (Or.inr T.κ_pos.le)).const_mul _)
    rw [reach, Real.zero_rpow T.κ_pos.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h2, h3⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (h1.eventually (gt_mem_nhds hc))).exists
  exact ⟨η, h2, h3⟩

/-- In the sector the angle is small against the power of the absolute value. -/
theorem abs_im_mul_exp_le (hs : s ∈ sector η) :
    |s.im| * Real.exp (T.κ * s.re) ≤
      2 / T.κ * Real.exp (T.κ * ((Real.log η + s.re) / 2)) := by
  have hκ := T.κ_pos
  have h1 : T.κ / 2 * (Real.log η - s.re) ≤ Real.exp (T.κ / 2 * (Real.log η - s.re)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h2 : |s.im| ≤ 2 / T.κ * Real.exp (T.κ / 2 * (Real.log η - s.re)) := by
    have h3 : |s.im| ≤ Real.log η - s.re := by
      have : s.re + |s.im| ≤ Real.log η := hs
      linarith
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The distance that the point over `s` keeps from the zeros. -/
theorem exp_half_le (hη : 0 < η) (hs : s ∈ sector η) :
    Real.exp (T.κ * ((Real.log η + s.re) / 2)) ≤ η ^ T.κ := by
  rw [Real.rpow_def_of_pos hη, mul_comm]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ T.κ_pos.le)
  linarith [re_le_log hs]

section Complete

variable [CompleteSpace E]

/-- **The points of the tube over the logarithms.** The point over `s` that comes from `a` has the
value `exp s`, and its distance from the limit of `a` is small if `Re s` is. -/
theorem map_point_and_norm_sub_le (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) (ha : a ∈ T.fibre η ρ)
    (hs : s ∈ sector η) : f (T.point η a s) = Complex.exp s ∧ ‖T.point η a s - T.limit a‖ ≤
      T.K * (1 + 2 / T.κ) * Real.exp (T.κ * ((Real.log η + s.re) / 2)) := by
  have hκ := T.κ_pos
  have hK := T.K_nonneg
  have ht : s.re - Real.log η ≤ 0 := sub_nonpos.2 (re_le_log hs)
  set a' := T.stretch (s.re - Real.log η) a with ha'
  have h1 : f a' = Real.exp s.re := by
    rw [ha', map_stretch_of_nonpos ht ha.1, ha.2.1, ← Complex.ofReal_mul, Real.exp_sub,
      Real.exp_log hη, div_mul_cancel₀ _ hη.ne']
  have h2 : ‖f a'‖ ^ T.κ = Real.exp (T.κ * s.re) := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
  have h3 : Real.exp (T.κ * s.re) ≤ Real.exp (T.κ * ((Real.log η + s.re) / 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [re_le_log hs]) hκ.le)
  have h4 : ‖a' - T.limit a‖ ≤ T.K * Real.exp (T.κ * ((Real.log η + s.re) / 2)) := by
    have h5 := norm_limit_sub_le (stretch_mem_core ht ha.1)
    rw [T.limit_stretch, ← ha', h2, norm_sub_rev] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h3 hK)
  have h5 : T.K * |s.im| * ‖f a'‖ ^ T.κ ≤
      T.K * (2 / T.κ * Real.exp (T.κ * ((Real.log η + s.re) / 2))) := by
    rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_im_mul_exp_le hs) hK
  have h6 : ‖a' - T.limit a‖ + T.K * |s.im| * ‖f a'‖ ^ T.κ ≤
      T.K * (1 + 2 / T.κ) * Real.exp (T.κ * ((Real.log η + s.re) / 2)) :=
    (add_le_add h4 h5).trans (le_of_eq (by ring))
  have h7 : ‖a' - x‖ + T.K * |s.im| * ‖f a'‖ ^ T.κ < T.r := by
    have h8 := mem_ball_iff_norm.1 ha.2.2
    have h9 := norm_add_le (a' - T.limit a) (T.limit a - x)
    rw [sub_add_sub_cancel] at h9
    have h10 : T.K * (1 + 2 / T.κ) * Real.exp (T.κ * ((Real.log η + s.re) / 2)) ≤ T.reach η := by
      refine (mul_le_mul_of_nonneg_left (exp_half_le hη hs) (by positivity)).trans ?_
      rw [reach]
      gcongr
      norm_num
    linarith
  constructor
  · rw [point, T.map_turn _ _ h7, h1, Complex.ofReal_exp, ← Complex.exp_add, add_comm,
      Complex.re_add_im]
  · have h8 := norm_add_le (T.turn s.im a' - a') (a' - T.limit a)
    rw [sub_add_sub_cancel] at h8
    have h9 := T.norm_turn_sub_le s.im a' (mem_ball_iff_norm.2 (lt_of_le_of_lt
      (le_add_of_nonneg_right (by positivity)) h7))
    exact h8.trans (by linarith)

/-- The points of the tube over the logarithms come uniformly close to the limits. -/
theorem exists_norm_point_sub_limit_lt (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m : ℝ, ∀ a ∈ T.fibre η ρ, ∀ s ∈ sector η, s.re ≤ m →
      ‖T.point η a s - T.limit a‖ < δ := by
  have hκ := T.κ_pos
  have hK := T.K_nonneg
  have h1 : Tendsto (fun m : ℝ => T.K * (1 + 2 / T.κ) *
      Real.exp (T.κ * ((Real.log η + m) / 2))) atBot (𝓝 (T.K * (1 + 2 / T.κ) * 0)) :=
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hκ (Tendsto.atBot_div_const two_pos
      (tendsto_atBot_add_const_left _ _ tendsto_id)))).const_mul _
  rw [mul_zero] at h1
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  refine ⟨m, fun a ha s hs hsm => lt_of_le_of_lt ((map_point_and_norm_sub_le hη hρ ha hs).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))) hm⟩
  gcongr

/-- A point near the centre, over a logarithm in the sector, comes from a point of the fibre. -/
theorem foot_mem_fibre (hη : 0 < η) (hρ : ρ ≤ T.r) {r₁ : ℝ} (hr₁ : r₁ + T.reach η ≤ ρ)
    (hb : T.weight b < r₁) (hs : s ∈ sector η) (hfb : f b = Complex.exp s) :
    T.foot η b s ∈ T.fibre η ρ := by
  have hκ := T.κ_pos
  have hK := T.K_nonneg
  have h1 : ‖f b‖ ^ T.κ = Real.exp (T.κ * s.re) := by
    rw [hfb, Complex.norm_exp, ← Real.exp_mul, mul_comm]
  have h2 : T.K * |-s.im| * ‖f b‖ ^ T.κ ≤ T.K * (2 / T.κ) * η ^ T.κ := by
    rw [h1, abs_neg, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_im_mul_exp_le hs).trans ?_) hK
    exact mul_le_mul_of_nonneg_left (exp_half_le hη hs) (by positivity)
  have h0 : T.reach η = T.K * (2 / T.κ) * η ^ T.κ + 2 * (T.K * η ^ T.κ) := by
    rw [reach]
    ring
  have hKη : 0 ≤ T.K * η ^ T.κ := by positivity
  have h3 : ‖b - x‖ + T.K * |-s.im| * ‖f b‖ ^ T.κ < r₁ + T.K * (2 / T.κ) * η ^ T.κ :=
    add_lt_add_of_lt_of_le (lt_of_le_of_lt (T.norm_sub_le_weight b) hb) h2
  set c := T.turn (-s.im) b with hc
  have h4 : f c = Real.exp s.re := by
    rw [hc, T.map_turn _ _ (h3.trans_le (by linarith)), hfb, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp
  have h5 : ‖c - x‖ < r₁ + T.K * (2 / T.κ) * η ^ T.κ := by
    have h6 := norm_add_le (c - b) (b - x)
    rw [sub_add_sub_cancel] at h6
    have h7 := T.norm_turn_sub_le (-s.im) b (mem_ball_iff_norm.2 (lt_of_le_of_lt
      (T.norm_sub_le_weight b) (hb.trans_le (by
        have : 0 ≤ T.reach η := by rw [reach]; positivity
        linarith))))
    linarith
  have hu : 0 ≤ Real.log η - s.re := sub_nonneg.2 (re_le_log hs)
  have h6 : T.K * |Real.exp (T.κ * (Real.log η - s.re)) - 1| * ‖f c‖ ^ T.κ ≤ T.K * η ^ T.κ := by
    rw [h4, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [sub_mul, ← Real.exp_add, Real.rpow_def_of_pos hη, one_mul]
    refine (sub_le_self _ (Real.exp_pos _).le).trans (le_of_eq ?_)
    congr 1
    ring
  have h7 : ‖c - x‖ + T.K * |Real.exp (T.κ * (Real.log η - s.re)) - 1| * ‖f c‖ ^ T.κ <
      r₁ + T.K * (2 / T.κ) * η ^ T.κ + T.K * η ^ T.κ := add_lt_add_of_lt_of_le h5 h6
  have h8 : f (T.foot η b s) = η := by
    rw [foot, T.map_stretch _ _ (h7.trans_le (by linarith)), h4, ← Complex.ofReal_mul,
      ← Real.exp_add, sub_add_cancel, Real.exp_log hη]
  have h9 : T.weight (T.foot η b s) < ρ := by
    have h10 := norm_add_le (T.foot η b s - c) (c - x)
    rw [sub_add_sub_cancel] at h10
    have h11 := T.norm_stretch_sub_le (Real.log η - s.re) c
      (mem_ball_iff_norm.2 (h5.trans_le (by linarith)))
    rw [weight, h8, Complex.norm_real, Real.norm_of_nonneg hη.le]
    simp only [foot, ← hc] at h10 ⊢
    linarith
  have h10 : T.foot η b s ∈ T.core := h9.trans_le hρ
  exact ⟨h10, h8, mem_ball_iff_norm.2 (lt_of_le_of_lt (norm_limit_sub_center_le h10) h9)⟩

end Complete

/-! ### The maps of the fibre to the zeros and to the other fibres

The limit is a proper map from the fibre of a tube to the zeros of the function, and the flow
towards the zeros maps the fibre onto an open part of a fibre closer to the zeros. -/

/-- The reach is at least `2 K η ^ κ`. -/
theorem two_mul_rpow_le_reach (hη : 0 < η) : 2 * (T.K * η ^ T.κ) ≤ T.reach η := by
  have hκ := T.κ_pos
  have h1 : 0 ≤ T.K * (2 / T.κ) * η ^ T.κ := mul_nonneg (mul_nonneg T.K_nonneg (by positivity))
    (by positivity)
  rw [reach]
  linarith

/-- At the points where `f` is `η` the power `‖f‖ ^ κ` is `η ^ κ`. -/
theorem norm_map_rpow_of_mem_fibre (hη : 0 < η) {a : E} (ha : f a = η) :
    ‖f a‖ ^ T.κ = η ^ T.κ := by
  rw [ha, Complex.norm_real, Real.norm_of_nonneg hη.le]

section Complete

variable [CompleteSpace E]

/-- The points of the core whose limit lies in a ball form an open set. -/
theorem isOpen_core_inter_limit : IsOpen {a | a ∈ T.core ∧ T.limit a ∈ ball x ρ} :=
  continuousOn_limit.isOpen_inter_preimage T.isOpen_core isOpen_ball

/-- The flow towards the zeros maps the fibre onto an open part of a closer fibre. -/
theorem exists_isOpen_image_stretch (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {t : ℝ} (ht : t ≤ 0) :
    ∃ V : Set E, IsOpen V ∧ V ⊆ ball x T.r ∧
      T.stretch t '' T.fibre η ρ = V ∩ {b | f b = (Real.exp t : ℂ) * η} := by
  have hK := T.K_nonneg
  let w : E → ℝ := fun b => ‖b - x‖ + T.K * |Real.exp (T.κ * -t) - 1| * ‖f b‖ ^ T.κ
  have hw : ContinuousOn w (ball x T.r) :=
    ((continuous_id.sub continuous_const).norm.continuousOn).add
      (continuousOn_const.mul (T.continuousOn.norm.rpow_const fun _ _ => Or.inr T.κ_pos.le))
  have hc : Continuous (T.stretch (-t)) :=
    T.continuous_stretch.comp (Continuous.prodMk_right (-t))
  refine ⟨(ball x T.r ∩ w ⁻¹' Iio T.r) ∩ T.stretch (-t) ⁻¹' {a | a ∈ T.core ∧ T.limit a ∈ ball x ρ},
    (hw.isOpen_inter_preimage isOpen_ball isOpen_Iio).inter (isOpen_core_inter_limit.preimage hc),
    fun b hb => hb.1.1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h1 : f (T.stretch t a) = (Real.exp t : ℂ) * η := by
      rw [map_stretch_of_nonpos ht ha.1, ha.2.1]
    have h2 : w (T.stretch t a) < T.r := by
      have h3 := norm_limit_sub_stretch_le ht ha.1
      have h4 := norm_add_le (T.stretch t a - T.limit a) (T.limit a - x)
      rw [sub_add_sub_cancel, norm_sub_rev _ (T.limit a)] at h4
      have h5 := mem_ball_iff_norm.1 ha.2.2
      have h6 := two_mul_rpow_le_reach (T := T) hη
      have h7 : 0 ≤ T.K * η ^ T.κ := by positivity
      rw [norm_map_rpow_of_mem_fibre hη ha.2.1] at h3
      have h8 : T.K * |Real.exp (T.κ * -t) - 1| * ‖f (T.stretch t a)‖ ^ T.κ =
          T.K * η ^ T.κ - T.K * Real.exp (T.κ * t) * η ^ T.κ := by
        rw [h1, norm_exp_mul_rpow, Complex.norm_real, Real.norm_of_nonneg hη.le, abs_of_nonneg
          (sub_nonneg.2 (Real.one_le_exp (mul_nonneg T.κ_pos.le (neg_nonneg.2 ht))))]
        have h9 : Real.exp (T.κ * -t) * Real.exp (T.κ * t) = 1 := by
          rw [← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
        linear_combination T.K * η ^ T.κ * h9
      simp only [w]
      linarith
    refine ⟨⟨⟨T.core_subset_ball (stretch_mem_core ht ha.1), h2⟩, ?_⟩, h1⟩
    rw [mem_preimage, ← T.stretch_add, neg_add_cancel, T.stretch_zero]
    exact ⟨ha.1, ha.2.2⟩
  · rintro b ⟨⟨⟨-, hb⟩, hb'⟩, hfb⟩
    refine ⟨T.stretch (-t) b, ⟨hb'.1, ?_, hb'.2⟩, by
      rw [← T.stretch_add, add_neg_cancel, T.stretch_zero]⟩
    rw [T.map_stretch _ _ hb, show f b = (Real.exp t : ℂ) * η from hfb, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one,
      one_mul]

end Complete

section Proper

variable [ProperSpace E]

/-- **The limit is a proper map** from the fibre to the zeros in the ball. -/
theorem isProperMap_limit (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) :
    IsProperMap fun a : T.fibre η ρ =>
      (⟨T.limit a, a.2.2.2, map_limit a.2.1⟩ : {b | b ∈ ball x ρ ∧ f b = 0}) := by
  have h1 := two_mul_rpow_le_reach (T := T) hη
  have hK : 0 ≤ T.K * η ^ T.κ := mul_nonneg T.K_nonneg (by positivity)
  have hlim : ∀ a ∈ T.fibre η ρ, ‖T.limit a - a‖ ≤ T.K * η ^ T.κ := fun a ha => by
    have h2 := norm_limit_sub_le ha.1
    rwa [norm_map_rpow_of_mem_fibre hη ha.2.1] at h2
  refine isProperMap_iff_ultrafilter.2 ⟨Continuous.subtype_mk
    ((continuousOn_limit.mono fun a ha => ha.1).domRestrict) _, fun 𝒰 y hy => ?_⟩
  have hy' : Tendsto (fun a : T.fibre η ρ => T.limit a) 𝒰 (𝓝 y) :=
    (continuous_subtype_val.tendsto y).comp hy
  -- the ultrafilter lives on a compact ball
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ, 0 < δ ∧ ‖(y : E) - x‖ + δ < ρ := by
    have h2 := mem_ball_iff_norm.1 y.2.1
    exact ⟨(ρ - ‖(y : E) - x‖) / 2, by linarith, by linarith⟩
  set c := ‖(y : E) - x‖ + δ + T.K * η ^ T.κ with hc
  have h2 : ∀ᶠ a : T.fibre η ρ in 𝒰, (a : E) ∈ closedBall x c := by
    filter_upwards [hy'.eventually (ball_mem_nhds _ hδ0)] with a ha
    have h3 := norm_add_le ((a : E) - T.limit a) (T.limit a - x)
    have h4 := norm_add_le (T.limit a - y) (y - x)
    rw [sub_add_sub_cancel] at h3 h4
    rw [norm_sub_rev (a : E) (T.limit a)] at h3
    have h5 := mem_ball_iff_norm.1 ha
    exact mem_closedBall_iff_norm.2 (by linarith [hlim a a.2])
  obtain ⟨a, ha, hle⟩ := (isCompact_closedBall x c).ultrafilter_le_nhds
    (𝒰.map ((↑) : T.fibre η ρ → E)) (le_principal_iff.2 h2)
  have hta : Tendsto ((↑) : T.fibre η ρ → E) 𝒰 (𝓝 a) := hle
  have har : a ∈ ball x T.r := closedBall_subset_ball (by linarith) ha
  have hfa : f a = η := by
    refine tendsto_nhds_unique
      ((T.continuousOn.continuousAt (isOpen_ball.mem_nhds har)).tendsto.comp hta)
      (tendsto_const_nhds.congr fun a => a.2.2.1.symm)
  have hac : a ∈ T.core := by
    have h4 := mem_closedBall_iff_norm.1 ha
    simp only [core, weight, mem_ofPred_eq, norm_map_rpow_of_mem_fibre (T := T) hη hfa]
    linarith
  have hay : T.limit a = y := tendsto_nhds_unique
    ((continuousOn_limit.continuousAt (T.isOpen_core.mem_nhds hac)).tendsto.comp hta) hy'
  have haF : a ∈ T.fibre η ρ := ⟨hac, hfa, hay ▸ y.2.1⟩
  exact ⟨⟨a, haF⟩, Subtype.ext hay, tendsto_subtype_rng.2 hta⟩

end Proper

/-! ### The product neighbourhood

The flows of a tube identify a neighbourhood of its fibre with the product of the fibre and a
disc. -/

variable [CompleteSpace E]

/-- For small `w` the flows can be used on the fibre. -/
theorem point_of_norm_lt (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {w : ℂ}
    (hw : ‖w‖ < 1 / (4 * T.κ)) {a : E} (ha : a ∈ T.fibre η ρ) :
    f (T.point η a (Real.log η + w)) = η * Complex.exp w ∧
      ‖T.point η a (Real.log η + w) - x‖ + T.K * |-w.im| *
        ‖f (T.point η a (Real.log η + w))‖ ^ T.κ < T.r ∧
      ‖T.turn (-w.im) (T.point η a (Real.log η + w)) - x‖ +
        T.K * |Real.exp (T.κ * -w.re) - 1| *
          ‖f (T.point η a (Real.log η + w))‖ ^ T.κ < T.r := by
  have hκ := T.κ_pos
  have hK := T.K_nonneg
  have hL : 0 ≤ T.K * η ^ T.κ := by positivity
  have hreach : T.reach η = 2 * (T.K * η ^ T.κ) + 2 * (T.K * η ^ T.κ / T.κ) := by
    rw [reach]
    field_simp
  have hLκ : 0 ≤ T.K * η ^ T.κ / T.κ := by positivity
  -- the size of the logarithm
  have hre : |T.κ * w.re| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hκ]
    have h1 := mul_lt_mul_of_pos_left ((Complex.abs_re_le_norm w).trans_lt hw) hκ
    refine h1.le.trans (le_of_eq ?_)
    field_simp
  have him : |w.im| ≤ 1 / (4 * T.κ) := ((Complex.abs_im_le_norm w).trans_lt hw).le
  have he : |Real.exp (T.κ * w.re) - 1| ≤ 1 / 2 :=
    (Real.abs_exp_sub_one_le (hre.trans (by norm_num))).trans (by linarith)
  have he' : Real.exp (T.κ * w.re) ≤ 2 := by linarith [(abs_le.1 he).2]
  -- first stretch
  have h1 : ‖a - x‖ < ρ + T.K * η ^ T.κ := by
    have h2 := norm_limit_sub_le ha.1
    rw [norm_map_rpow_of_mem_fibre hη ha.2.1] at h2
    have h3 := norm_add_le (a - T.limit a) (T.limit a - x)
    rw [sub_add_sub_cancel, norm_sub_rev a (T.limit a)] at h3
    linarith [mem_ball_iff_norm.1 ha.2.2]
  have h2 : T.K * |Real.exp (T.κ * w.re) - 1| * ‖f a‖ ^ T.κ ≤ T.K * η ^ T.κ / 2 := by
    rw [norm_map_rpow_of_mem_fibre hη ha.2.1, mul_right_comm]
    exact (mul_le_mul_of_nonneg_left he hL).trans (le_of_eq (by ring))
  set c := T.stretch w.re a with hc
  have h3 : f c = (Real.exp w.re : ℂ) * η := by
    rw [hc, T.map_stretch _ _ (by linarith), ha.2.1]
  have h4 : ‖c - x‖ < ρ + T.K * η ^ T.κ + T.K * η ^ T.κ / 2 := by
    have h5 := norm_add_le (c - a) (a - x)
    rw [sub_add_sub_cancel] at h5
    linarith [T.norm_stretch_sub_le w.re a (T.core_subset_ball ha.1)]
  have h5 : ‖f c‖ ^ T.κ = Real.exp (T.κ * w.re) * η ^ T.κ := by
    rw [h3, norm_exp_mul_rpow, Complex.norm_real, Real.norm_of_nonneg hη.le]
  -- then turn
  have h6 : T.K * |w.im| * ‖f c‖ ^ T.κ ≤ T.K * η ^ T.κ / T.κ / 2 := by
    rw [h5]
    calc T.K * |w.im| * (Real.exp (T.κ * w.re) * η ^ T.κ)
        ≤ T.K * (1 / (4 * T.κ)) * (2 * η ^ T.κ) := by gcongr
      _ = _ := by field_simp; norm_num
  have hpt : T.point η a (Real.log η + w) = T.turn w.im c := by
    simp [point, hc]
  have h7 : f (T.turn w.im c) = η * Complex.exp w := by
    rw [T.map_turn _ _ (by linarith), h3, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
      add_comm _ (w.re : ℂ), Complex.re_add_im, mul_comm]
  have h8 : ‖f (T.turn w.im c)‖ = ‖f c‖ := by
    rw [h7, h3, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [hpt, h8]
  refine ⟨h7, ?_, ?_⟩
  · have h9 := norm_add_le (T.turn w.im c - c) (c - x)
    rw [sub_add_sub_cancel] at h9
    have h10 := T.norm_turn_sub_le w.im c (mem_ball_iff_norm.2 (by linarith))
    rw [abs_neg]
    linarith
  · rw [← T.turn_add, neg_add_cancel, T.turn_zero, h5]
    have h9 : T.K * |Real.exp (T.κ * -w.re) - 1| * (Real.exp (T.κ * w.re) * η ^ T.κ) ≤
        T.K * η ^ T.κ / 2 := by
      have h10 : |Real.exp (T.κ * -w.re) - 1| * Real.exp (T.κ * w.re) =
          |Real.exp (T.κ * w.re) - 1| := by
        rw [← abs_of_pos (Real.exp_pos (T.κ * w.re)), ← abs_mul, abs_of_pos (Real.exp_pos _),
          sub_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, one_mul, abs_sub_comm]
      calc _ = T.K * η ^ T.κ * (|Real.exp (T.κ * -w.re) - 1| * Real.exp (T.κ * w.re)) := by ring
        _ ≤ _ := by
          rw [h10]
          exact (mul_le_mul_of_nonneg_left he hL).trans (le_of_eq (by ring))
    linarith

/-- **The product neighbourhood of the fibre**: the flows map the product of a disc and the fibre
homeomorphically onto an open set. -/
theorem exists_isOpenEmbedding_point (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) :
    ∃ ε > 0, IsOpenEmbedding fun p : ball (0 : ℂ) ε × T.fibre η ρ =>
      T.point η p.2 (Real.log η + p.1) := by
  have hκ := T.κ_pos
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  refine ⟨min (1 / (4 * T.κ)) 1, by positivity, ?_⟩
  set ε := min (1 / (4 * T.κ)) 1 with hε
  have hw1 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) ε → ‖w‖ < 1 / (4 * T.κ) := fun hw =>
    (mem_ball_zero_iff.1 hw).trans_le (min_le_left _ _)
  have hlog : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) ε → Complex.log (Complex.exp w) = w := fun {w} hw => by
    have h1 := (Complex.abs_im_le_norm w).trans_lt
      ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
    have h2 := Real.two_le_pi
    exact Complex.log_exp (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (T.continuous_point η).comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_fst)))
  · rintro ⟨⟨w, hw⟩, ⟨a, ha⟩⟩ ⟨⟨w', hw'⟩, ⟨a', ha'⟩⟩ h
    simp only at h
    have h1 := (point_of_norm_lt hη hρ (hw1 hw) ha).1
    rw [h, (point_of_norm_lt hη hρ (hw1 hw') ha').1] at h1
    have h2 : w' = w := by rw [← hlog hw', mul_left_cancel₀ hη' h1, hlog hw]
    subst h2
    have h3 : a = a' := by rw [← T.foot_point η a, h, T.foot_point]
    subst h3
    rfl
  · refine isOpenMap_iff_nhds_le.2 fun ⟨⟨w, hw⟩, ⟨a, ha⟩⟩ s hs => ?_
    obtain ⟨h0, h0', h0''⟩ := point_of_norm_lt hη hρ (hw1 hw) ha
    simp only
    set b₀ := T.point η a (Real.log η + w) with hb₀
    -- the inverse map
    let W : E → ℂ := fun b => Complex.log (f b / η)
    let G : E → E := fun b => T.foot η b (Real.log η + W b)
    have hb₀r : b₀ ∈ ball x T.r := mem_ball_iff_norm.2 (lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg T.K_nonneg (abs_nonneg _)) (by positivity))) h0')
    have hfc : ContinuousAt f b₀ := T.continuousOn.continuousAt (isOpen_ball.mem_nhds hb₀r)
    have hfw : f b₀ / η = Complex.exp w := by rw [h0, mul_div_cancel_left₀ _ hη']
    have hWb : W b₀ = w := by
      simp only [W, hfw, hlog hw]
    have hWc : ContinuousAt W b₀ := by
      refine (hfc.div_const _).clog ?_
      rw [hfw, Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hlog hw]
      have h1 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt
        ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _)))
      exact ⟨by linarith [Real.two_le_pi], Complex.exp_ne_zero _⟩
    have hGb : G b₀ = a := by
      change T.foot η b₀ (Real.log η + W b₀) = a
      rw [hWb]
      exact T.foot_point η a _
    have hGc : ContinuousAt G b₀ := (T.continuous_foot η).continuousAt.comp
      (continuousAt_id.prodMk (continuousAt_const.add hWc))
    have hnc : ContinuousAt (fun b => ‖f b‖ ^ T.κ) b₀ := hfc.norm.rpow_const (Or.inr hκ.le)
    -- nearby points lie in the image
    have hind := (IsInducing.subtypeVal (t := ball (0 : ℂ) ε)).prodMap
      (IsInducing.subtypeVal (t := T.fibre η ρ))
    rw [mem_map, hind.nhds_eq_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    have h1 : ∀ᶠ b in 𝓝 b₀, (W b, G b) ∈ t := (hWc.prodMk hGc).eventually
      (by simp only [hWb, hGb]; exact ht)
    have h2 : ∀ᶠ b in 𝓝 b₀, W b ∈ ball (0 : ℂ) ε :=
      hWc.eventually (isOpen_ball.mem_nhds (by rwa [hWb]))
    have h3 : ∀ᶠ b in 𝓝 b₀, G b ∈ T.core ∧ T.limit (G b) ∈ ball x ρ :=
      hGc.eventually (isOpen_core_inter_limit.mem_nhds (by rw [hGb]; exact ⟨ha.1, ha.2.2⟩))
    have h4 : ∀ᶠ b in 𝓝 b₀, ‖b - x‖ + T.K * |-(W b).im| * ‖f b‖ ^ T.κ < T.r := by
      have h6 : ContinuousAt (fun b => ‖b - x‖ + T.K * |-(W b).im| * ‖f b‖ ^ T.κ) b₀ :=
        (continuousAt_id.sub continuousAt_const).norm.add ((continuousAt_const.mul
          (Complex.continuous_im.continuousAt.comp hWc).neg.abs).mul hnc)
      exact h6.eventually (gt_mem_nhds (by simpa only [hWb] using h0'))
    have h5 : ∀ᶠ b in 𝓝 b₀, ‖T.turn (-(W b).im) b - x‖ +
        T.K * |Real.exp (T.κ * -(W b).re) - 1| * ‖f b‖ ^ T.κ < T.r := by
      have h6 : ContinuousAt (fun b => T.turn (-(W b).im) b) b₀ :=
        T.continuous_turn.continuousAt.comp
          ((Complex.continuous_im.continuousAt.comp hWc).neg.prodMk continuousAt_id)
      have h7 : ContinuousAt (fun b => |Real.exp (T.κ * -(W b).re) - 1|) b₀ :=
        ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hWc).neg).rexp.sub
          continuousAt_const).abs
      have h8 : ContinuousAt (fun b => ‖T.turn (-(W b).im) b - x‖ +
          T.K * |Real.exp (T.κ * -(W b).re) - 1| * ‖f b‖ ^ T.κ) b₀ :=
        (h6.sub continuousAt_const).norm.add ((continuousAt_const.mul h7).mul hnc)
      exact h8.eventually (gt_mem_nhds (by simpa only [hWb] using h0''))
    have h6 : ∀ᶠ b in 𝓝 b₀, f b ≠ 0 := hfc.eventually_ne (by
      rw [h0]
      exact mul_ne_zero hη' (Complex.exp_ne_zero _))
    filter_upwards [h1, h2, h3, h4, h5, h6] with b h1 h2 h3 h4 h5 h6
    have h7 : f b = η * Complex.exp (W b) := by
      rw [Complex.exp_log (div_ne_zero h6 hη'), mul_div_cancel₀ _ hη']
    have h8 : G b ∈ T.fibre η ρ := by
      refine ⟨h3.1, ?_, h3.2⟩
      have h9 : f (T.turn (-(W b).im) b) = (Real.exp (W b).re : ℂ) * η := by
        rw [T.map_turn _ _ h4, h7, mul_left_comm, ← Complex.exp_add, Complex.ofReal_exp, mul_comm]
        congr 2
        apply Complex.ext <;> simp
      have h10 : ‖f (T.turn (-(W b).im) b)‖ = ‖f b‖ := by
        rw [h9, h7, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      have h11 : G b = T.stretch (-(W b).re) (T.turn (-(W b).im) b) := by
        simp [G, foot]
      rw [h11, T.map_stretch _ _ (by rwa [h10]), h9, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    have h9 := hts (show ((⟨W b, h2⟩, ⟨G b, h8⟩) : ball (0 : ℂ) ε × T.fibre η ρ) ∈ _ from h1)
    simpa only [mem_preimage, G, T.point_foot] using h9

end Tube

end FurtherNotions.VanishingExt
