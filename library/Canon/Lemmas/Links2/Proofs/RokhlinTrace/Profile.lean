import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.Ball

/-!
# Pushing the unit ball outwards

A smooth function `c ≤ 1` on the 3-sphere is given. The open unit ball of four-space is pushed
along the rays from the origin, to infinity over the points of the sphere where `c` is negative and
to a finite distance over the points where `c` is positive. The map is smooth with bijective
differential on the open ball, and also at the boundary points of the second kind.

## Main definitions

* `Published2.Links.RokhlinTrace.push`: the map.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree)
open Canon.SpinBall (V)
open Canon.SpinBall.Ball (direction coe_direction contMDiffOn_direction)

variable (c : SphereThree → ℝ)

/-- A smooth function on the unit ball that is zero exactly at the points of the unit sphere where
`c` is at most zero, and `2 c` at the other points of the sphere. -/
def rim (x : V) : ℝ :=
  c (direction x) + √(c (direction x) ^ 2 + (1 - ‖x‖ ^ 2))

/-- The exponent of the push. -/
def lift (x : V) : ℝ :=
  Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) * (2 / rim c x + (1 - c (direction x)))

/-- The unit ball is pushed outwards along the rays from the origin. -/
def push (x : V) : V :=
  Real.exp (lift c x - 2) • x

variable {c}

theorem rim_pos {x : V} (hx : ‖x‖ ≤ 1) (h : ‖x‖ < 1 ∨ 0 < c (direction x)) : 0 < rim c x := by
  have h1 : |c (direction x)| ≤ √(c (direction x) ^ 2 + (1 - ‖x‖ ^ 2)) :=
    Real.abs_le_sqrt (by nlinarith [norm_nonneg x])
  unfold rim
  rcases h with h | h
  · have h2 : |c (direction x)| < √(c (direction x) ^ 2 + (1 - ‖x‖ ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg x])
    linarith [neg_abs_le (c (direction x))]
  · linarith [abs_nonneg (c (direction x))]

/-- The direction of a positive multiple of a point is that of the point. -/
theorem direction_smul {s : ℝ} (hs : 0 < s) {x : V} (hx : x ≠ 0) :
    direction (s • x) = direction x := Subtype.ext (by
  rw [coe_direction (smul_ne_zero hs.ne' hx), coe_direction hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one])

theorem rim_smul {s : ℝ} (hs : 0 < s) {x : V} (hx : x ≠ 0) :
    rim c (s • x) = c (direction x) + √(c (direction x) ^ 2 + (1 - s ^ 2 * ‖x‖ ^ 2)) := by
  rw [rim, direction_smul hs hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The derivative of a function along a ray. -/
theorem hasDerivAt_comp_smul {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f x x) 1 := by
  have h := (show HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) from by
    rw [one_smul]
    exact hf.hasFDerivAt).comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const x)
  rw [one_smul] at h
  exact h

section Smooth

variable (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c)

include hc

theorem contDiffAt_comp_direction {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => c (direction x)) x :=
  ((hc _).comp x (contMDiffOn_direction.contMDiffAt
    (isOpen_compl_singleton.mem_nhds hx))).contDiffAt

theorem contDiffAt_rim {x : V} (hx : x ≠ 0) (h : 0 < c (direction x) ^ 2 + (1 - ‖x‖ ^ 2)) :
    ContDiffAt ℝ ∞ (rim c) x :=
  (contDiffAt_comp_direction hc hx).add ((((contDiffAt_comp_direction hc hx).pow 2).add
    (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ))).sqrt h.ne')

/-- The exponent is smooth at the points which are not pushed to infinity. -/
theorem contDiffAt_lift {x : V} (hx : ‖x‖ ≤ 1) (h : ‖x‖ < 1 ∨ 0 < c (direction x)) :
    ContDiffAt ℝ ∞ (lift c) x := by
  by_cases h0 : x = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 x, ‖y‖ < 1 / 2 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp [h0])
    filter_upwards [h1] with y hy
    rw [lift, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_mul]
  · have h1 : 0 < c (direction x) ^ 2 + (1 - ‖x‖ ^ 2) := by
      rcases h with h | h
      · nlinarith [norm_nonneg x, sq_nonneg (c (direction x))]
      · nlinarith [norm_nonneg x, pow_pos h 2]
    exact (Real.smoothTransition.contDiffAt.comp x ((contDiffAt_const.mul
      (contDiffAt_id.norm_sq ℝ)).sub contDiffAt_const)).mul ((contDiffAt_const.div
        (contDiffAt_rim hc h0 h1) (rim_pos hx h).ne').add
          (contDiffAt_const.sub (contDiffAt_comp_direction hc h0)))

/-- The push is smooth at the points which are not pushed to infinity. -/
theorem contDiffAt_push {x : V} (hx : ‖x‖ ≤ 1) (h : ‖x‖ < 1 ∨ 0 < c (direction x)) :
    ContDiffAt ℝ ∞ (push c) x :=
  (((contDiffAt_lift hc hx h).sub contDiffAt_const).exp).smul contDiffAt_id

end Smooth

theorem norm_push (x : V) : ‖push c x‖ = Real.exp (lift c x - 2) * ‖x‖ := by
  rw [push, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem push_ne_zero {x : V} (hx : x ≠ 0) : push c x ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' hx

theorem push_zero : push c 0 = 0 :=
  smul_zero _

theorem direction_push {x : V} (hx : x ≠ 0) : direction (push c x) = direction x :=
  direction_smul (Real.exp_pos _) hx

theorem log_norm_push {x : V} (hx : x ≠ 0) :
    Real.log ‖push c x‖ = lift c x - 2 + Real.log ‖x‖ := by
  rw [norm_push, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hx), Real.log_exp]

/-- At the points of the sphere where `c` is positive, the logarithm of the norm of the push. -/
theorem log_norm_push_of_norm_eq {x : V} (hx : ‖x‖ = 1) (h : 0 < c (direction x)) :
    Real.log ‖push c x‖ = (c (direction x))⁻¹ - 1 - c (direction x) := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  rw [log_norm_push h0, hx, Real.log_one, lift, hx,
    Real.smoothTransition.one_of_one_le (by norm_num),
    rim, hx, one_pow, sub_self, add_zero, add_zero, Real.sqrt_sq h.le]
  field_simp
  ring

/-! ### The push grows along the rays -/

section Rays

variable (h1 : ∀ y, c y ≤ 1)

include h1

/-- Along a ray the exponent grows. -/
theorem lift_smul_le {x : V} (hx : x ≠ 0) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t * ‖x‖ ≤ 1) (h : t * ‖x‖ < 1 ∨ 0 < c (direction x)) :
    lift c (s • x) ≤ lift c (t • x) := by
  have ht0 := hs.trans_le hst
  have hn {r : ℝ} (hr : 0 < r) : ‖r • x‖ = r * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hp : 0 < rim c (t • x) := rim_pos (by rwa [hn ht0]) (by rwa [hn ht0, direction_smul ht0 hx])
  have hsq : s ^ 2 * ‖x‖ ^ 2 ≤ t ^ 2 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hst 2) (sq_nonneg _)
  have hr : rim c (t • x) ≤ rim c (s • x) := by
    rw [rim_smul ht0 hx, rim_smul hs hx]
    gcongr
  unfold lift
  rw [direction_smul hs hx, direction_smul ht0 hx]
  refine mul_le_mul (Real.smoothTransition.monotone ?_) ?_ ?_ (Real.smoothTransition.nonneg _)
  · rw [hn hs, hn ht0, mul_pow, mul_pow]
    linarith
  · have := div_le_div_of_nonneg_left zero_le_two hp hr
    linarith
  · exact add_nonneg (div_nonneg zero_le_two (hp.trans_le hr).le) (sub_nonneg.2 (h1 _))

/-- Along a ray the push reaches furthest at the sphere. -/
theorem log_norm_push_le {x : V} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) (h : 0 < c (direction x)) :
    Real.log ‖push c x‖ ≤ (c (direction x))⁻¹ - 1 - c (direction x) := by
  have hn := norm_pos_iff.2 hx0
  have hi : 0 < ‖x‖⁻¹ := inv_pos.2 hn
  have h2 := lift_smul_le h1 hx0 one_pos ((one_le_inv₀ hn).2 hx)
    (inv_mul_cancel₀ hn.ne').le (.inr h)
  have h3 := log_norm_push_of_norm_eq (c := c) (x := ‖x‖⁻¹ • x)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rwa [direction_smul hi hx0])
  rw [direction_smul hi hx0, log_norm_push (smul_ne_zero hi.ne' hx0), norm_smul, norm_inv,
    norm_norm, inv_mul_cancel₀ hn.ne', Real.log_one] at h3
  rw [one_smul] at h2
  rw [log_norm_push hx0]
  linarith [Real.log_nonpos hn.le hx]

/-- The derivative of the exponent along the ray is not negative. -/
theorem fderiv_lift_nonneg (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ ≤ 1)
    (h : ‖x‖ < 1 ∨ 0 < c (direction x)) : 0 ≤ fderiv ℝ (lift c) x x := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]
  have hd := hasDerivAt_comp_smul ((contDiffAt_lift hc hx h).differentiableAt (by simp))
  refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have h4 := lift_smul_le h1 h0 hs.1 hs.2.le (by rwa [one_mul]) (by rwa [one_mul])
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 h4) (by linarith [hs.2])

/-- The push has a bijective differential at the points which are not pushed to infinity. -/
theorem bijective_fderiv_push (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ ≤ 1)
    (h : ‖x‖ < 1 ∨ 0 < c (direction x)) : Bijective (fderiv ℝ (push c) x) := by
  have hl : HasFDerivAt (lift c) (fderiv ℝ (lift c) x) x :=
    ((contDiffAt_lift hc hx h).differentiableAt (by simp)).hasFDerivAt
  have hv (v : V) : fderiv ℝ (push c) x v =
      Real.exp (lift c x - 2) • (v + fderiv ℝ (lift c) x v • x) := by
    rw [show fderiv ℝ (push c) x = _ from (((hl.sub_const 2).exp).smul (hasFDerivAt_id x)).fderiv]
    simp [smul_smul]
  have hi : Injective (fderiv ℝ (push c) x) := by
    refine (injective_iff_map_eq_zero _).2 fun v h2 => ?_
    rw [hv, smul_eq_zero_iff_right (Real.exp_pos _).ne'] at h2
    set a := fderiv ℝ (lift c) x v
    have h3 : v = -a • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
    have h4 : a = -a * fderiv ℝ (lift c) x x := by
      conv_lhs => rw [show a = fderiv ℝ (lift c) x v from rfl, h3, map_smul, smul_eq_mul]
    have h5 : a * (1 + fderiv ℝ (lift c) x x) = 0 := by linarith
    have h6 := fderiv_lift_nonneg h1 hc hx h
    rw [h3, (mul_eq_zero.1 h5).resolve_right (by linarith), neg_zero, zero_smul]
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (push c) x).toLinearMap)).1 hi⟩

/-- The push is injective on the points which are not pushed to infinity. -/
theorem injOn_push : InjOn (push c) {x | ‖x‖ ≤ 1 ∧ (‖x‖ < 1 ∨ 0 < c (direction x))} := by
  have key {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hy : ‖y‖ ≤ 1 ∧ (‖y‖ < 1 ∨ 0 < c (direction y)))
      (hle : ‖x‖ ≤ ‖y‖) (h : push c x = push c y) : x = y := by
    have hd : direction x = direction y := by rw [← direction_push hx0, h, direction_push hy0]
    have hn := norm_pos_iff.2 hx0
    have e : y = (‖y‖ / ‖x‖) • x := by
      have h2 := congrArg Subtype.val hd
      rw [coe_direction hx0, coe_direction hy0] at h2
      rw [div_eq_mul_inv, mul_smul, h2, smul_inv_smul₀ (norm_ne_zero_iff.2 hy0)]
    have h3 := lift_smul_le h1 hx0 one_pos ((one_le_div hn).2 hle) (by
      rw [div_mul_cancel₀ _ hn.ne']; exact hy.1) (by
      rw [div_mul_cancel₀ _ hn.ne', hd]; exact hy.2)
    rw [one_smul, ← e] at h3
    have h4 := congrArg norm h
    rw [norm_push, norm_push] at h4
    have h5 : ‖x‖ = ‖y‖ := by
      refine hle.antisymm ?_
      by_contra hlt
      have h6 := mul_lt_mul_of_pos_left (not_le.1 hlt) (Real.exp_pos (lift c x - 2))
      have h7 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (sub_le_sub_right h3 2))
        (norm_nonneg y)
      linarith
    rw [e, ← h5, div_self hn.ne', one_smul]
  intro x hx y hy h
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · rw [hx0, hy0]
  · exact absurd (h.symm.trans (by rw [hx0, push_zero])) (push_ne_zero hy0)
  · exact absurd (h.trans (by rw [hy0, push_zero])) (push_ne_zero hx0)
  · rcases le_total ‖x‖ ‖y‖ with hle | hle
    · exact key hx0 hy0 hy hle h
    · exact (key hy0 hx0 hx hle h.symm).symm

/-! ### The image of the push -/

variable (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c)

omit h1 in
theorem norm_coe_sphere (y : SphereThree) : ‖(y : V)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 y.2

omit h1 in
theorem direction_coe (y : SphereThree) : direction (y : V) = y := Subtype.ext (by
  rw [coe_direction (ne_zero_of_mem_unit_sphere y), norm_coe_sphere, inv_one, one_smul])

omit h1 in
include hc in
/-- The push takes along a ray every height below one that it takes. -/
theorem exists_push_eq_of_le {y : SphereThree} {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (h : r < 1 ∨ 0 < c y) {t : ℝ} (ht : t ≤ Real.log ‖push c (r • (y : V))‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ Real.log ‖push c (s • (y : V))‖ = t := by
  have hy := ne_zero_of_mem_unit_sphere y
  have hn {s : ℝ} (hs : 0 < s) : ‖s • (y : V)‖ = s := by
    rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg hs.le]
  have hv {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) :
      Real.log ‖push c (s • (y : V))‖ = Real.log s - 2 := by
    rw [log_norm_push (smul_ne_zero hs.ne' hy), hn hs, lift, hn hs,
      Real.smoothTransition.zero_of_nonpos (by nlinarith)]
    ring
  rcases le_or_gt t (Real.log (1 / 2) - 2) with h2 | h2
  · have h3 : Real.exp (t + 2) ≤ 1 / 2 := (Real.le_log_iff_exp_le (by norm_num)).1 (by linarith)
    exact ⟨Real.exp (t + 2), Real.exp_pos _, h3.trans hr, by
      rw [hv (Real.exp_pos _) h3, Real.log_exp, add_sub_cancel_right]⟩
  · have hcont : ContinuousOn (fun s : ℝ => Real.log ‖push c (s • (y : V))‖) (Icc (1 / 2) r) := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have h3 : ContinuousAt (push c) (s • (y : V)) := (contDiffAt_push hc
        ((hn hs0).trans_le (hs.2.trans hr1)) (by
          rw [hn hs0, direction_smul hs0 hy, direction_coe]
          exact h.imp_left fun h => hs.2.trans_lt h)).continuousAt
      exact (ContinuousAt.log ((h3.comp (f := fun s : ℝ => s • (y : V))
        (continuous_id.smul continuous_const).continuousAt).norm)
          (norm_ne_zero_iff.2 (push_ne_zero (smul_ne_zero hs0.ne' hy)))).continuousWithinAt
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr hcont
      ⟨((hv (by norm_num) le_rfl).trans_lt h2).le, ht⟩
    exact ⟨s, by linarith [hs.1], hs.2, he⟩

omit h1 in
include hc in
theorem exists_push_eq {y : SphereThree} (hy : 0 < c y) {t : ℝ} (ht : t ≤ (c y)⁻¹ - 1 - c y) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Real.log ‖push c (s • (y : V))‖ = t :=
  exists_push_eq_of_le hc (by norm_num) le_rfl (.inr hy) (by
    rw [one_smul, log_norm_push_of_norm_eq (norm_coe_sphere y) (by rwa [direction_coe]),
      direction_coe]
    exact ht)

omit h1 in
include hc in
theorem exists_push_eq_of_nonpos {y : SphereThree} (hy : c y ≤ 0) (t : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Real.log ‖push c (s • (y : V))‖ = t := by
  set ε := (|t| + 3)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 3 := by
    rw [hε, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
  have hr2 : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  set r := √(1 - ε ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 / 2 ≤ r := by nlinarith
  have hr3 : r < 1 := by nlinarith
  have hn : ‖r • (y : V)‖ = r := by
    rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg hr0]
  have h2 : rim c (r • (y : V)) ≤ ε := by
    rw [rim_smul (by linarith) (ne_zero_of_mem_unit_sphere y), direction_coe, norm_coe_sphere, hr2]
    have h3 : √(c y ^ 2 + (1 - (1 - ε ^ 2) * 1 ^ 2)) ≤ ε - c y :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  have h3 : 0 < rim c (r • (y : V)) := rim_pos (hn.trans_le hr3.le) (.inl (hn.trans_lt hr3))
  obtain ⟨s, hs0, hs1, hs⟩ := exists_push_eq_of_le hc hr1 hr3.le (.inl hr3) (t := t) (by
    have h4 : |t| + 3 ≤ 2 / rim c (r • (y : V)) := by
      have := div_le_div_of_nonneg_left zero_le_two h3 h2
      rw [hε, div_inv_eq_mul] at this
      linarith [abs_nonneg t]
    have h5 : Real.log (1 / 2) ≤ Real.log r := Real.log_le_log (by norm_num) hr1
    have h6 : -1 ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    rw [log_norm_push (smul_ne_zero (by linarith) (ne_zero_of_mem_unit_sphere y)), lift, hn,
      Real.smoothTransition.one_of_one_le (by nlinarith), direction_smul (by linarith)
        (ne_zero_of_mem_unit_sphere y), direction_coe]
    linarith [le_abs_self t])
  exact ⟨s, hs0, hs1.trans_lt hr3, hs⟩

end Rays

/-! ### The points pushed to infinity -/

/-- Near the unit sphere, the inverse of the logarithm of the norm of the push. -/
def slope (c : SphereThree → ℝ) (x : V) : ℝ :=
  rim c x / (2 + rim c x * (Real.log ‖x‖ - 1 - c (direction x)))

theorem slope_eq {x : V} (hx : 1 / 2 ≤ ‖x‖ ^ 2) (h : rim c x ≠ 0) :
    slope c x = (Real.log ‖push c x‖)⁻¹ := by
  have h0 : x ≠ 0 := fun h0 => by norm_num [h0] at hx
  rw [log_norm_push h0, lift, Real.smoothTransition.one_of_one_le (by linarith), slope, ← inv_div]
  congr 1
  field_simp
  ring

/-- At the points of the sphere where `c` is not positive, the rim is zero. -/
theorem rim_eq_zero {x : V} (hx : ‖x‖ = 1) (h : c (direction x) ≤ 0) : rim c x = 0 := by
  rw [rim, hx, one_pow, sub_self, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos h, add_neg_cancel]

theorem slope_eq_zero {x : V} (hx : ‖x‖ = 1) (h : c (direction x) ≤ 0) : slope c x = 0 := by
  rw [slope, rim_eq_zero hx h, zero_div]

/-- The denominator of the slope is continuous. -/
theorem continuousAt_denominator (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : x ≠ 0) :
    ContinuousAt (rim c) x ∧
      ContinuousAt (fun y => 2 + rim c y * (Real.log ‖y‖ - 1 - c (direction y))) x := by
  have h2 := (contDiffAt_comp_direction hc hx).continuousAt
  have h3 : ContinuousAt (rim c) x := h2.add (((h2.pow 2).add
    (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))).sqrt)
  exact ⟨h3, continuousAt_const.add (h3.mul (((continuous_norm.continuousAt.log
    (norm_ne_zero_iff.2 hx)).sub continuousAt_const).sub h2))⟩

/-- Near the points which are pushed to infinity the slope has the sign of the rim. -/
theorem eventually_slope_pos (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ = 1)
    (h : c (direction x) ≤ 0) :
    ∀ᶠ y in 𝓝 x, 1 / 2 ≤ ‖y‖ ^ 2 ∧ (0 < rim c y → 0 < slope c y) := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  filter_upwards [(continuousAt_denominator hc h0).2.eventually_const_lt (u := 0)
      (by simp [rim_eq_zero hx h]),
    (continuous_norm.pow 2).continuousAt.eventually_const_lt (u := 1 / 2)
      (show 1 / 2 < ‖x‖ ^ 2 by rw [hx]; norm_num)] with y hy hy2
  exact ⟨hy2.le, fun h5 => div_pos h5 hy⟩

/-- The slope is continuous at the points which are pushed to infinity. -/
theorem continuousAt_slope (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ = 1)
    (h : c (direction x) ≤ 0) : ContinuousAt (slope c) x := by
  obtain ⟨h3, h4⟩ := continuousAt_denominator hc
    (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero) : x ≠ 0)
  exact h3.div h4 (by simp [rim_eq_zero hx h])

theorem contDiffAt_slope (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ = 1)
    (h : c (direction x) < 0) : ContDiffAt ℝ ∞ (slope c) x := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have h2 := contDiffAt_comp_direction hc h0
  have h3 := contDiffAt_rim hc h0 (by rw [hx, one_pow, sub_self, add_zero]; exact sq_pos_of_neg h)
  exact h3.div (contDiffAt_const.add (h3.mul ((((contDiffAt_norm ℝ h0).log
    (norm_ne_zero_iff.2 h0)).sub contDiffAt_const).sub h2))) (by
      rw [rim_eq_zero hx h.le]
      norm_num)

/-- At a point of the sphere where `c` is negative, the slope has a derivative along the ray. -/
theorem fderiv_slope_ne_zero (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ = 1)
    (h : c (direction x) < 0) : fderiv ℝ (slope c) x x ≠ 0 := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  set a := c (direction x)
  have h1 := hasDerivAt_comp_smul ((contDiffAt_slope hc hx h).differentiableAt (by simp))
  have hR : HasDerivAt (fun s : ℝ => a + √(a ^ 2 + (1 - s ^ 2))) (a⁻¹) 1 := by
    have h2 := ((((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 1).const_add (a ^ 2)).sqrt
      (by simpa using h.ne) |>.const_add a
    refine h2.congr_deriv ?_
    have h3 : √(a ^ 2 + (1 - (id ^ 2 : ℝ → ℝ) 1)) = -a := by
      simp [Real.sqrt_sq_eq_abs, abs_of_neg h]
    have h5 := h.ne
    rw [h3, id_eq]
    field_simp
    norm_num
  have hL : HasDerivAt (fun s : ℝ => Real.log s - 1 - a) 1⁻¹ 1 :=
    ((Real.hasDerivAt_log one_ne_zero).sub_const 1).sub_const a
  have h4 := hR.div ((hR.mul hL).const_add 2) (by simp [Real.sqrt_sq_eq_abs, abs_of_neg h])
  rw [h1.unique (h4.congr_of_eventuallyEq ?_)]
  · simp [Real.sqrt_sq_eq_abs, abs_of_neg h, h.ne]
  · filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    rw [slope, rim_smul hs h0, direction_smul hs h0, norm_smul, hx, one_pow, mul_one, mul_one,
      Real.norm_of_nonneg hs.le]
    rfl

end Published2.Links.RokhlinTrace
