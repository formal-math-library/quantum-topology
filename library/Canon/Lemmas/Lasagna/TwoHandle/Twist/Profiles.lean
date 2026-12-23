/-
The constant terms along which a tube between two sheets becomes a switch of branches.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.CubicSheet
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps

/-!
# The profiles of the sheet

As `u` grows the coefficient `ramp u` falls from `1` (three sheets) to `-1` (one sheet).  On one
ray the constant term is `tilt u`.  On the other it runs through five stages, from `tilt - dip`,
a tube between two sheets, to `-tilt`, the switch of branches.  No stage has a tangency with the
discriminant.

## Main definitions and results

* `Lasagna.TwistModel.ramp`, `tilt`, `dip`: the profiles.
* `Lasagna.TwistModel.noTangency_tilt`: the fixed ray.
* `Lasagna.TwistModel.stage`, `exists_noTangency_stage`: the five stages.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

/-- The coefficient of the linear term. -/
def ramp (u : ℝ) : ℝ := 1 - 2 * rise (17 / 10) (1 / 5) u

/-- The small constant term near the ramp. -/
def tilt (u : ℝ) : ℝ := 1 / 10 * (rise (31 / 20) (1 / 20) u * fall (21 / 10) (1 / 20) u)

/-- The quadratic cap, continued strictly monotonically down to `0`. -/
def capFun (v : ℝ) : ℝ := v * rise 0 (3 / 5) v

/-- The profile of the tube: `1 - Y²` near its middle `Y = 0`, with `Y = (u - 53/40)/(43/200)`. -/
def dip (u : ℝ) : ℝ := capFun (1 - ((u - 53 / 40) / (43 / 200)) ^ 2)

/-- The last value of the right end of the tube. -/
def lastEnd : ℝ := 43 / 20

/-- The lengthened tube with steep right end at `c` and width `l` there. -/
def longDip (c l u : ℝ) : ℝ := rise (23 / 20) (1 / 10) u * fall c l u

/-- The tube with slow left end. -/
def slowDip (l u : ℝ) : ℝ := rise (23 / 20) (13 / 20) u * fall lastEnd l u

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_const.sub (contDiff_const.mul contDiff_rise)

theorem contDiff_tilt : ContDiff ℝ ∞ tilt :=
  contDiff_const.mul (contDiff_rise.mul contDiff_fall)

theorem contDiff_dip : ContDiff ℝ ∞ dip :=
  (contDiff_id.mul contDiff_rise).comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const _).pow 2))

theorem ramp_eq_one {u : ℝ} (h : u ≤ 17 / 10) : ramp u = 1 := by
  rw [ramp, rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 5) h]
  ring

theorem ramp_eq_neg_one {u : ℝ} (h : 19 / 10 ≤ u) : ramp u = -1 := by
  norm_num [ramp, rise_eq_one (a := 17 / 10) (by norm_num : (0 : ℝ) < 1 / 5)
    (by linarith : 17 / 10 + 1 / 5 ≤ u)]

theorem ramp_le_one (u : ℝ) : ramp u ≤ 1 := by
  have := (rise_mem_Icc (a := 17 / 10) (w := 1 / 5) (u := u)).1
  unfold ramp
  linarith

theorem deriv_ramp (u : ℝ) : deriv ramp u = -2 * deriv (rise (17 / 10) (1 / 5)) u := by
  have h := ((contDiff_rise (a := 17 / 10) (w := 1 / 5)).differentiable (by simp) u).hasDerivAt
  have h2 : HasDerivAt ramp (-(2 * deriv (rise (17 / 10) (1 / 5)) u)) u :=
    (h.const_mul (2 : ℝ)).const_sub 1
  rw [h2.deriv]
  ring

theorem deriv_ramp_nonpos (u : ℝ) : deriv ramp u ≤ 0 := by
  rw [deriv_ramp]
  linarith [deriv_rise_nonneg (a := 17 / 10) (u := u) (by norm_num : (0 : ℝ) < 1 / 5)]

theorem deriv_ramp_neg {u : ℝ} (h1 : 17 / 10 < u) (h2 : u < 19 / 10) : deriv ramp u < 0 := by
  rw [deriv_ramp]
  linarith [deriv_rise_pos (by norm_num : (0 : ℝ) < 1 / 5) h1 (by linarith)]

theorem tilt_mem_Icc (u : ℝ) : tilt u ∈ Icc (0 : ℝ) (1 / 10) := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 31 / 20) (w := 1 / 20) (u := u)
  obtain ⟨c, d⟩ := fall_mem_Icc (b := 21 / 10) (w := 1 / 20) (u := u)
  exact ⟨by unfold tilt; positivity, by unfold tilt; nlinarith [mul_le_mul b d c zero_le_one]⟩

theorem tilt_eq_zero {u : ℝ} (h : u ≤ 31 / 20 ∨ 21 / 10 ≤ u) : tilt u = 0 := by
  rcases h with h | h
  · rw [tilt, rise_eq_zero (by norm_num) h]
    ring
  · rw [tilt, fall_eq_zero (by norm_num) h]
    ring

theorem tilt_eq {u : ℝ} (h1 : 8 / 5 ≤ u) (h2 : u ≤ 41 / 20) : tilt u = 1 / 10 := by
  rw [tilt, rise_eq_one (by norm_num) (by linarith), fall_eq_one (by norm_num) (by linarith)]
  ring

theorem deriv_mul_of_eventually_eq_one {f g : ℝ → ℝ} {u : ℝ} (h : ∀ᶠ v in 𝓝 u, g v = 1) :
    deriv (fun v => f v * g v) u = deriv f u :=
  EventuallyEq.deriv_eq (h.mono fun v hv => by simp [hv])

theorem deriv_tilt_nonneg {u : ℝ} (h : u < 41 / 20) : 0 ≤ deriv tilt u := by
  have e : tilt =ᶠ[𝓝 u] fun v => 1 / 10 * rise (31 / 20) (1 / 20) v := by
    filter_upwards [Iio_mem_nhds h] with v hv
    rw [tilt, fall_eq_one (by norm_num) (by linarith [show v < 41 / 20 from hv]), mul_one]
  rw [e.deriv_eq, deriv_const_mul_field]
  exact mul_nonneg (by norm_num) (deriv_rise_nonneg (by norm_num))

/-- At a double root the constant term is `2 x³`, of square `4 p³ / 27`. -/
theorem eq_two_mul_cube {p q x : ℝ} (h : x ^ 3 - p * x + q = 0) (h2 : 3 * x ^ 2 = p) :
    q = 2 * x ^ 3 ∧ q ^ 2 = 4 / 27 * p ^ 3 := by
  have hq : q = 2 * x ^ 3 := by subst h2; linarith
  refine ⟨hq, ?_⟩
  subst hq h2
  ring

/-- The core of the argument: where `p = 1` the term must not be `±2/√27` with zero derivative;
on the ramp it is enough that it moves against the roots. -/
theorem noTangency_ramp {q : ℝ → ℝ} {u : ℝ}
    (hflat : u ≤ 17 / 10 → q u ^ 2 = 4 / 27 → deriv q u ≠ 0)
    (hramp : 17 / 10 < u → u < 19 / 10 → ∀ x, q u = 2 * x ^ 3 → 3 * x ^ 2 = ramp u →
      deriv q u ≠ deriv ramp u * x) :
    NoTangency ramp q u := by
  intro x h0 h3
  obtain ⟨hq, hq2⟩ := eq_two_mul_cube h0 h3
  rcases le_or_gt u (17 / 10) with hu | hu
  · have hp1 : deriv ramp u = 0 := by
      have hd : deriv (rise (17 / 10) (1 / 5)) u = 0 := by
        rw [deriv_rise, (deriv_eq_zero_of_nonpos ?_), zero_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
      rw [deriv_ramp, hd, mul_zero]
    rw [hp1, zero_mul]
    exact hflat hu (by rw [hq2, ramp_eq_one hu]; norm_num)
  · rcases lt_or_ge u (19 / 10) with hu' | hu'
    · exact hramp hu hu' x hq h3
    · nlinarith [ramp_eq_neg_one hu', sq_nonneg x]
where
  deriv_eq_zero_of_nonpos {y : ℝ} (hy : y ≤ 0) : deriv Real.smoothTransition y = 0 := by
    have h0 : HasDerivWithinAt Real.smoothTransition 0 (Iic y) y :=
      (hasDerivWithinAt_const y (Iic y) (0 : ℝ)).congr
        (fun z hz => Real.smoothTransition.zero_of_nonpos (le_trans hz hy))
        (Real.smoothTransition.zero_of_nonpos hy)
    exact ((uniqueDiffWithinAt_Iic y).eq_deriv _ (hasDerivAt_step y).hasDerivWithinAt h0)

/-- On the fixed ray there is no tangency. -/
theorem noTangency_tilt (u : ℝ) : NoTangency ramp tilt u := by
  refine noTangency_ramp (fun _ h2 => ?_) fun h1 h2 x hq h3 => ?_
  · obtain ⟨a, b⟩ := tilt_mem_Icc u
    nlinarith
  · rw [tilt_eq (by linarith) (by linarith)] at hq
    have hx : 0 < x := by
      by_contra hx
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (sq_nonneg x)]
    have := deriv_ramp_neg h1 h2
    have := deriv_tilt_nonneg (u := u) (by linarith)
    nlinarith

/-- The five stages on the moving ray: the right end of the tube becomes steep, moves across the
ramp, the tilt changes its sign, the left end becomes slow, and the tube disappears. -/
def stage (l : ℝ) (j : Fin 5) (s u : ℝ) : ℝ :=
  ![tilt u - ((1 - s) * dip u + s * longDip (3 / 2) l u),
    tilt u - longDip (3 / 2 + s * (13 / 20)) l u,
    (1 - 2 * s) * tilt u - longDip lastEnd l u,
    -tilt u - ((1 - s) * longDip lastEnd l u + s * slowDip l u),
    -tilt u - (1 - s) * slowDip l u] j

theorem stage_zero (l u : ℝ) : stage l 0 0 u = tilt u - dip u := by simp [stage]

theorem stage_four_one (l u : ℝ) : stage l 4 1 u = -tilt u := by simp [stage]

/-- Each stage starts where the one before ends. -/
theorem stage_succ (l : ℝ) (j : Fin 4) (u : ℝ) :
    stage l j.succ 0 u = stage l j.castSucc 1 u := by
  fin_cases j <;> simp [stage, lastEnd] <;> norm_num

theorem contDiff_longDip (l : ℝ) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => longDip y.1 l y.2 :=
  (contDiff_rise.comp contDiff_snd).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_snd).div_const l))

theorem contDiff_stage (l : ℝ) (j : Fin 5) : ContDiff ℝ ∞ (uncurry (stage l j)) := by
  have ht : ContDiff ℝ ∞ fun y : ℝ × ℝ => tilt y.2 := contDiff_tilt.comp contDiff_snd
  have hL : ∀ c, ContDiff ℝ ∞ fun y : ℝ × ℝ => longDip c l y.2 := fun c =>
    (contDiff_longDip l).comp (contDiff_const.prodMk contDiff_snd)
  have hW : ContDiff ℝ ∞ fun y : ℝ × ℝ => slowDip l y.2 :=
    (contDiff_rise.mul contDiff_fall).comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun y : ℝ × ℝ => 1 - y.1 := contDiff_const.sub contDiff_fst
  fin_cases j
  · exact ht.sub ((hs.mul (contDiff_dip.comp contDiff_snd)).add (contDiff_fst.mul (hL _)))
  · exact ht.sub ((contDiff_longDip l).comp
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd))
  · exact ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul ht).sub (hL _)
  · exact ht.neg.sub ((hs.mul (hL _)).add (contDiff_fst.mul hW))
  · exact ht.neg.sub (hs.mul hW)

theorem longDip_mem_Icc (c l u : ℝ) : longDip c l u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 23 / 20) (w := 1 / 10) (u := u)
  obtain ⟨e, d⟩ := fall_mem_Icc (b := c) (w := l) (u := u)
  exact ⟨by unfold longDip; positivity, mul_le_one₀ b e d⟩

theorem slowDip_mem_Icc (l u : ℝ) : slowDip l u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 23 / 20) (w := 13 / 20) (u := u)
  obtain ⟨e, d⟩ := fall_mem_Icc (b := lastEnd) (w := l) (u := u)
  exact ⟨by unfold slowDip; positivity, mul_le_one₀ b e d⟩

theorem capFun_mem_Icc {v : ℝ} (hv : v ≤ 1) : capFun v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 0) (w := 3 / 5) (u := v)
  rcases le_or_gt v 0 with h | h
  · simp [capFun, rise_eq_zero (by norm_num : (0 : ℝ) < 3 / 5) h]
  · exact ⟨by unfold capFun; positivity, mul_le_one₀ hv a b⟩

theorem dip_mem_Icc (u : ℝ) : dip u ∈ Icc (0 : ℝ) 1 :=
  capFun_mem_Icc (sub_le_self _ (sq_nonneg _))

/-- The stages stay below the fixed ray. -/
theorem stage_le (l : ℝ) (j : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    stage l j s u ≤ tilt u := by
  obtain ⟨hs0, hs1⟩ := hs
  have ht := (tilt_mem_Icc u).1
  have h1 := fun c => (longDip_mem_Icc c l u).1
  have h2 := (slowDip_mem_Icc l u).1
  have h3 := (dip_mem_Icc u).1
  fin_cases j <;> simp [stage] <;>
    nlinarith [h1 (3 / 2), h1 lastEnd, h1 (3 / 2 + s * (13 / 20)),
      mul_nonneg (sub_nonneg.2 hs1) h3, mul_nonneg (sub_nonneg.2 hs1) h2,
      mul_nonneg (sub_nonneg.2 hs1) (h1 lastEnd), mul_nonneg hs0 (h1 (3 / 2)),
      mul_nonneg hs0 h2, mul_nonneg hs0 ht]

theorem dip_eq_zero {u : ℝ} (h : u ≤ 111 / 100 ∨ 77 / 50 ≤ u) : dip u = 0 := by
  have hv : 1 - ((u - 53 / 40) / (43 / 200)) ^ 2 ≤ 0 := by
    rcases h with h | h <;> (rw [div_pow, sub_nonpos, one_le_div (by norm_num)]; nlinarith)
  rw [dip, capFun, rise_eq_zero (by norm_num) hv, mul_zero]

theorem hasDerivAt_dip (u : ℝ) : ∃ d, 0 ≤ d ∧ HasDerivAt dip (-d * (u - 53 / 40)) u ∧
    (111 / 100 < u → u < 77 / 50 → 0 < d) := by
  set v := 1 - ((u - 53 / 40) / (43 / 200)) ^ 2 with hv
  have hr : HasDerivAt (rise 0 (3 / 5)) (deriv (rise 0 (3 / 5)) v) v :=
    (contDiff_rise.differentiable (by simp) v).hasDerivAt
  have hc : HasDerivAt capFun (rise 0 (3 / 5) v + v * deriv (rise 0 (3 / 5)) v) v :=
    ((hasDerivAt_id v).mul hr).congr_deriv (by simp only [id_eq]; ring)
  set c := rise 0 (3 / 5) v + v * deriv (rise 0 (3 / 5)) v with hc'
  have hd := hc.comp u ((((hasDerivAt_id u).sub_const (53 / 40)).div_const (43 / 200)).pow 2
    |>.const_sub 1)
  refine ⟨c * (2 / (43 / 200) ^ 2), ?_, hd.congr_deriv (by simp; ring), fun h1 h2 => ?_⟩
  · refine mul_nonneg ?_ (by norm_num)
    rcases le_or_gt v 0 with h | h
    · have h0 : deriv (rise 0 (3 / 5)) v = 0 := by
        rw [deriv_rise, noTangency_ramp.deriv_eq_zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_div]
      rw [hc', h0, rise_eq_zero (by norm_num) h]
      norm_num
    · exact add_nonneg rise_mem_Icc.1 (mul_nonneg h.le (deriv_rise_nonneg (by norm_num)))
  · have hv0 : 0 < v := by
      rw [hv, div_pow, sub_pos, div_lt_one (by norm_num)]
      nlinarith
    refine mul_pos (add_pos_of_pos_of_nonneg ?_
      (mul_nonneg hv0.le (deriv_rise_nonneg (by norm_num)))) (by norm_num)
    exact Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))

/-- A positive slope of the falling step where it takes the values that matter. -/
theorem exists_slope : ∃ m, 0 < m ∧ ∀ y, Real.smoothTransition y ∈ Icc (1 / 10 : ℝ) (3 / 5) →
    m ≤ deriv Real.smoothTransition y := by
  have hK : IsCompact ({y | Real.smoothTransition y ∈ Icc (1 / 10 : ℝ) (3 / 5)} ∩ Icc 0 1) :=
    isCompact_Icc.inter_left (isClosed_Icc.preimage Real.smoothTransition.continuous)
  have hmem : ∀ y, Real.smoothTransition y ∈ Icc (1 / 10 : ℝ) (3 / 5) → y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    constructor <;> by_contra h
    · rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at hy
      norm_num at hy
    · rw [Real.smoothTransition.one_of_one_le (not_lt.1 h)] at hy
      norm_num at hy
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' (a := 0)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
    fun y hy => deriv_step_pos (hmem y hy.1).1 (hmem y hy.1).2
  exact ⟨m, hm, fun y hy => hm' y ⟨hy, Ioo_subset_Icc_self (hmem y hy)⟩⟩

theorem deriv_longDip_of_le {c l u : ℝ} (hl : 0 < l) (h : u < c - l) :
    deriv (longDip c l) u = deriv (rise (23 / 20) (1 / 10)) u :=
  deriv_mul_of_eventually_eq_one
    (eventually_of_mem (Iio_mem_nhds h) fun _ hv => fall_eq_one hl (le_of_lt hv))

theorem deriv_slowDip_of_le {l u : ℝ} (hl : 0 < l) (h : u < lastEnd - l) :
    deriv (slowDip l) u = deriv (rise (23 / 20) (13 / 20)) u :=
  deriv_mul_of_eventually_eq_one
    (eventually_of_mem (Iio_mem_nhds h) fun _ hv => fall_eq_one hl (le_of_lt hv))

theorem longDip_of_le {c l u : ℝ} (hl : 0 < l) (h : u ≤ c - l) :
    longDip c l u = rise (23 / 20) (1 / 10) u := by
  rw [longDip, fall_eq_one hl h, mul_one]

theorem slowDip_of_le {l u : ℝ} (hl : 0 < l) (h : u ≤ lastEnd - l) :
    slowDip l u = rise (23 / 20) (13 / 20) u := by
  rw [slowDip, fall_eq_one hl h, mul_one]

variable {l s u : ℝ}

/-- Below `7/5` the tube `G` decides: it has no tangency where its slope vanishes only at the
values `0` and `1`. -/
theorem deriv_ne_zero_of_mem {G : ℝ → ℝ} (hG : G u ^ 2 = 4 / 27 → deriv G u ≠ 0)
    (he : deriv tilt u = 0) (ht : tilt u = 0) {k : ℝ} {q : ℝ → ℝ}
    (hq : q = fun v => k * tilt v - G v) (hd : DifferentiableAt ℝ G u)
    (h2 : q u ^ 2 = 4 / 27) : deriv q u ≠ 0 := by
  have ht' : HasDerivAt tilt 0 u := he ▸ (contDiff_tilt.differentiable (by simp) u).hasDerivAt
  have hG' : HasDerivAt q (-deriv G u) u := by
    rw [hq]
    exact ((ht'.const_mul k).sub hd.hasDerivAt).congr_deriv (by ring)
  rw [hG'.deriv, neg_ne_zero]
  refine hG ?_
  rw [hq] at h2
  simpa [ht] using h2

theorem deriv_tilt_eq_zero (h : u < 31 / 20) : deriv tilt u = 0 := by
  have e : tilt =ᶠ[𝓝 u] fun _ => 0 :=
    eventually_of_mem (Iio_mem_nhds h) fun v hv => tilt_eq_zero (Or.inl (le_of_lt hv))
  rw [e.deriv_eq, deriv_const]

theorem deriv_rise_ne_zero {a w : ℝ} (hw : 0 < w) (h : rise a w u ^ 2 = 4 / 27) :
    deriv (rise a w) u ≠ 0 := by
  refine (deriv_rise_pos hw ?_ ?_).ne'
  · by_contra hu
    rw [rise_eq_zero hw (not_lt.1 hu)] at h
    norm_num at h
  · by_contra hu
    rw [rise_eq_one hw (not_lt.1 hu)] at h
    norm_num at h

theorem noTangency_stage_zero (hl : 0 < l) (hl' : l ≤ 1 / 20) (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    NoTangency ramp (stage l 0 s) u := by
  have hst : stage l 0 s = fun v => tilt v - ((1 - s) * dip v + s * longDip (3 / 2) l v) := rfl
  rcases lt_or_ge u (31 / 20) with hu | hu
  swap
  · -- outside the tube
    rcases eq_or_lt_of_le hu with rfl | hu'
    · refine noTangency_ramp (fun _ h2 => ?_) fun h _ => by linarith
      rw [hst] at h2
      simp only [tilt_eq_zero (Or.inl le_rfl), dip_eq_zero (Or.inr (by norm_num : (77 : ℝ) / 50 ≤ 31 / 20)),
        longDip,
        fall_eq_zero hl (by norm_num : (3 / 2 : ℝ) ≤ 31 / 20)] at h2
      norm_num at h2
    have e : stage l 0 s =ᶠ[𝓝 u] tilt := by
      filter_upwards [Ioi_mem_nhds hu'] with v hv
      have hv' : 31 / 20 < v := hv
      rw [hst]
      simp only [dip_eq_zero (Or.inr (by linarith : 77 / 50 ≤ v)), longDip,
        fall_eq_zero hl (by linarith : 3 / 2 ≤ v)]
      ring
    intro x h0 h3
    rw [e.deriv_eq]
    exact noTangency_tilt u x (by rwa [e.eq_of_nhds] at h0) h3
  refine noTangency_ramp (fun _ h2 => ?_) fun h1 => by linarith
  obtain ⟨d, hd0, hd, hdpos⟩ := hasDerivAt_dip u
  have hLd : ∀ u, DifferentiableAt ℝ (longDip (3 / 2) l) u :=
    fun u => (contDiff_rise.mul contDiff_fall).differentiable (by simp) u
  refine deriv_ne_zero_of_mem (k := 1) (G := fun v => (1 - s) * dip v + s * longDip (3 / 2) l v)
    (fun hG => ?_) (deriv_tilt_eq_zero hu) (tilt_eq_zero (Or.inl hu.le))
    (by rw [hst]; simp) ((hd.differentiableAt.const_mul _).add ((hLd u).const_mul _)) h2
  obtain ⟨hs0, hs1⟩ := hs
  set L' := deriv (longDip (3 / 2) l) u with hL'
  have hder : HasDerivAt (fun v => (1 - s) * dip v + s * longDip (3 / 2) l v)
      ((1 - s) * (-d * (u - 53 / 40)) + s * L') u :=
    (hd.const_mul _).add ((hLd u).hasDerivAt.const_mul _)
  rw [hder.deriv]
  intro hz
  have hL1 : 0 ≤ longDip (3 / 2) l u := (longDip_mem_Icc _ _ _).1
  rcases lt_trichotomy u (53 / 40) with hlt | heq | hgt
  · -- both terms increase
    have hLr : L' = deriv (rise (23 / 20) (1 / 10)) u :=
      hL'.trans (deriv_longDip_of_le hl (by linarith))
    have hr0 := deriv_rise_nonneg (a := 23 / 20) (u := u) (by norm_num : (0 : ℝ) < 1 / 10)
    have a1 : 0 ≤ (1 - s) * (-d * (u - 53 / 40)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have a2 : 0 ≤ s * L' := by rw [hLr]; exact mul_nonneg hs0 hr0
    rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · rw [hLr] at hz
      have hz' : deriv (rise (23 / 20) (1 / 10)) u = 0 := by linarith
      refine deriv_rise_ne_zero (by norm_num) ?_ hz'
      rw [longDip_of_le hl (by linarith)] at hG
      linarith
    · rcases le_or_gt u (111 / 100) with h | h
      · simp only [dip_eq_zero (Or.inl h), longDip_of_le (c := 3 / 2) hl (by linarith : u ≤ _),
          rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 10) (by linarith : u ≤ 23 / 20)] at hG
        norm_num at hG
      · nlinarith [hdpos h (by linarith), mul_pos (sub_pos.2 hs1') (hdpos h (by linarith))]
  · subst heq
    have : dip (53 / 40) = 1 := by
      norm_num [dip, capFun, rise_eq_one (a := 0) (by norm_num : (0 : ℝ) < 3 / 5)]
    rw [this, longDip_of_le hl (by linarith), rise_eq_one (by norm_num) (by norm_num)] at hG
    ring_nf at hG
    norm_num at hG
  · -- both terms decrease
    have hr1 : ∀ᶠ v in 𝓝 u, rise (23 / 20) (1 / 10) v = 1 :=
      eventually_of_mem (Ioi_mem_nhds (show (5 / 4 : ℝ) < u by linarith)) fun v hv =>
        rise_eq_one (by norm_num) (by linarith [show (5 / 4 : ℝ) < v from hv])
    have hLr : L' = deriv (fall (3 / 2) l) u :=
      hL'.trans (EventuallyEq.deriv_eq (hr1.mono fun v hv => by simp only [longDip, hv, one_mul]))
    have hf0 := deriv_fall_nonpos (b := 3 / 2) (u := u) hl
    have a1 : (1 - s) * (-d * (u - 53 / 40)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    have a2 : s * L' ≤ 0 := by rw [hLr]; exact mul_nonpos_of_nonneg_of_nonpos hs0 hf0
    have hLv : longDip (3 / 2) l u = fall (3 / 2) l u := by
      rw [longDip, hr1.self_of_nhds, one_mul]
    rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · rw [hLr] at hz
      rw [hLv] at hG
      refine absurd (show deriv (fall (3 / 2) l) u = 0 by linarith) (deriv_fall_neg hl ?_ ?_).ne
      · by_contra h
        rw [fall_eq_one hl (not_lt.1 h)] at hG
        norm_num at hG
      · by_contra h
        rw [fall_eq_zero hl (not_lt.1 h)] at hG
        norm_num at hG
    · rcases le_or_gt (77 / 50) u with h | h
      · simp only [dip_eq_zero (Or.inr h), hLv,
          fall_eq_zero hl (by linarith : 3 / 2 ≤ u)] at hG
        norm_num at hG
      · nlinarith [mul_pos (sub_pos.2 hs1') (mul_pos (hdpos (by linarith) h) (sub_pos.2 hgt))]

theorem noTangency_stage_one (hl : 0 < l) (hl' : l ≤ 1 / 20) (hs : s ∈ Icc (0 : ℝ) 1) {m : ℝ}
    (hm : ∀ y, Real.smoothTransition y ∈ Icc (1 / 10 : ℝ) (3 / 5) →
      m ≤ deriv Real.smoothTransition y)
    (hP : ∀ v, 2 / 3 * -deriv ramp v < m / l) (u : ℝ) :
    NoTangency ramp (stage l 1 s) u := by
  obtain ⟨hs0, hs1⟩ := hs
  set c := 3 / 2 + s * (13 / 20) with hc
  have hst : stage l 1 s = fun v => 1 * tilt v - longDip c l v := by
    funext v; simp [stage, hc]
  rcases lt_or_ge u (7 / 5) with hu | hu
  · refine noTangency_ramp (fun _ h2 => deriv_ne_zero_of_mem (fun hG => ?_)
      (deriv_tilt_eq_zero (by linarith)) (tilt_eq_zero (Or.inl (by linarith))) hst
      ((contDiff_rise.mul contDiff_fall).differentiable (by simp) u) h2) fun h => by linarith
    rw [show deriv (longDip c l) u = deriv (rise (23 / 20) (1 / 10)) u from
      deriv_longDip_of_le hl (by linarith [mul_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 13 / 20)])]
    rw [longDip_of_le hl (by linarith [mul_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 13 / 20)])] at hG
    exact deriv_rise_ne_zero (by norm_num) hG
  have hr1 : ∀ᶠ v in 𝓝 u, rise (23 / 20) (1 / 10) v = 1 :=
    eventually_of_mem (Ioi_mem_nhds (show (5 / 4 : ℝ) < u by linarith)) fun v hv =>
      rise_eq_one (by norm_num) (by linarith [show (5 / 4 : ℝ) < v from hv])
  have hq : stage l 1 s u = tilt u - fall c l u := by
    rw [hst]; simp only [longDip, hr1.self_of_nhds]; ring
  have hd : deriv (stage l 1 s) u =
      deriv tilt u + deriv Real.smoothTransition ((c - u) / l) / l := by
    have e : stage l 1 s =ᶠ[𝓝 u] tilt - fall c l := hr1.mono fun v hv => by
      rw [hst]; simp only [longDip, hv, Pi.sub_apply]; ring
    rw [e.deriv_eq, deriv_sub (contDiff_tilt.differentiable (by simp) u)
      (contDiff_fall.differentiable (by simp) u), deriv_fall]
    ring
  have hf := deriv_step_nonneg ((c - u) / l)
  refine noTangency_ramp (fun hu' h2 => ?_) fun h1 h2 x hx h3 => ?_
  · have ht := deriv_tilt_nonneg (u := u) (by linarith)
    rw [hd]
    have hpos : 0 < deriv Real.smoothTransition ((c - u) / l) := by
      obtain ⟨a, b⟩ := tilt_mem_Icc u
      rw [hq] at h2
      refine deriv_step_pos ?_ ?_ <;> by_contra h
      · rw [fall, Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at h2
        nlinarith
      · rw [fall, Real.smoothTransition.one_of_one_le (not_lt.1 h)] at h2
        nlinarith
    exact (add_pos_of_nonneg_of_pos ht (div_pos hpos hl)).ne'
  · rw [hq, tilt_eq (by linarith) (by linarith)] at hx
    rw [hd]
    have ht := deriv_tilt_nonneg (u := u) (by linarith)
    have hpd := deriv_ramp_neg h1 h2
    have hxb : x ^ 2 ≤ 1 / 3 := by linarith [ramp_le_one u]
    intro he
    rcases lt_trichotomy 0 x with hx0 | hx0 | hx0
    · nlinarith [div_nonneg hf hl.le, mul_pos hx0 (neg_pos.2 hpd)]
    · subst hx0
      have : 0 < deriv Real.smoothTransition ((c - u) / l) / l := by
        refine div_pos (deriv_step_pos ?_ ?_) hl <;> by_contra h
        · rw [fall, Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at hx
          norm_num at hx
        · rw [fall, Real.smoothTransition.one_of_one_le (not_lt.1 h)] at hx
          norm_num at hx
      nlinarith
    · have hxl : -(2 / 3) ≤ x := by nlinarith
      have h' : fall c l u ∈ Icc (1 / 10 : ℝ) (3 / 5) := by
        constructor
        · nlinarith
        · nlinarith [mul_le_mul_of_nonpos_left hxb hx0.le]
      have h'' := div_le_div_of_nonneg_right (hm _ h') hl.le
      nlinarith [hP u, mul_nonneg (neg_nonneg.2 hpd.le) (sub_nonneg.2 hxl)]

theorem noTangency_stage_two (hl : 0 < l) (hl' : l ≤ 1 / 20) (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    NoTangency ramp (stage l 2 s) u := by
  obtain ⟨hs0, hs1⟩ := hs
  have hst : stage l 2 s = fun v => (1 - 2 * s) * tilt v - longDip lastEnd l v := rfl
  have hend : lastEnd = 43 / 20 := rfl
  rcases lt_or_ge u (7 / 5) with hu | hu
  · refine noTangency_ramp (fun _ h2 => deriv_ne_zero_of_mem (fun hG => ?_)
      (deriv_tilt_eq_zero (by linarith)) (tilt_eq_zero (Or.inl (by linarith))) hst
      ((contDiff_rise.mul contDiff_fall).differentiable (by simp) u) h2) fun h => by linarith
    rw [show deriv (longDip lastEnd l) u = _ from deriv_longDip_of_le hl (by linarith)]
    rw [longDip_of_le hl (by linarith)] at hG
    exact deriv_rise_ne_zero (by norm_num) hG
  intro x h0 h3
  exfalso
  obtain ⟨hq, hq2⟩ := eq_two_mul_cube h0 h3
  rcases lt_or_ge u (19 / 10) with hu' | hu'
  · rw [hst] at hq2
    simp only [longDip_of_le (c := lastEnd) hl (by linarith : u ≤ lastEnd - l),
      rise_eq_one (by norm_num : (0 : ℝ) < 1 / 10) (by linarith : 23 / 20 + 1 / 10 ≤ u)] at hq2
    obtain ⟨a, b⟩ := tilt_mem_Icc u
    have h9 : (1 - 2 * s) * tilt u ≤ 1 / 10 := by nlinarith
    have hp : ramp u ^ 3 ≤ 1 := pow_le_one₀ (by linarith [sq_nonneg x]) (ramp_le_one u)
    nlinarith
  · nlinarith [ramp_eq_neg_one hu', sq_nonneg x]

theorem noTangency_stage_three (hl : 0 < l) (hl' : l ≤ 1 / 20) (hs : s ∈ Icc (0 : ℝ) 1)
    (u : ℝ) : NoTangency ramp (stage l 3 s) u := by
  obtain ⟨hs0, hs1⟩ := hs
  have hend : lastEnd = 43 / 20 := rfl
  set G := fun v => (1 - s) * longDip lastEnd l v + s * slowDip l v with hG
  have hst : stage l 3 s = fun v => (-1) * tilt v - G v := by funext v; simp [stage, hG]
  rcases le_or_gt (19 / 10) u with hu | hu
  · exact fun x _ h3 => absurd h3 (by nlinarith [ramp_eq_neg_one hu, sq_nonneg x])
  have hT := (contDiff_tilt.differentiable (by simp) u).hasDerivAt
  have hL : DifferentiableAt ℝ (longDip lastEnd l) u :=
    (contDiff_rise.mul contDiff_fall).differentiable (by simp) u
  have hW : DifferentiableAt ℝ (slowDip l) u :=
    (contDiff_rise.mul contDiff_fall).differentiable (by simp) u
  set A := deriv (rise (23 / 20) (1 / 10)) u with hA
  set B := deriv (rise (23 / 20) (13 / 20)) u with hB
  have hd : deriv (stage l 3 s) u = -deriv tilt u - ((1 - s) * A + s * B) := by
    rw [hst, hA, hB, ← deriv_longDip_of_le (c := lastEnd) hl (by linarith),
      ← deriv_slowDip_of_le hl (by linarith)]
    exact (((hT.const_mul (-1)).sub ((hL.hasDerivAt.const_mul _).add
      (hW.hasDerivAt.const_mul _))).congr_deriv (by ring)).deriv
  have hA0 : 0 ≤ A := deriv_rise_nonneg (by norm_num)
  have hB0 : 0 ≤ B := deriv_rise_nonneg (by norm_num)
  have ht0 := deriv_tilt_nonneg (u := u) (by linarith)
  have hq : stage l 3 s u = -tilt u -
      ((1 - s) * rise (23 / 20) (1 / 10) u + s * rise (23 / 20) (13 / 20) u) := by
    rw [hst]
    simp only [hG, longDip_of_le (c := lastEnd) hl (by linarith : u ≤ lastEnd - l),
      slowDip_of_le hl (by linarith : u ≤ lastEnd - l)]
    ring
  obtain ⟨ta, tb⟩ := tilt_mem_Icc u
  obtain ⟨ra, rb⟩ := rise_mem_Icc (a := 23 / 20) (w := 1 / 10) (u := u)
  obtain ⟨wa, wb⟩ := rise_mem_Icc (a := 23 / 20) (w := 13 / 20) (u := u)
  refine noTangency_ramp (fun hu' h2 => ?_) fun h1 h2 x hx h3 => ?_
  · rw [hd]
    rw [hq] at h2
    intro hz
    rcases le_or_gt u (23 / 20) with h | h
    · simp only [tilt_eq_zero (Or.inl (by linarith : u ≤ 31 / 20)),
        rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 10) h,
        rise_eq_zero (by norm_num : (0 : ℝ) < 13 / 20) h] at h2
      norm_num at h2
    · have hBp : 0 < B := deriv_rise_pos (by norm_num) h (by linarith)
      have hs' : s = 0 := by nlinarith
      subst hs'
      rcases le_or_gt (5 / 4) u with h' | h'
      · rw [rise_eq_one (by norm_num : (0 : ℝ) < 1 / 10) (by linarith)] at h2
        nlinarith
      · nlinarith [deriv_rise_pos (by norm_num : (0 : ℝ) < 1 / 10) h (by linarith)]
  · rw [hd]
    rw [hq, tilt_eq (by linarith) (by linarith)] at hx
    have hx0 : x < 0 := by
      by_contra hx0
      nlinarith [pow_nonneg (not_lt.1 hx0) 3]
    nlinarith [mul_pos (neg_pos.2 (deriv_ramp_neg h1 h2)) (neg_pos.2 hx0),
      mul_nonneg (sub_nonneg.2 hs1) hA0, mul_nonneg hs0 hB0]

theorem noTangency_stage_four (hl : 0 < l) (hl' : l ≤ 1 / 20) (hs : s ∈ Icc (0 : ℝ) 1)
    (u : ℝ) : NoTangency ramp (stage l 4 s) u := by
  obtain ⟨hs0, hs1⟩ := hs
  have hend : lastEnd = 43 / 20 := rfl
  rcases le_or_gt (19 / 10) u with hu | hu
  · exact fun x _ h3 => absurd h3 (by nlinarith [ramp_eq_neg_one hu, sq_nonneg x])
  have hst : stage l 4 s = fun v => (-1) * tilt v - (1 - s) * slowDip l v := by
    funext v; simp [stage]
  have hT := (contDiff_tilt.differentiable (by simp) u).hasDerivAt
  have hW : DifferentiableAt ℝ (slowDip l) u :=
    (contDiff_rise.mul contDiff_fall).differentiable (by simp) u
  set B := deriv (rise (23 / 20) (13 / 20)) u with hB
  have hd : deriv (stage l 4 s) u = -deriv tilt u - (1 - s) * B := by
    rw [hst, hB, ← deriv_slowDip_of_le hl (by linarith)]
    exact (((hT.const_mul (-1)).sub (hW.hasDerivAt.const_mul _)).congr_deriv (by ring)).deriv
  have hB0 : 0 ≤ B := deriv_rise_nonneg (by norm_num)
  have ht0 := deriv_tilt_nonneg (u := u) (by linarith)
  have hq : stage l 4 s u = -tilt u - (1 - s) * rise (23 / 20) (13 / 20) u := by
    rw [hst]
    simp only [slowDip_of_le hl (by linarith : u ≤ lastEnd - l)]
    ring
  obtain ⟨ta, tb⟩ := tilt_mem_Icc u
  obtain ⟨wa, wb⟩ := rise_mem_Icc (a := 23 / 20) (w := 13 / 20) (u := u)
  refine noTangency_ramp (fun hu' h2 => ?_) fun h1 h2 x hx h3 => ?_
  · rw [hd]
    rw [hq] at h2
    intro hz
    rcases le_or_gt u (23 / 20) with h | h
    · simp only [tilt_eq_zero (Or.inl (by linarith : u ≤ 31 / 20)),
        rise_eq_zero (by norm_num : (0 : ℝ) < 13 / 20) h] at h2
      norm_num at h2
    · have hBp : 0 < B := deriv_rise_pos (by norm_num) h (by linarith)
      have hs' : s = 1 := by nlinarith
      subst hs'
      nlinarith
  · rw [hd]
    rw [hq, tilt_eq (by linarith) (by linarith)] at hx
    have hx0 : x < 0 := by
      by_contra hx0
      nlinarith [pow_nonneg (not_lt.1 hx0) 3, mul_nonneg (sub_nonneg.2 hs1) wa]
    nlinarith [mul_pos (neg_pos.2 (deriv_ramp_neg h1 h2)) (neg_pos.2 hx0),
      mul_nonneg (sub_nonneg.2 hs1) hB0]

/-- **The stages have no tangency.** -/
theorem exists_noTangency_stage : ∃ l ∈ Ioc (0 : ℝ) (1 / 20), ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u,
    NoTangency ramp (stage l j s) u := by
  obtain ⟨m, hm0, hm⟩ := exists_slope
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    ((contDiff_ramp.of_le (m := 1) (by simp)).continuous_deriv le_rfl).continuousOn
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0 (by norm_num))
  have hl0 : 0 < min (1 / 20) (m / (P + 1)) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 20) (m / (P + 1)), ⟨hl0, min_le_left _ _⟩, fun j s hs u => ?_⟩
  have hl1 : min (1 / 20) (m / (P + 1)) ≤ 1 / 20 := min_le_left _ _
  have hbound : ∀ v, 2 / 3 * -deriv ramp v < m / min (1 / 20) (m / (P + 1)) := by
    intro v
    rw [lt_div_iff₀ hl0]
    have hle : -deriv ramp v ≤ P := by
      by_cases hv : v ∈ Icc (0 : ℝ) 3
      · exact le_trans (le_abs_self _) (by simpa [abs_neg] using hP v hv)
      · have h0 : deriv ramp v = 0 := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hv
          rcases hv with hv | hv
          · have e : ramp =ᶠ[𝓝 v] fun _ => 1 :=
              eventually_of_mem (Iio_mem_nhds hv) fun x hx =>
                ramp_eq_one (by linarith [show x < 0 from hx])
            rw [e.deriv_eq, deriv_const]
          · have e : ramp =ᶠ[𝓝 v] fun _ => -1 :=
              eventually_of_mem (Ioi_mem_nhds hv) fun x hx =>
                ramp_eq_neg_one (by linarith [show 3 < x from hx])
            rw [e.deriv_eq, deriv_const]
        rw [h0]
        linarith
    have h2 := min_le_right (1 / 20) (m / (P + 1))
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [deriv_ramp_nonpos v]
  fin_cases j
  exacts [noTangency_stage_zero hl0 hl1 hs u, noTangency_stage_one hl0 hl1 hs hm hbound u,
    noTangency_stage_two hl0 hl1 hs u, noTangency_stage_three hl0 hl1 hs u,
    noTangency_stage_four hl0 hl1 hs u]

end Lasagna.TwistModel

end
