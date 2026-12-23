/-
The radii of the capped torus of the standard handle as functions of the height.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.NeckBall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The profile of the capped torus

When the neck of the inner wall is replaced by its two discs, the square of the inner radius at
the height `a` is the old one times a factor, which rises from `0` at the height of the coordinate
`3/10` to `1` at that of `4/5`.  Divided by the square of the height it increases from `0` to `3`
as the height increases to `1`, and so the capped torus is star-shaped about the origin: the same
quotient for the outer wall decreases to `5`.

## Main definitions and results

* `Lasagna.StandardHandle.capFactor`, `Lasagna.StandardHandle.innerRadial`: the capped inner wall.
* `Lasagna.StandardHandle.exists_hasDerivAt_innerRadial`: it is steep.
* `Lasagna.StandardHandle.strictMonoOn_innerRatio`,
  `Lasagna.StandardHandle.strictAntiOn_outerRatio`: the quotients.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Lasagna.StandardHandle

open FoamCat.FlatSpotTorus (bump)

/-! ### The half width -/

theorem halfWidth_abs (z : ℝ) : halfWidth |z| = halfWidth z := by simp [halfWidth, sq_abs]

theorem hasDerivAt_halfWidth {a : ℝ} (h : |a| < 1) :
    HasDerivAt halfWidth
      (-(a / ((1 - a ^ 2) * Real.log (2 / (1 - a ^ 2)) ^ 2 * halfWidth a))) a := by
  have he : 0 < 1 - a ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one a).2 h]
  have hL := (log_pos_of_abs_lt_one h).2
  have hw : 0 < halfWidth a := lt_trans one_pos (one_lt_halfWidth h)
  have h1 : HasDerivAt (fun t : ℝ => Real.log (2 / (1 - t ^ 2))) (2 * a / (1 - a ^ 2)) a := by
    refine ((((hasDerivAt_id a).pow 2).const_sub 1).fun_inv he.ne' |>.const_mul (2 : ℝ)
      |>.log (by positivity)).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  refine ((((h1.fun_inv hL.ne').const_mul (1 : ℝ)).const_add 1).sqrt ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [halfWidth, div_eq_mul_inv]) |>.congr_deriv ?_
  · rw [one_mul, ← one_div]
    positivity
  · rw [one_mul, one_mul, ← one_div, show √(1 + 1 / Real.log (2 / (1 - a ^ 2))) = halfWidth a from
      rfl]
    field_simp

/-- The half width decreases with the height. -/
theorem halfWidth_le_halfWidth {a b : ℝ} (h : |a| ≤ |b|) (hb : |b| ≤ 1) :
    halfWidth b ≤ halfWidth a := by
  by_contra hlt
  have h1 := one_le_halfWidth (h.trans hb)
  have hsq : halfWidth a ^ 2 < halfWidth b ^ 2 := by nlinarith
  have hpos : 0 < bump (halfWidth b ^ 2) :=
    mul_pos two_pos (expNegInvGlue.pos_of_pos (by nlinarith))
  have := FoamCat.FlatSpotTorus.bump_lt_bump hsq hpos
  rw [bump_halfWidth (h.trans hb), bump_halfWidth hb] at this
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a]

theorem continuousOn_halfWidth : ContinuousOn halfWidth (Icc (-1) 1) := fun z hz => by
  have hz1 : |z| ≤ 1 := abs_le.2 hz
  rcases hz1.lt_or_eq with h | h
  · exact (contDiffAt_halfWidth h).continuousAt.continuousWithinAt
  rw [ContinuousWithinAt, halfWidth_of_abs_eq_one h, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hb : 0 < bump ((1 + ε) ^ 2) :=
    mul_pos two_pos (expNegInvGlue.pos_of_pos (by nlinarith))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1
    ((isOpen_lt (f := fun t : ℝ => 1 - t ^ 2) (g := fun _ => bump ((1 + ε) ^ 2)) (by fun_prop)
      continuous_const).eventually_mem (show 1 - z ^ 2 < bump ((1 + ε) ^ 2) by
        rw [← sq_abs, h]; linarith))
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have ht1 : |t| ≤ 1 := abs_le.2 ht
  have hw := one_le_halfWidth ht1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hw)]
  by_contra hge
  have hm := FoamCat.FlatSpotTorus.monotone_bump
    (show (1 + ε) ^ 2 ≤ halfWidth t ^ 2 by gcongr; linarith)
  rw [bump_halfWidth ht1] at hm
  have hlt : 1 - t ^ 2 < bump ((1 + ε) ^ 2) := hd htd
  linarith

theorem continuousOn_innerSq : ContinuousOn innerSq (Icc (-1) 1) :=
  continuousOn_const.sub continuousOn_halfWidth

/-! ### The heights of the discs -/

/-- The height of the tips of the two discs. -/
def capHeight : ℝ := height (3 / 10)

/-- The height of the rims of the two discs. -/
def neckHeight : ℝ := height (4 / 5)

theorem capHeight_pos : 0 < capHeight := by
  have h := strictMono_height (show (0 : ℝ) < 3 / 10 by norm_num)
  rwa [show height 0 = 0 by simp [height]] at h

theorem capHeight_lt_neckHeight : capHeight < neckHeight := strictMono_height (by norm_num)

theorem neckHeight_lt_maxHeight : neckHeight < maxHeight :=
  (le_abs_self _).trans_lt (abs_height_lt _)

theorem neckHeight_lt_one : neckHeight < 1 :=
  neckHeight_lt_maxHeight.trans (by norm_num [maxHeight])

theorem capHeight_lt_one : capHeight < 1 := capHeight_lt_neckHeight.trans neckHeight_lt_one

theorem le_capHeight_sq : 9999 / 10000 ≤ capHeight ^ 2 := by
  rw [capHeight, height, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num [maxHeight]

theorem heightInv_le_heightInv {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < maxHeight) :
    heightInv a ≤ heightInv b := by
  have : 0 < maxHeight ^ 2 - b ^ 2 := by nlinarith
  exact div_le_div₀ (ha.trans hab) hab (by positivity) (by gcongr)

theorem le_heightInv_of_le {x a : ℝ} (hx : 0 ≤ x) (h : height x ≤ a) (ha : a < maxHeight) :
    x ≤ heightInv a := by
  have h0 : 0 ≤ height x :=
    (le_of_eq (by simp [height])).trans (strictMono_height.monotone hx)
  have := heightInv_le_heightInv h0 h ha
  rwa [heightInv_height] at this

theorem exists_hasDerivAt_heightInv {a : ℝ} (ha : |a| < maxHeight) :
    ∃ d, 0 < d ∧ HasDerivAt heightInv d a := by
  have h : 0 < maxHeight ^ 2 - a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
  have hs := Real.sqrt_pos.2 h
  refine ⟨_, ?_, (hasDerivAt_id a).div
    (((((hasDerivAt_id a).pow 2).const_sub (maxHeight ^ 2)).sqrt h.ne').const_mul (1000 : ℝ))
    (mul_ne_zero (by norm_num) hs.ne')⟩
  refine div_pos ?_ (pow_pos (mul_pos (by norm_num) hs) 2)
  simp only [id, Pi.pow_apply]
  have e : 0 ≤ a ^ 2 / √(maxHeight ^ 2 - a ^ 2) := by positivity
  push_cast
  calc (0 : ℝ) < 1000 * √(maxHeight ^ 2 - a ^ 2) + 1000 * (a ^ 2 / √(maxHeight ^ 2 - a ^ 2)) :=
        by positivity
    _ = _ := by field_simp; ring

/-! ### The capped inner wall -/

/-- The square of `squash` times the radius, as a function of its square. -/
def squashedSq (P : ℝ) : ℝ := 16 * P / (1 + 119 / 9 * P)

theorem squashedSq_eq_one : squashedSq (9 / 25) = 1 := by norm_num [squashedSq]

/-- The square of the radius of the disc at the coordinate `x` along the neck. -/
def discProfile (x : ℝ) : ℝ := 9 / 25 - TubeNeck.bulge * expNegInvGlue (4 / 5 - x)

theorem discProfile_of_le {x : ℝ} (h : 4 / 5 ≤ x) : discProfile x = 9 / 25 := by
  rw [discProfile, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem discProfile_eq {x : ℝ} (h : x ≤ 4 / 5) :
    discProfile x = TubeNeck.profile 0 (x - 4 / 5) := by
  rw [TubeNeck.profile_eq_abs le_rfl, abs_of_nonpos (by linarith), sub_zero, neg_sub]
  rfl

theorem discProfile_mem {x : ℝ} (h : 3 / 10 ≤ x) : discProfile x ∈ Icc (0 : ℝ) (9 / 25) := by
  have h1 := expNegInvGlue.monotone (show 4 / 5 - x ≤ 1 / 2 by linarith)
  exact ⟨by unfold discProfile; nlinarith [TubeNeck.bulge_pos, TubeNeck.bulge_mul_half],
    sub_le_self _ (mul_nonneg TubeNeck.bulge_pos.le (expNegInvGlue.nonneg _))⟩

/-- The factor by which the discs shrink the inner wall at the height `a`. -/
def capFactor (a : ℝ) : ℝ :=
  if a < maxHeight then squashedSq (discProfile (heightInv a)) else 1

/-- The square of the inner radius of the capped torus at the height `a`. -/
def innerRadial (a : ℝ) : ℝ := innerSq a * capFactor a

theorem capFactor_of_le {a : ℝ} (h : neckHeight ≤ a) : capFactor a = 1 := by
  unfold capFactor
  split_ifs with ha
  · rw [discProfile_of_le (le_heightInv_of_le (by norm_num) h ha), squashedSq_eq_one]
  · rfl

theorem capFactor_height {x : ℝ} (hx : x ≤ 4 / 5) :
    capFactor (height x) = squashedSq (TubeNeck.profile 0 (x - 4 / 5)) := by
  rw [capFactor, if_pos ((le_abs_self _).trans_lt (abs_height_lt x)), heightInv_height,
    discProfile_eq hx]

theorem innerRadial_capHeight : innerRadial capHeight = 0 := by
  rw [innerRadial, capHeight, capFactor_height (by norm_num),
    TubeNeck.profile_end le_rfl (by norm_num)]
  simp [squashedSq]

theorem innerRadial_of_le {a : ℝ} (h : neckHeight ≤ a) : innerRadial a = innerSq a := by
  rw [innerRadial, capFactor_of_le h, mul_one]

theorem capFactor_mem {a : ℝ} (h : capHeight ≤ a) : capFactor a ∈ Icc (0 : ℝ) 1 := by
  unfold capFactor
  split_ifs with ha
  · obtain ⟨h0, h1⟩ := discProfile_mem (le_heightInv_of_le (by norm_num) h ha)
    refine ⟨div_nonneg (by positivity) (by positivity), (div_le_one (by positivity)).2 ?_⟩
    linarith
  · exact ⟨zero_le_one, le_rfl⟩

theorem capFactor_pos {a : ℝ} (h : capHeight < a) : 0 < capFactor a := by
  rcases le_or_gt neckHeight a with hn | hn
  · rw [capFactor_of_le hn]
    exact one_pos
  obtain ⟨x, hx, rfl⟩ : a ∈ height '' Ioo (3 / 10) (4 / 5) :=
    intermediate_value_Ioo (by norm_num) contDiff_height.continuous.continuousOn ⟨h, hn⟩
  have hP : 0 < TubeNeck.profile 0 (x - 4 / 5) :=
    TubeNeck.profile_pos le_rfl (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rw [capFactor_height hx.2.le]
  exact div_pos (by linarith) (by linarith)

theorem innerRadial_mem {a : ℝ} (h : capHeight ≤ a) (h1 : a ≤ 1) :
    innerRadial a ∈ Icc (0 : ℝ) 3 := by
  obtain ⟨c0, c1⟩ := capFactor_mem h
  obtain ⟨i0, i1⟩ := innerSq_bounds (abs_le.2 ⟨by linarith [capHeight_pos], h1⟩)
  exact ⟨mul_nonneg (by linarith) c0, (mul_le_of_le_one_right (by linarith) c1).trans i1⟩

/-- The factor is smooth and increases, strictly at the tips. -/
theorem capFactor_smooth {a : ℝ} (h : capHeight ≤ a) :
    ContDiffAt ℝ ∞ capFactor a ∧
      ∃ d, HasDerivAt capFactor d a ∧ 0 ≤ d ∧ (a = capHeight → 0 < d) := by
  rcases lt_or_ge neckHeight a with hn | hn
  · have he : capFactor =ᶠ[𝓝 a] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hn] with t ht using capFactor_of_le ht.le
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he, 0,
      (hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq he, le_rfl,
      fun e => absurd (e ▸ hn) capHeight_lt_neckHeight.le.not_gt⟩
  have haM : a < maxHeight := hn.trans_lt neckHeight_lt_maxHeight
  have habs : |a| < maxHeight := abs_lt.2 ⟨by linarith [capHeight_pos, haM], haM⟩
  have he : capFactor =ᶠ[𝓝 a] squashedSq ∘ discProfile ∘ heightInv := by
    filter_upwards [gt_mem_nhds haM] with t ht using if_pos ht
  obtain ⟨hP, -⟩ := discProfile_mem (le_heightInv_of_le (by norm_num) h haM)
  have hden : (1 + 119 / 9 * discProfile (heightInv a)) ≠ 0 := by positivity
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_heightInv habs
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ he, ?_⟩
  · have hq : ContDiffAt ℝ ∞ squashedSq (discProfile (heightInv a)) :=
      (contDiffAt_const.mul contDiffAt_id).div
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hden
    have hp : ContDiff ℝ ∞ discProfile := contDiff_const.sub
      (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
    exact hq.comp a (hp.contDiffAt.comp a (contDiffAt_heightInv habs))
  have hq : HasDerivAt squashedSq (16 / (1 + 119 / 9 * discProfile (heightInv a)) ^ 2)
      (discProfile (heightInv a)) := by
    generalize discProfile (heightInv a) = P at hden ⊢
    refine (((hasDerivAt_id P).const_mul (16 : ℝ)).div
      (((hasDerivAt_id _).const_mul (119 / 9 : ℝ)).const_add 1) hden).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hp : HasDerivAt discProfile
      (TubeNeck.bulge * deriv expNegInvGlue (4 / 5 - heightInv a)) (heightInv a) := by
    have he' := ((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp)
      (4 / 5 - heightInv a)).hasDerivAt
    refine (((he'.comp (heightInv a) ((hasDerivAt_id _).const_sub (4 / 5))).const_mul
      TubeNeck.bulge).const_sub (9 / 25)).congr_deriv ?_
    ring
  have hb := TubeNeck.bulge_pos
  have h0 : 0 ≤ deriv expNegInvGlue (4 / 5 - heightInv a) := expNegInvGlue.monotone.deriv_nonneg
  refine ⟨_, (hq.comp a (hp.comp a hd)).congr_of_eventuallyEq he, by positivity, fun e => ?_⟩
  have h2 : (0 : ℝ) < 4 / 5 - heightInv a := by
    rw [e, capHeight, heightInv_height]
    norm_num
  rw [(expNegInvGlue_hasDerivAt_of_pos h2).deriv]
  have := expNegInvGlue.pos_of_pos h2
  positivity

theorem contDiffAt_innerRadial {a : ℝ} (h : capHeight ≤ a) (h1 : a < 1) :
    ContDiffAt ℝ ∞ innerRadial a :=
  (contDiffAt_innerSq (abs_lt.2 ⟨by linarith [capHeight_pos], h1⟩)).mul (capFactor_smooth h).1

/-- The square of the logarithm is small against the distance from the flat heights. -/
theorem mul_log_sq_le {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 10000) :
    e * Real.log (2 / e) ^ 2 ≤ 1 / 100 := by
  set t := √(1 / 10000 / e) with ht
  have h1t : 1 ≤ t := Real.one_le_sqrt.2 ((one_le_div h0).2 h1)
  have htt : t ^ 2 = 1 / 10000 / e := Real.sq_sqrt (by positivity)
  have h20000 : Real.log 20000 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show Real.exp 10 = Real.exp 1 ^ 10 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10)
  have hsplit : Real.log (2 / e) = Real.log 20000 + 2 * Real.log t := by
    rw [show 2 / e = 20000 * t ^ 2 by rw [htt]; field_simp; norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlt := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  have hL : Real.log (2 / e) ≤ 10 * t := by linarith
  have hL0 : 0 ≤ Real.log (2 / e) := Real.log_nonneg ((one_le_div h0).2 (by linarith))
  calc e * Real.log (2 / e) ^ 2 ≤ e * (10 * t) ^ 2 := by gcongr
    _ = 1 / 100 := by rw [mul_pow, htt]; field_simp; norm_num

/-- **The capped inner wall is steep.** -/
theorem exists_hasDerivAt_innerRadial {a : ℝ} (h : capHeight ≤ a) (h1 : a < 1) :
    ∃ d, HasDerivAt innerRadial d a ∧ 2 * innerRadial a < a * d := by
  have ha0 : 0 < a := capHeight_pos.trans_le h
  have habs : |a| < 1 := abs_lt.2 ⟨by linarith, h1⟩
  obtain ⟨-, d, hd, hd0, hdpos⟩ := capFactor_smooth h
  obtain ⟨hQ, -⟩ := capFactor_mem h
  have hi : HasDerivAt innerSq
      (a / ((1 - a ^ 2) * Real.log (2 / (1 - a ^ 2)) ^ 2 * halfWidth a)) a :=
    ((hasDerivAt_halfWidth habs).const_sub 4).congr_deriv (neg_neg _)
  refine ⟨_, hi.mul hd, ?_⟩
  obtain ⟨i0, i1⟩ := innerSq_bounds habs.le
  set u := a / ((1 - a ^ 2) * Real.log (2 / (1 - a ^ 2)) ^ 2 * halfWidth a)
  have ha2 : 9999 / 10000 ≤ a ^ 2 :=
    le_capHeight_sq.trans (pow_le_pow_left₀ capHeight_pos.le h 2)
  have he : 0 < 1 - a ^ 2 := by nlinarith
  have hsteep : 6 < a * u := by
    have hL := (log_pos_of_abs_lt_one habs).2
    have hw := one_le_halfWidth habs.le
    have hw' := halfWidth_le habs.le
    have hl := mul_log_sq_le he (by linarith)
    rw [← mul_div_assoc, ← sq, lt_div_iff₀ (by positivity)]
    calc 6 * ((1 - a ^ 2) * Real.log (2 / (1 - a ^ 2)) ^ 2 * halfWidth a)
        ≤ 6 * (1 / 100 * (8 / 5)) := by gcongr
      _ < 9999 / 10000 := by norm_num
      _ ≤ a ^ 2 := ha2
  rw [innerRadial]
  have key : 0 < capFactor a * (a * u - 2 * innerSq a) + innerSq a * (a * d) := by
    rcases hQ.lt_or_eq with hQ' | hQ'
    · have := mul_nonneg (show (0 : ℝ) ≤ innerSq a by linarith) (mul_nonneg ha0.le hd0)
      nlinarith [mul_pos hQ' (show 0 < a * u - 2 * innerSq a by linarith)]
    · rcases h.lt_or_eq with h' | h'
      · exact absurd hQ'.symm (capFactor_pos h').ne'
      · rw [← hQ', zero_mul, zero_add]
        exact mul_pos (by linarith) (mul_pos ha0 (hdpos h'.symm))
  linarith [key, show capFactor a * (a * u - 2 * innerSq a) + innerSq a * (a * d) =
    a * (u * capFactor a + innerSq a * d) - 2 * (innerSq a * capFactor a) by ring]

theorem continuousOn_innerRadial : ContinuousOn innerRadial (Icc capHeight 1) :=
  (continuousOn_innerSq.mono (Icc_subset_Icc (by linarith [capHeight_pos]) le_rfl)).mul
    fun a ha => (capFactor_smooth ha.1).1.continuousAt.continuousWithinAt

/-- **The quotient of the inner wall increases.** -/
theorem strictMonoOn_innerRatio :
    StrictMonoOn (fun a => innerRadial a / a ^ 2) (Icc capHeight 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_innerRadial.div (continuousOn_id.pow 2)
      fun a ha => pow_ne_zero 2 (capHeight_pos.trans_le ha.1).ne') fun a ha => ?_
  rw [interior_Icc] at ha
  have ha0 : 0 < a := capHeight_pos.trans ha.1
  obtain ⟨d, hd, hlt⟩ := exists_hasDerivAt_innerRadial ha.1.le ha.2
  have hq : HasDerivAt (fun t => innerRadial t / t ^ 2) _ a :=
    hd.fun_div (hasDerivAt_pow 2 a) (pow_ne_zero 2 ha0.ne')
  rw [hq.deriv]
  refine div_pos ?_ (by positivity)
  have := mul_pos ha0 (sub_pos.2 hlt)
  simp only [Nat.add_one_sub_one, pow_one]
  push_cast
  linarith

theorem innerRatio_one : innerRadial 1 / 1 ^ 2 = 3 := by
  rw [innerRadial_of_le neckHeight_lt_one.le, innerSq, halfWidth_of_abs_eq_one abs_one]
  norm_num

theorem exists_innerRatio_eq {κ : ℝ} (h : κ ∈ Icc (0 : ℝ) 3) :
    ∃ a ∈ Icc capHeight 1, innerRadial a = κ * a ^ 2 := by
  obtain ⟨a, ha, he⟩ : κ ∈ (fun a => innerRadial a / a ^ 2) '' Icc capHeight 1 := by
    have hc : ContinuousOn (fun a => innerRadial a / a ^ 2) (Icc capHeight 1) :=
      continuousOn_innerRadial.div (continuousOn_id.pow 2)
        fun a ha => pow_ne_zero 2 (capHeight_pos.trans_le ha.1).ne'
    refine intermediate_value_Icc capHeight_lt_one.le hc ?_
    simp only [innerRatio_one, innerRadial_capHeight, zero_div]
    exact h
  exact ⟨a, ha, (div_eq_iff (pow_ne_zero 2 (capHeight_pos.trans_le ha.1).ne')).1 he⟩

/-- **The quotient of the outer wall decreases.** -/
theorem strictAntiOn_outerRatio :
    StrictAntiOn (fun a => (4 + halfWidth a) / a ^ 2) (Ioc 0 1) := fun a ha b hb hab => by
  have hw := halfWidth_le_halfWidth (a := a) (b := b)
    (by rw [abs_of_pos ha.1, abs_of_pos hb.1]; exact hab.le) (by rw [abs_of_pos hb.1]; exact hb.2)
  have h4 : 0 < 4 + halfWidth a := by
    have : 0 ≤ halfWidth a := Real.sqrt_nonneg _
    linarith
  exact div_lt_div₀' (by linarith) (pow_lt_pow_left₀ hab ha.1.le two_ne_zero) h4 (pow_pos ha.1 2)

theorem exists_outerRatio_eq {κ : ℝ} (h : 5 ≤ κ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, 4 + halfWidth a = κ * a ^ 2 := by
  set a₀ := √(4 / κ) with ha₀
  have hκ : (0 : ℝ) < κ := by linarith
  have h0 : 0 < a₀ := Real.sqrt_pos.2 (by positivity)
  have h01 : a₀ ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hκ).2 (by linarith))
  have hsq : a₀ ^ 2 = 4 / κ := Real.sq_sqrt (by positivity)
  obtain ⟨a, ha, he⟩ : κ ∈ (fun a => (4 + halfWidth a) / a ^ 2) '' Icc a₀ 1 := by
    have hc : ContinuousOn (fun a => (4 + halfWidth a) / a ^ 2) (Icc a₀ 1) :=
      (continuousOn_const.add (continuousOn_halfWidth.mono
        (Icc_subset_Icc (by linarith) le_rfl))).div (continuousOn_id.pow 2)
        fun a ha => pow_ne_zero 2 (h0.trans_le ha.1).ne'
    refine intermediate_value_Icc' h01 hc ⟨?_, ?_⟩
    · simp only [halfWidth_of_abs_eq_one abs_one]
      linarith
    · rw [hsq, le_div_iff₀ (by positivity), mul_div_cancel₀ _ hκ.ne']
      linarith [show 0 ≤ halfWidth a₀ from Real.sqrt_nonneg _]
  exact ⟨a, ⟨h0.trans_le ha.1, ha.2⟩,
    (div_eq_iff (pow_ne_zero 2 (h0.trans_le ha.1).ne')).1 he⟩

end Lasagna.StandardHandle

end
