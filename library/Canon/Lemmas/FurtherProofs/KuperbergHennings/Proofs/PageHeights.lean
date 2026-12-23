/-
The heights on the surfaces over the lines of a page.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.HeightInverse
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageLines
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The heights over the lines of a page

The surface `v₀ = S * spread` over a line of a page meets the spun domain in a curve, which comes
down from the highest point and ends at a slit or at the boundary.  A function of the height is
positive exactly before this end, so that its value can serve as a coordinate along the curve.

## Main definitions

* `FurtherProofs.KuperbergHennings.PageLines.rise`, `heights`: the functions.

## Main results

* `FurtherProofs.KuperbergHennings.PageLines.isHeight`: they are heights.
* `FurtherProofs.KuperbergHennings.PageLines.heightInv_mem`, `heightInv_pos`,
  `heightInv_eq_zero`: where the points of a given height are.
-/

open Set Filter Manifold.SpunDomain
open scoped ContDiff Topology
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The derivative of the smooth transition vanishes where the function is `1`. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : 1 ≤ t) : deriv smoothTransition t = 0 :=
  IsLocalMax.deriv_eq_zero (.of_forall fun s => by
    rw [smoothTransition.one_of_one_le ht]
    exact smoothTransition.le_one s)

namespace PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} (L : PageLines f slit base top)

/-- The quotient of `-f` by the square of the spread. -/
def rise (q : ℝ × ℝ) : ℝ :=
  -f !₂[L.pos q, q.2] / L.spread q ^ 2

/-- The height function on the surface `v₀ = S * spread` over the line `l`, for `q = (l, S)`. -/
def heights (q : ℝ × ℝ) (y : ℝ) : ℝ :=
  smoothTransition (L.gap (q.1, y)) * √(L.rise (q.1, y) - q.2 ^ 2)

variable {L}

/-- The function is positive where the line has reached neither a slit nor the boundary. -/
theorem heights_pos_iff {q : ℝ × ℝ} {y : ℝ} :
    0 < L.heights q y ↔ 0 < L.gap (q.1, y) ∧ q.2 ^ 2 < L.rise (q.1, y) := by
  have h1 := smoothTransition.nonneg (L.gap (q.1, y))
  have h2 := Real.sqrt_nonneg (L.rise (q.1, y) - q.2 ^ 2)
  rw [heights, mul_pos_iff, or_iff_left fun h => by linarith [h.1]]
  refine and_congr ⟨fun h => ?_, smoothTransition.pos_of_pos⟩ (by rw [Real.sqrt_pos, sub_pos])
  by_contra hc
  exact h.ne' (smoothTransition.zero_of_nonpos (not_lt.1 hc))

/-- On the page the function `f` is at most zero where the rise is at least zero. -/
theorem apply_nonpos {q : ℝ × ℝ} (h : q.2 < 1) {s : ℝ} (hq : s ^ 2 ≤ L.rise q) :
    f !₂[L.pos q, q.2] ≤ 0 := by
  have h1 := L.spread_pos q h
  have h2 := (sq_nonneg s).trans hq
  rw [rise, le_div_iff₀ (by positivity)] at h2
  linarith

/-- On the page the function `f` is negative where the rise is positive. -/
theorem apply_neg {q : ℝ × ℝ} (h : q.2 < 1) {s : ℝ} (hq : s ^ 2 < L.rise q) :
    f !₂[L.pos q, q.2] < 0 := by
  have h1 := L.spread_pos q h
  have h2 := (sq_nonneg s).trans_lt hq
  rw [rise, lt_div_iff₀ (by positivity)] at h2
  linarith

/-- The base points are on the boundary. -/
theorem notMem_base {q : ℝ × ℝ} (h : f !₂[L.pos q, q.2] < 0) : !₂[L.pos q, q.2] ∉ base :=
  fun hb => h.ne (L.eq_zero_of_mem_base _ hb)

variable (h : IsDefining f)

include h in
/-- The rise is continuous on the lines. -/
theorem continuousAt_rise {q : ℝ × ℝ} (hy : q.2 < 1) (hq : 0 ≤ L.gap q) :
    ContinuousAt L.rise q := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ => (!₂[L.pos q, q.2] : Plane)) q := by
    have := L.continuousAt_pos q hy hq
    fun_prop
  exact ((h.contDiff.continuous.continuousAt.comp h1).neg).div
    ((L.continuousAt_spread q hy hq).pow 2) (pow_pos (L.spread_pos q hy) 2).ne'

include h in
/-- The height functions are continuous. -/
theorem continuousAt_heights {q : ℝ × ℝ} {y : ℝ} (hy : y < 1) :
    ContinuousAt (Function.uncurry L.heights) (q, y) := by
  have h0 : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2) := by fun_prop
  have h1 : Continuous fun p : (ℝ × ℝ) × ℝ => L.gap (p.1.1, p.2) :=
    L.contDiff_gap.continuous.comp h0
  rcases lt_or_ge (L.gap (q.1, y)) 0 with hg | hg
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isOpen_lt h1 continuous_const).mem_nhds (x := (q, y)) hg] with p hp
    exact (mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (le_of_lt hp)) _).symm
  · have h2 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => L.rise (p.1.1, p.2)) (q, y) :=
      ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.rise)
        (continuousAt_rise h (q := (q.1, y)) hy hg) h0.continuousAt
    exact (smoothTransition.continuous.comp h1).continuousAt.mul
      (h2.sub (by fun_prop)).sqrt

include h in
/-- The rise is smooth on the lines away from the base points. -/
theorem contDiffAt_rise {q : ℝ × ℝ} (hy : q.2 < 1) (hq : 0 ≤ L.gap q)
    (hf : f !₂[L.pos q, q.2] ≤ 0) (hb : !₂[L.pos q, q.2] ∉ base) : ContDiffAt ℝ ∞ L.rise q := by
  have h0 := L.contDiffAt_pos q hy hq hf hb
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (!₂[L.pos q, q.2] : Plane)) q :=
    contDiffAt_euclidean.2 fun i => by
      fin_cases i
      · exact h0
      · exact contDiffAt_snd
  exact ((h.contDiff.contDiffAt.comp q h1).neg).div
    ((L.contDiffAt_spread q hy hq hf hb).pow 2) (pow_pos (L.spread_pos q hy) 2).ne'

include h in
/-- The height functions are smooth where they are positive. -/
theorem contDiffAt_heights {q : ℝ × ℝ} {y : ℝ} (hy : y < 1) (hq : 0 < L.heights q y) :
    ContDiffAt ℝ ∞ (Function.uncurry L.heights) (q, y) := by
  obtain ⟨hg, hr⟩ := heights_pos_iff.1 hq
  have hf := apply_neg (q := (q.1, y)) hy hr
  have h0 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2) := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => L.rise (p.1.1, p.2)) (q, y) :=
    ContDiffAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.rise) (q, y)
      (contDiffAt_rise h (q := (q.1, y)) hy hg.le hf.le (notMem_base hf)) h0.contDiffAt
  exact ((smoothTransition.contDiff.comp (L.contDiff_gap.comp h0)).contDiffAt).mul
    ((h1.sub (by fun_prop)).sqrt (sub_pos.2 hr).ne')

include h in
/-- The height functions increase where they are positive. -/
theorem deriv_heights_pos {q : ℝ × ℝ} {y : ℝ} (hy : y < 1) (hq : 0 < L.heights q y) :
    0 < deriv (L.heights q) y := by
  obtain ⟨hg, hr⟩ := heights_pos_iff.1 hq
  have hf := apply_neg (q := (q.1, y)) hy hr
  have h0 : HasDerivAt (fun y => (q.1, y)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y q.1).prodMk (hasDerivAt_id y)
  have h1 : HasDerivAt (fun y => L.rise (q.1, y)) (fderiv ℝ L.rise (q.1, y) (0, 1)) y :=
    ((contDiffAt_rise h (q := (q.1, y)) hy hg.le hf.le (notMem_base hf)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt y h0
  have h2 : HasDerivAt (fun y => L.gap (q.1, y)) (fderiv ℝ L.gap (q.1, y) (0, 1)) y :=
    ((L.contDiff_gap.differentiable (by simp)) (q.1, y)).hasFDerivAt.comp_hasDerivAt y h0
  have h3 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (L.gap (q.1, y))).hasDerivAt.comp y h2
  have h4 := h3.mul ((h1.sub_const (q.2 ^ 2)).sqrt (sub_pos.2 hr).ne')
  have h5 : HasDerivAt (L.heights q) _ y := h4
  rw [h5.deriv]
  have h6 : 0 < fderiv ℝ L.rise (q.1, y) (0, 1) :=
    L.fderiv_rise_pos (q.1, y) hy hg.le hf.le (notMem_base hf)
  have h7 : 0 ≤ deriv smoothTransition (L.gap (q.1, y)) * fderiv ℝ L.gap (q.1, y) (0, 1) := by
    rcases lt_or_ge (L.gap (q.1, y)) 1 with h | h
    · exact mul_nonneg smoothTransition.monotone.deriv_nonneg
        (L.fderiv_gap_pos (q.1, y) hy hg.le h).le
    · rw [deriv_smoothTransition_eq_zero h, zero_mul]
  have h8 := smoothTransition.pos_of_pos hg
  have h9 := Real.sqrt_pos.2 (sub_pos.2 hr)
  have h10 := div_pos h6 (mul_pos two_pos h9)
  exact add_pos_of_nonneg_of_pos (mul_nonneg h7 h9.le) (mul_pos h8 h10)

/-- A line which has not ended has not ended at greater heights. -/
theorem lt_heights {q : ℝ × ℝ} {y y' : ℝ} (hy : y < y') (hy' : y' < 1) (hg : 0 ≤ L.gap (q.1, y))
    (hr : q.2 ^ 2 ≤ L.rise (q.1, y)) : 0 < L.heights q y' := by
  obtain ⟨h1, h2⟩ := L.lt_of_lt q.1 y y' hy hy' hg (apply_nonpos (q := (q.1, y)) (hy.trans hy') hr)
  exact heights_pos_iff.2 ⟨h1, hr.trans_lt h2⟩

/-- Near the highest point the height function is that of the ball. -/
theorem heights_of_round {q : ℝ × ℝ} {y : ℝ} (h0 : 0 ≤ y) (hy : y < 1)
    (hq : q.1 * (1 - y) ≤ 2 * y - 1) :
    L.heights q y = √((1 + y) / (1 - y) - q.1 ^ 2 - q.2 ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := L.round q.1 y h0 hy hq
  have h5 : 1 - y ≠ 0 := (sub_pos.2 hy).ne'
  rw [heights, smoothTransition.one_of_one_le h3, one_mul, rise]
  congr 2
  rw [h2]
  dsimp only
  rw [h1, h4]
  field_simp
  ring

include h in
/-- **The functions are heights** on the surfaces over the lines. -/
theorem isHeight : IsHeight 1 L.heights where
  continuousOn := fun ⟨_, _⟩ hp => (continuousAt_heights h hp).continuousWithinAt
  contDiffAt := contDiffAt_heights h
  deriv_pos := deriv_heights_pos h
  pos_of_lt hq hy hy' := by
    obtain ⟨hg, hr⟩ := heights_pos_iff.1 hq
    exact lt_heights hy hy' hg.le hr.le
  tendsto q := by
    have h1 : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun y : ℝ => 1 - y := by fun_prop
        have h4 := h3.tendsto 1
        rw [sub_self] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1) using sub_pos.2 hy
    have h2 : Tendsto (fun y : ℝ => (1 + y) / (1 - y)) (𝓝[<] 1) atTop := by
      have h3 : Tendsto (fun y : ℝ => 1 + y) (𝓝[<] 1) (𝓝 (1 + 1)) :=
        ((continuous_const.add continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
      exact h3.pos_mul_atTop (by norm_num) h1.inv_tendsto_nhdsGT_zero
    have h4 : Tendsto (fun y : ℝ => √((1 + y) / (1 - y) - q.1 ^ 2 - q.2 ^ 2)) (𝓝[<] 1) atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((h2.atTop_add (tendsto_const_nhds (x := -q.1 ^ 2 - q.2 ^ 2))).congr fun y => by ring)
    refine h4.congr' ?_
    have h5 : ∀ᶠ y : ℝ in 𝓝 1, q.1 * (1 - y) < 2 * y - 1 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with y hy hy' h0
    exact (heights_of_round (le_of_lt h0) hy' hy.le).symm
  exists_nonpos q := by
    by_contra! hc
    obtain ⟨C, hC⟩ := h.isCompact.isBounded.exists_norm_le
    obtain ⟨y, hy, hyC⟩ : ∃ y : ℝ, y < 1 ∧ y < -C :=
      ⟨min (-C - 1) 0, (min_le_right _ _).trans_lt one_pos,
        (min_le_left _ _).trans_lt (by linarith)⟩
    obtain ⟨-, hr⟩ := heights_pos_iff.1 (hc y hy)
    have h1 := hC _ (apply_neg (q := (q.1, y)) hy hr).le
    have h2 : |y| ≤ C := (PiLp.norm_apply_le (!₂[L.pos (q.1, y), y] : Plane) 1).trans h1
    linarith [neg_abs_le y]
  eventually_nonpos {q y y'} hy hy' hq := by
    have hy1 := hy.trans hy'
    have h1 : Continuous fun r : ℝ × ℝ => L.gap (r.1, y) :=
      L.contDiff_gap.continuous.comp (by fun_prop)
    rcases lt_or_ge (L.gap (q.1, y)) 0 with hg | hg
    · filter_upwards [(isOpen_lt h1 continuous_const).mem_nhds (x := q) hg] with r hr
      exact (mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (le_of_lt hr)) _).le
    · have h2 : L.rise (q.1, y) < q.2 ^ 2 := by
        by_contra hc
        exact hq.not_gt (lt_heights hy hy' hg (not_lt.1 hc))
      have h3 : ContinuousAt (fun r : ℝ × ℝ => L.rise (r.1, y)) q :=
        ContinuousAt.comp (f := fun r : ℝ × ℝ => (r.1, y)) (g := L.rise)
          (continuousAt_rise h (q := (q.1, y)) hy1 hg) (by fun_prop)
      filter_upwards [h3.eventually_lt (by fun_prop : ContinuousAt (fun r : ℝ × ℝ => r.2 ^ 2) q) h2]
        with r hr
      exact (mul_eq_zero_of_right _ (Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hr.le))).le

include h in
/-- The points of height at least zero are on the line or at its end. -/
theorem heightInv_mem (q : ℝ × ℝ) {z : ℝ} (hz : 0 ≤ z) :
    heightInv 1 L.heights q z < 1 ∧ 0 ≤ L.gap (q.1, heightInv 1 L.heights q z) ∧
      q.2 ^ 2 ≤ L.rise (q.1, heightInv 1 L.heights q z) := by
  set y := heightInv 1 L.heights q z with hy
  have hy1 : y < 1 := (isHeight h).heightInv_lt hz
  have hev : ∀ᶠ t in 𝓝[>] y, 0 < L.gap (q.1, t) ∧ q.2 ^ 2 < L.rise (q.1, t) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy1)] with t ht ht'
    exact heights_pos_iff.1 (hz.trans_lt (((isHeight h).heightInv_lt_iff hz ht').1 ht))
  have hg : 0 ≤ L.gap (q.1, y) := by
    have h1 : Continuous fun t => L.gap (q.1, t) := L.contDiff_gap.continuous.comp (by fun_prop)
    exact ge_of_tendsto (h1.continuousAt.mono_left nhdsWithin_le_nhds)
      (hev.mono fun t ht => ht.1.le)
  refine ⟨hy1, hg, ?_⟩
  have h2 : ContinuousAt (fun t => L.rise (q.1, t)) y :=
    ContinuousAt.comp (f := fun t => (q.1, t)) (g := L.rise)
      (continuousAt_rise h (q := (q.1, y)) hy1 hg) (by fun_prop)
  exact ge_of_tendsto (h2.mono_left nhdsWithin_le_nhds) (hev.mono fun t ht => ht.2.le)

include h in
/-- The points of positive height are on the line. -/
theorem heightInv_pos (q : ℝ × ℝ) {z : ℝ} (hz : 0 < z) :
    0 < L.gap (q.1, heightInv 1 L.heights q z) ∧
      q.2 ^ 2 < L.rise (q.1, heightInv 1 L.heights q z) :=
  heights_pos_iff.1 (((isHeight h).apply_heightInv hz.le).symm ▸ hz)

include h in
/-- The point of height zero is on a slit or at the boundary. -/
theorem heightInv_eq_zero (q : ℝ × ℝ) :
    L.gap (q.1, heightInv 1 L.heights q 0) = 0 ∨
      L.rise (q.1, heightInv 1 L.heights q 0) = q.2 ^ 2 := by
  obtain ⟨-, h1, h2⟩ := heightInv_mem (L := L) h q le_rfl
  by_contra! hc
  have h3 := heights_pos_iff (L := L).2 ⟨h1.lt_of_ne' hc.1, h2.lt_of_ne' hc.2⟩
  exact h3.ne' ((isHeight h).apply_heightInv le_rfl)

end PageLines

end FurtherProofs.KuperbergHennings

end
