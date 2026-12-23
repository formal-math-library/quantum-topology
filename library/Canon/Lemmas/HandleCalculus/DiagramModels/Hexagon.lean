/-
The hexagon over which the standard surface of genus two has four sheets.
-/
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The flip of the hexagon of genus two

The upper half of the disc with two holes is a hexagon, whose edges lie alternately on the rim,
where the profile of the standard surface vanishes, and on the axis.  A homeomorphism of the
hexagon exchanges the two kinds of edges: the hexagon goes to the closed disc with the six
corners at the sixth roots of one, and the disc is turned by a sixth.

## Main results

* `HandleCalculus.DiagramModels.exists_hexFlip`: the homeomorphism.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface.StandardModel

/-- The upper half of the disc with two holes. -/
def hexagon : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ 0 ≤ profile 2 p.1 p.2}

/-- The profile of genus two. -/
theorem profile_two_eq (x y : ℝ) :
    profile 2 x y =
      (1 - x ^ 2 - y ^ 2) * (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) *
        ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) := by
  simp only [profile, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- Membership in the region of genus two. -/
theorem profile_two_nonneg_iff {x y : ℝ} :
    0 ≤ profile 2 x y ↔ x ^ 2 + y ^ 2 ≤ 1 ∧ 1 / 36 ≤ (|x| - 1 / 2) ^ 2 + y ^ 2 := by
  rw [profile_nonneg_iff, Fin.forall_fin_two]
  simp only [hole, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;>
    first
    | exact ⟨by linarith, by nlinarith [h2.1, h2.2]⟩
    | exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- The lower edge of the hexagon as a graph. -/
def hexBottom (x : ℝ) : ℝ :=
  √(max 0 (1 / 36 - (|x| - 1 / 2) ^ 2))

/-- The upper edge of the hexagon as a graph. -/
def hexTop (x : ℝ) : ℝ :=
  √(1 - x ^ 2)

/-- The lower edge is on or above the axis. -/
theorem hexBottom_nonneg (x : ℝ) : 0 ≤ hexBottom x := Real.sqrt_nonneg _

/-- The upper edge is on or above the axis. -/
theorem hexTop_nonneg (x : ℝ) : 0 ≤ hexTop x := Real.sqrt_nonneg _

/-- Off the ends the lower edge is below the upper one. -/
theorem hexBottom_lt_top {x : ℝ} (hx : |x| < 1) : hexBottom x < hexTop x := by
  have h0 := abs_nonneg x
  refine Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt ?_ ?_) <;>
    nlinarith [sq_abs x]

/-- Where the lower edge is on the axis. -/
theorem hexBottom_eq_zero_iff {x : ℝ} : hexBottom x = 0 ↔ 1 / 36 ≤ (|x| - 1 / 2) ^ 2 := by
  rw [hexBottom, Real.sqrt_eq_zero (le_max_left _ _), max_eq_left_iff, sub_nonpos]

/-- At the ends the lower edge is on the axis. -/
theorem hexBottom_of_abs_eq_one {x : ℝ} (hx : |x| = 1) : hexBottom x = 0 :=
  hexBottom_eq_zero_iff.2 (by rw [hx]; norm_num)

/-- The hexagon lies between its two graphs. -/
theorem mem_hexagon_iff {p : ℝ × ℝ} :
    p ∈ hexagon ↔ |p.1| ≤ 1 ∧ hexBottom p.1 ≤ p.2 ∧ p.2 ≤ hexTop p.1 := by
  obtain ⟨x, y⟩ := p
  simp only [hexagon, mem_ofPred_eq, profile_two_nonneg_iff, hexBottom, hexTop]
  constructor
  · rintro ⟨hy, h1, h2⟩
    refine ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith), ?_, ?_⟩
    · rw [Real.sqrt_le_left hy]
      exact max_le (sq_nonneg y) (by linarith)
    · exact Real.le_sqrt_of_sq_le (by linarith)
  · rintro ⟨hx, h1, h2⟩
    have hy : 0 ≤ y := (Real.sqrt_nonneg _).trans h1
    have h1' := (Real.sqrt_le_left hy).1 h1
    have hx' : x ^ 2 ≤ 1 := by nlinarith [abs_le_one_iff_mul_self_le_one.1 hx]
    have h2' := (Real.le_sqrt hy (by linarith)).1 h2
    exact ⟨hy, by linarith, by linarith [le_max_right (0 : ℝ) (1 / 36 - (|x| - 1 / 2) ^ 2)]⟩

/-- The corners on the axis go to `1 / 7` and `1 / 2`. -/
def regrade (x : ℝ) : ℝ :=
  3 / 7 * x + 9 / 14 * (max 0 (x - 1 / 3) - max 0 (-x - 1 / 3)) +
    3 / 7 * (max 0 (x - 2 / 3) - max 0 (-x - 2 / 3))

/-- The regrading is continuous. -/
theorem continuous_regrade : Continuous regrade := by unfold regrade; fun_prop

/-- The regrading increases. -/
theorem regrade_strictMono : StrictMono regrade := fun x y h => by
  have h1 : max 0 (x - 1 / 3) ≤ max 0 (y - 1 / 3) := max_le_max le_rfl (by linarith)
  have h2 : max 0 (-y - 1 / 3) ≤ max 0 (-x - 1 / 3) := max_le_max le_rfl (by linarith)
  have h3 : max 0 (x - 2 / 3) ≤ max 0 (y - 2 / 3) := max_le_max le_rfl (by linarith)
  have h4 : max 0 (-y - 2 / 3) ≤ max 0 (-x - 2 / 3) := max_le_max le_rfl (by linarith)
  simp only [regrade]
  linarith

/-- The regrading is odd. -/
theorem regrade_neg (x : ℝ) : regrade (-x) = -regrade x := by
  simp only [regrade, neg_neg]
  ring

/-- The regrading commutes with the absolute value. -/
theorem abs_regrade (x : ℝ) : |regrade x| = regrade |x| := by
  have h0 : regrade 0 = 0 := by norm_num [regrade]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (h0 ▸ regrade_strictMono.monotone h)]
  · rw [abs_of_nonpos h, regrade_neg, abs_of_nonpos (h0 ▸ regrade_strictMono.monotone h)]

/-- The regraded corners. -/
theorem regrade_values :
    regrade (1 / 3) = 1 / 7 ∧ regrade (2 / 3) = 1 / 2 ∧ regrade 1 = 1 ∧ regrade (-1) = -1 := by
  norm_num [regrade]

/-- The regrading respects the corners. -/
theorem abs_regrade_le_iff {x : ℝ} :
    (|regrade x| ≤ 1 ↔ |x| ≤ 1) ∧ (|regrade x| = 1 ↔ |x| = 1) ∧
    (|regrade x| ≤ 1 / 2 ↔ |x| ≤ 2 / 3) ∧ (1 / 7 ≤ |regrade x| ↔ 1 / 3 ≤ |x|) := by
  rw [abs_regrade]
  obtain ⟨h3, h2, h1, -⟩ := regrade_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← h1]
    exact regrade_strictMono.le_iff_le
  · conv_lhs => rw [← h1]
    exact regrade_strictMono.injective.eq_iff
  · conv_lhs => rw [← h2]
    exact regrade_strictMono.le_iff_le
  · conv_lhs => rw [← h3]
    exact regrade_strictMono.le_iff_le

/-- The vertical segments of the hexagon go affinely to those of the disc. -/
def toDisc (p : ℝ × ℝ) : ℂ :=
  ⟨regrade p.1,
    (2 * ((p.2 - hexBottom p.1) / (hexTop p.1 - hexBottom p.1)) - 1) * hexTop (regrade p.1)⟩

/-- The share of a point on its vertical segment. -/
theorem toDisc_frac_mem {p : ℝ × ℝ} (hp : p ∈ hexagon) :
    (p.2 - hexBottom p.1) / (hexTop p.1 - hexBottom p.1) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hx, hb, ht⟩ := mem_hexagon_iff.1 hp
  exact ⟨div_nonneg (by linarith) (by linarith),
    div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The image is in the disc. -/
theorem norm_toDisc_le {p : ℝ × ℝ} (hp : p ∈ hexagon) : ‖toDisc p‖ ≤ 1 := by
  have hx := (abs_regrade_le_iff (x := p.1)).1.2 (mem_hexagon_iff.1 hp).1
  obtain ⟨h0, h1⟩ := toDisc_frac_mem hp
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp only [toDisc]
  have ht : hexTop (regrade p.1) * hexTop (regrade p.1) = 1 - regrade p.1 ^ 2 := by
    rw [hexTop, Real.mul_self_sqrt]
    nlinarith [sq_abs (regrade p.1), abs_nonneg (regrade p.1)]
  nlinarith [hexTop_nonneg (regrade p.1),
    mul_le_mul_of_nonneg_right
      (show (2 * ((p.2 - hexBottom p.1) / (hexTop p.1 - hexBottom p.1)) - 1) ^ 2 ≤ 1 by nlinarith)
      (mul_self_nonneg (hexTop (regrade p.1)))]

/-- The map to the disc is continuous. -/
theorem continuousOn_toDisc : ContinuousOn toDisc hexagon := by
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      (2 * ((p.2 - hexBottom p.1) / (hexTop p.1 - hexBottom p.1)) - 1) * hexTop (regrade p.1))
      hexagon := by
    intro p hp
    by_cases hx : |p.1| = 1
    · have hv : hexTop (regrade p.1) = 0 := by
        rw [hexTop, ← sq_abs, (abs_regrade_le_iff.2.1).2 hx]
        simp
      rw [ContinuousWithinAt, hv, mul_zero]
      refine squeeze_zero_norm' (a := fun q : ℝ × ℝ => hexTop (regrade q.1)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨h0, h1⟩ := toDisc_frac_mem hq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hexTop_nonneg _)]
        refine mul_le_of_le_one_left (hexTop_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      · have : Continuous fun q : ℝ × ℝ => hexTop (regrade q.1) := by
          unfold hexTop regrade; fun_prop
        exact (hv ▸ this.continuousWithinAt.tendsto :)
    · have hlt : |p.1| < 1 := lt_of_le_of_ne (mem_hexagon_iff.1 hp).1 hx
      have h := sub_ne_zero.2 (hexBottom_lt_top hlt).ne'
      have hb : Continuous fun q : ℝ × ℝ => hexBottom q.1 := by unfold hexBottom; fun_prop
      have ht : Continuous fun q : ℝ × ℝ => hexTop q.1 := by unfold hexTop; fun_prop
      have htr : Continuous fun q : ℝ × ℝ => hexTop (regrade q.1) := by
        unfold hexTop regrade; fun_prop
      exact ((((continuous_snd.sub hb).continuousAt.div (ht.sub hb).continuousAt h).const_mul 2).sub
        continuousAt_const |>.mul htr.continuousAt).continuousWithinAt
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((continuous_regrade.comp continuous_fst).continuousOn.prodMk hc)

/-- The map to the disc is injective. -/
theorem injOn_toDisc : InjOn toDisc hexagon := fun p hp q hq he => by
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 he
  have h1 : p.1 = q.1 := regrade_strictMono.injective hr
  refine Prod.ext h1 ?_
  obtain ⟨hx, hb, ht⟩ := mem_hexagon_iff.1 hp
  obtain ⟨-, hb', ht'⟩ := mem_hexagon_iff.1 hq
  by_cases hx1 : |p.1| = 1
  · have h0 : hexTop p.1 = 0 := by rw [hexTop, ← sq_abs, hx1]; simp
    rw [← h1] at hb' ht'
    linarith [hexBottom_nonneg p.1]
  · have hlt : |p.1| < 1 := lt_of_le_of_ne hx hx1
    have hT : hexTop (regrade p.1) ≠ 0 := by
      have hr1 : |regrade p.1| < 1 := lt_of_le_of_ne (abs_regrade_le_iff.1.2 hx)
        fun h => hx1 (abs_regrade_le_iff.2.1.1 h)
      exact (Real.sqrt_pos.2 (by nlinarith [sq_abs (regrade p.1), abs_nonneg (regrade p.1)])).ne'
    simp only [toDisc, ← h1] at hi
    have h2 := mul_right_cancel₀ hT hi
    have hd := sub_ne_zero.2 (hexBottom_lt_top hlt).ne'
    field_simp at h2
    linarith

/-- The map covers the disc. -/
theorem surjOn_toDisc : SurjOn toDisc hexagon (closedBall 0 1) := by
  intro z hz
  have hz' : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply] at hz
    linarith
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    continuous_regrade.continuousOn (show z.re ∈ Icc (regrade (-1)) (regrade 1) by
      rw [regrade_values.2.2.1, regrade_values.2.2.2]
      constructor <;> nlinarith [sq_nonneg z.im])
  have habs : |x| ≤ 1 := abs_le.2 hx
  set T := hexTop (regrade x) with hT
  have hT2 : T ^ 2 = 1 - z.re ^ 2 := by
    rw [hT, hexTop, hxr, Real.sq_sqrt (by nlinarith [sq_nonneg z.im])]
  have hi : |z.im| ≤ T :=
    abs_le_of_sq_le_sq (by rw [hT2]; linarith) (hexTop_nonneg _)
  set f := (z.im / T + 1) / 2 with hf
  have hfI : f ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨a, b⟩ := abs_le.1 (show |z.im / T| ≤ 1 by
      rw [abs_div, abs_of_nonneg (hexTop_nonneg _)]; exact div_le_one_of_le₀ hi (hexTop_nonneg _))
    constructor <;> rw [hf] <;> linarith
  have hbt : hexBottom x ≤ hexTop x := by
    rcases habs.lt_or_eq with h | h
    · exact (hexBottom_lt_top h).le
    · rw [hexBottom_of_abs_eq_one h]; exact hexTop_nonneg _
  refine ⟨(x, hexBottom x + f * (hexTop x - hexBottom x)), mem_hexagon_iff.2 ⟨habs, ?_, ?_⟩, ?_⟩
  · nlinarith [hfI.1]
  · show hexBottom x + f * (hexTop x - hexBottom x) ≤ hexTop x
    nlinarith [hfI.2]
  · refine Complex.ext hxr ?_
    simp only [toDisc, add_sub_cancel_left]
    rcases habs.lt_or_eq with h | h
    · have h' := sub_ne_zero.2 (hexBottom_lt_top h).ne'
      rw [mul_div_assoc, div_self h', mul_one, hf]
      by_cases hT0 : T = 0
      · rw [hT0] at hi
        rw [← hT, hT0, mul_zero, abs_eq_zero.1 (le_antisymm hi (abs_nonneg _))]
      · rw [← hT]
        field_simp
        ring
    · have h0 : T = 0 := by
        rw [hT, hexTop, ← sq_abs, (abs_regrade_le_iff.2.1).2 h]
        simp
      rw [h0] at hi
      rw [← hT, h0, mul_zero, abs_eq_zero.1 (le_antisymm hi (abs_nonneg _))]

/-- The Möbius map of the disc which moves `±1` to two neighbouring sixth roots of one. -/
def mobius (z : ℂ) : ℂ :=
  (z + (√3 / 3 : ℝ) * Complex.I) / (1 - (√3 / 3 : ℝ) * Complex.I * z)

/-- The inverse of the Möbius map. -/
def mobiusInv (w : ℂ) : ℂ :=
  (w - (√3 / 3 : ℝ) * Complex.I) / (1 + (√3 / 3 : ℝ) * Complex.I * w)

/-- The coefficient of the Moebius map is small. -/
theorem norm_coef_mul_lt {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((√3 / 3 : ℝ) : ℂ) * Complex.I * z‖ < 1 := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h : √3 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  nlinarith [norm_nonneg z, Real.sqrt_nonneg 3]

/-- The denominators do not vanish on the disc. -/
theorem mobius_den_ne {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ((√3 / 3 : ℝ) : ℂ) * Complex.I * z ≠ 0 ∧
      1 + ((√3 / 3 : ℝ) : ℂ) * Complex.I * z ≠ 0 := by
  have h := norm_coef_mul_lt hz
  constructor <;> intro e
  · rw [← sub_eq_zero.1 e, norm_one] at h
    exact lt_irrefl _ h
  · rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one] at h
    exact lt_irrefl _ h

/-- Numerator against denominator of the Moebius maps. -/
theorem normSq_mobius_sub (z : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    Complex.normSq (z + (s * (√3 / 3) : ℝ) * Complex.I) -
        Complex.normSq (1 - (s * (√3 / 3) : ℝ) * Complex.I * z) =
      2 / 3 * (Complex.normSq z - 1) := by
  simp [Complex.normSq_apply]
  linear_combination (1 - z.re ^ 2 - z.im ^ 2) * (s ^ 2 / 9) * Real.sq_sqrt
    (show (0 : ℝ) ≤ 3 by norm_num) + (1 - z.re ^ 2 - z.im ^ 2) / 3 * hs

/-- The Moebius maps keep the disc and its rim. -/
theorem norm_mobius_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mobius z‖ ≤ 1 ∧ ‖mobiusInv z‖ ≤ 1 ∧ (‖mobius z‖ = 1 ↔ ‖z‖ = 1) := by
  obtain ⟨h1, h2⟩ := mobius_den_ne hz
  have hn : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) hz
  have e1 := normSq_mobius_sub z 1 (one_pow 2)
  have e2 := normSq_mobius_sub z (-1) (by norm_num)
  simp only [one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
    sub_neg_eq_add] at e1 e2
  have p1 : 0 < Complex.normSq (1 - ((√3 / 3 : ℝ) : ℂ) * Complex.I * z) :=
    Complex.normSq_pos.2 h1
  have p2 : 0 < Complex.normSq (1 + ((√3 / 3 : ℝ) : ℂ) * Complex.I * z) :=
    Complex.normSq_pos.2 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, mobius, map_div₀, div_le_one p1]
    linarith
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, mobiusInv, map_div₀, div_le_one p2]
    linarith
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, Complex.sq_norm,
      mobius, map_div₀, div_eq_one_iff_eq p1.ne']
    constructor <;> intro h <;> linarith

/-- The two Moebius maps are inverse. -/
theorem mobius_mobiusInv {w : ℂ} (hw : ‖w‖ ≤ 1) :
    mobius (mobiusInv w) = w ∧ mobiusInv (mobius w) = w := by
  obtain ⟨h1, h2⟩ := mobius_den_ne hw
  obtain ⟨hm, hi, -⟩ := norm_mobius_le hw
  obtain ⟨h3, -⟩ := mobius_den_ne hi
  obtain ⟨-, h4⟩ := mobius_den_ne hm
  constructor
  · rw [mobius, div_eq_iff h3]
    have e : (1 + ((√3 / 3 : ℝ) : ℂ) * Complex.I * w) * mobiusInv w =
        w - ((√3 / 3 : ℝ) : ℂ) * Complex.I := mul_div_cancel₀ _ h2
    linear_combination e
  · rw [mobiusInv, div_eq_iff h4]
    have e : (1 - ((√3 / 3 : ℝ) : ℂ) * Complex.I * w) * mobius w =
        w + ((√3 / 3 : ℝ) : ℂ) * Complex.I := mul_div_cancel₀ _ h1
    linear_combination e

/-- On the circle the sign of the third power of the image. -/
theorem mobius_cube_im {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ e : ℝ, 0 < e ∧
      (mobius z ^ 3).im = e * (-z.im * (2 * z.im + √3) * (7 * z.im + 4 * √3)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have hw : ‖mobius z‖ = 1 := ((norm_mobius_le hz.le).2.2).2 hz
  have hw2 : (mobius z).re ^ 2 + (mobius z).im ^ 2 = 1 := by
    have := Complex.sq_norm (mobius z)
    rw [hw, Complex.normSq_apply] at this
    linarith
  have hden : 0 < 2 + √3 * z.im := by
    nlinarith [sq_nonneg (2 * z.im + √3), Real.sqrt_nonneg 3, sq_nonneg z.re]
  have him : (mobius z).im = (2 * z.im + √3) / (2 + √3 * z.im) := by
    have hns : Complex.normSq (1 - ((√3 / 3 : ℝ) : ℂ) * Complex.I * z) =
        2 / 3 * (2 + √3 * z.im) := by
      simp [Complex.normSq_apply]
      linear_combination (z.re ^ 2 + z.im ^ 2) / 9 * h3 + hz2 / 3
    rw [mobius, Complex.div_im, hns, ← sub_div, div_eq_div_iff (by positivity) hden.ne']
    simp
    linear_combination (2 + √3 * z.im) * √3 / 3 * hz2 + (2 + √3 * z.im) * z.im / 9 * h3
  refine ⟨1 / (2 + √3 * z.im) ^ 3, by positivity, ?_⟩
  have hcube : (mobius z ^ 3).im = (mobius z).im * (3 - 4 * (mobius z).im ^ 2) := by
    simp [pow_succ, Complex.mul_im, Complex.mul_re]
    linear_combination 3 * (mobius z).im * hw2
  rw [hcube, him]
  generalize hd : 2 + √3 * z.im = d at hden ⊢
  field_simp
  subst hd
  linear_combination (2 * z.im + √3) * (3 * z.im ^ 2 - 4) * h3

/-- The height of the image of a vertical segment. -/
theorem hexTop_regrade {x : ℝ} (hx : |x| ≤ 1) :
    hexTop (regrade x) ^ 2 = 1 - regrade x ^ 2 ∧ (hexTop (regrade x) = 0 ↔ |x| = 1) := by
  have hX : |regrade x| ≤ 1 := abs_regrade_le_iff.1.2 hx
  have hT2 : hexTop (regrade x) ^ 2 = 1 - regrade x ^ 2 := by
    rw [hexTop, Real.sq_sqrt]
    nlinarith [sq_abs (regrade x), abs_nonneg (regrade x)]
  refine ⟨hT2, ?_⟩
  rw [← abs_regrade_le_iff.2.1, ← pow_eq_zero_iff two_ne_zero, hT2, sub_eq_zero, eq_comm,
    ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]

/-- The boundary of the disc comes from the two graphs. -/
theorem norm_toDisc_eq_one_iff {x y : ℝ} (hp : (x, y) ∈ hexagon) :
    ‖toDisc (x, y)‖ = 1 ↔ y = hexBottom x ∨ y = hexTop x := by
  obtain ⟨hx, hb, ht⟩ := mem_hexagon_iff.1 hp
  simp only at hx hb ht
  obtain ⟨hT2, hTt⟩ := hexTop_regrade hx
  have hfrac := toDisc_frac_mem hp
  set T := hexTop (regrade x) with hTdef
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [toDisc, ← hTdef]
  simp only at hfrac
  rcases hx.lt_or_eq with h | h
  · have hd := sub_pos.2 (hexBottom_lt_top h)
    have hTne : T ≠ 0 := fun e => h.ne (hTt.1 e)
    constructor
    · intro e
      have e' : T ^ 2 * (((y - hexBottom x) / (hexTop x - hexBottom x)) *
          ((y - hexBottom x) / (hexTop x - hexBottom x) - 1)) = 0 := by
        linear_combination e / 4 - hT2 / 4
      rcases mul_eq_zero.1 e' with e'' | e''
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 e'') hTne
      rcases mul_eq_zero.1 e'' with e3 | e3
      · exact Or.inl (by rw [div_eq_zero_iff] at e3; cases e3 <;> linarith)
      · exact Or.inr (by rw [sub_eq_zero, div_eq_one_iff_eq hd.ne'] at e3; linarith)
    · rintro (rfl | rfl)
      · simp only [sub_self, zero_div]
        linear_combination hT2
      · rw [div_self hd.ne']
        linear_combination hT2
  · have hT : T = 0 := hTt.2 h
    rw [hT] at hT2 ⊢
    have ht' : hexTop x = 0 := by rw [hexTop, ← sq_abs, h]; simp
    refine ⟨fun _ => Or.inr (le_antisymm ht (by linarith [hexBottom_nonneg x])), fun _ => ?_⟩
    linear_combination hT2

/-- On the upper graph the third power of the coordinate is not in the upper half plane. -/
theorem hexCoord_top {x y : ℝ} (hp : (x, y) ∈ hexagon) (hy : y = hexTop x) :
    (mobius (toDisc (x, y)) ^ 3).im ≤ 0 ∧
      (|x| ≠ 1 → (mobius (toDisc (x, y)) ^ 3).im < 0) := by
  have hx : |x| ≤ 1 := (mem_hexagon_iff.1 hp).1
  obtain ⟨-, hTt⟩ := hexTop_regrade hx
  have hT0 : 0 ≤ hexTop (regrade x) := hexTop_nonneg _
  have hbd := norm_toDisc_eq_one_iff hp
  set T := hexTop (regrade x) with hTdef
  obtain ⟨e, he, heq⟩ := mobius_cube_im (hbd.2 (Or.inr hy))
  have hz : (toDisc (x, y)).im = T := by
    rcases hx.lt_or_eq with h | h
    · simp only [toDisc, hy, ← hTdef, div_self (sub_pos.2 (hexBottom_lt_top h)).ne']
      ring
    · simp only [toDisc, ← hTdef, hTt.2 h, mul_zero]
  rw [heq, hz]
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ e * (T * (2 * T + √3) * (7 * T + 4 * √3)) := by positivity
    linarith
  · have hTp : 0 < T := lt_of_le_of_ne hT0 fun e' => h (hTt.1 e'.symm)
    have : 0 < e * (T * (2 * T + √3) * (7 * T + 4 * √3)) := by positivity
    linarith

/-- On the lower graph its sign tells the two kinds of edges apart. -/
theorem hexCoord_bottom {x y : ℝ} (hp : (x, y) ∈ hexagon) (hy : y = hexBottom x) :
    ((mobius (toDisc (x, y)) ^ 3).im ≤ 0 ↔ (|x| = 1 ∨ 1 / 3 ≤ |x| ∧ |x| ≤ 2 / 3)) ∧
      (0 ≤ (mobius (toDisc (x, y)) ^ 3).im ↔ (|x| ≤ 1 / 3 ∨ 2 / 3 ≤ |x|)) := by
  have hx : |x| ≤ 1 := (mem_hexagon_iff.1 hp).1
  obtain ⟨hT2, hTt⟩ := hexTop_regrade hx
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hT0 : 0 ≤ hexTop (regrade x) := hexTop_nonneg _
  have hbd := norm_toDisc_eq_one_iff hp
  set T := hexTop (regrade x) with hTdef
  obtain ⟨e, he, heq⟩ := mobius_cube_im (hbd.2 (Or.inl hy))
  have hz : (toDisc (x, y)).im = -T := by simp [toDisc, hy, ← hTdef]
  rw [heq, hz]
  set A := |regrade x| with hA
  have hA2 : regrade x ^ 2 = A ^ 2 := (sq_abs _).symm
  have hA0 : 0 ≤ A := abs_nonneg _
  obtain ⟨-, hr1, hr2, hr3⟩ := abs_regrade_le_iff (x := x)
  rw [← hA] at hr1 hr2 hr3
  -- the two factors as differences of squares
  have f2 : (√3 - 2 * T) * (√3 + 2 * T) = (2 * A - 1) * (2 * A + 1) := by
    linear_combination h3 - 4 * hT2 + 4 * hA2
  have f3 : (4 * √3 - 7 * T) * (4 * √3 + 7 * T) = (7 * A - 1) * (7 * A + 1) := by
    linear_combination 16 * h3 - 49 * hT2 + 49 * hA2
  have p2 : 0 < √3 + 2 * T := by
    have : 0 < √3 := by positivity
    linarith
  have p3 : 0 < 4 * √3 + 7 * T := by
    have : 0 < √3 := by positivity
    linarith
  have key : e * (-(-T) * (2 * -T + √3) * (7 * -T + 4 * √3)) =
      e * (2 * A + 1) * (7 * A + 1) / ((√3 + 2 * T) * (4 * √3 + 7 * T)) *
        (T * ((2 * A - 1) * (7 * A - 1))) := by
    field_simp
    linear_combination T * (4 * √3 - 7 * T) * (4 * √3 + 7 * T) * f2 +
      T * (2 * A - 1) * (2 * A + 1) * f3
  have hpos : 0 < e * (2 * A + 1) * (7 * A + 1) / ((√3 + 2 * T) * (4 * √3 + 7 * T)) := by
    positivity
  have hle : ∀ {a b : ℝ}, 0 < a → (a * b ≤ 0 ↔ b ≤ 0) := fun ha =>
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [key, hle hpos, mul_nonneg_iff_of_pos_left hpos]
  constructor
  · rcases eq_or_lt_of_le hT0 with hT' | hT'
    · exact iff_of_true (by rw [← hT', zero_mul]) (Or.inl (hTt.1 hT'.symm))
    · have hne : |x| ≠ 1 := fun h => hT'.ne' (hTt.2 h)
      rw [hle hT']
      constructor
      · intro h
        refine Or.inr ⟨hr3.1 (le_of_not_gt fun hlt => ?_), hr2.1 (le_of_not_gt fun hlt => ?_)⟩
        · linarith [mul_pos_of_neg_of_neg (show 2 * A - 1 < 0 by linarith)
            (show 7 * A - 1 < 0 by linarith)]
        · linarith [mul_pos (show 0 < 2 * A - 1 by linarith) (show 0 < 7 * A - 1 by linarith)]
      · rintro (h | ⟨h, h'⟩)
        · exact absurd h hne
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hr2.2 h']) (by linarith [hr3.2 h])
  · rcases eq_or_lt_of_le hT0 with hT' | hT'
    · refine iff_of_true (by rw [← hT', zero_mul]) (Or.inr ?_)
      rw [hTt.1 hT'.symm]
      norm_num
    · rw [mul_nonneg_iff_of_pos_left hT']
      constructor
      · intro h
        by_contra! hc
        have a1 : 1 / 7 < A := by
          rw [hA, abs_regrade, ← regrade_values.1]
          exact regrade_strictMono hc.1
        have a2 : A < 1 / 2 := by
          rw [hA, abs_regrade, ← regrade_values.2.1]
          exact regrade_strictMono hc.2
        linarith [mul_neg_of_neg_of_pos (show 2 * A - 1 < 0 by linarith)
          (show 0 < 7 * A - 1 by linarith)]
      · rintro (h | h)
        · have : A ≤ 1 / 7 := by
            rw [hA, abs_regrade, ← regrade_values.1]
            exact regrade_strictMono.monotone h
          nlinarith
        · have : 1 / 2 ≤ A := by
            rw [hA, abs_regrade, ← regrade_values.2.1]
            exact regrade_strictMono.monotone h
          nlinarith

/-- The rim of the hexagon. -/
theorem profile_eq_zero_iff_graph {x y : ℝ} (hp : (x, y) ∈ hexagon) :
    profile 2 x y = 0 ↔ y = hexTop x ∨ y = hexBottom x ∧ 1 / 3 ≤ |x| ∧ |x| ≤ 2 / 3 := by
  obtain ⟨hx, hb, -⟩ := mem_hexagon_iff.1 hp
  simp only at hx hb
  have hy0 : 0 ≤ y := (hexBottom_nonneg x).trans hb
  rw [profile_two_eq, mul_eq_zero, mul_eq_zero]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have ha : ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 = 0 ∨ (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 = 0) ↔
      (|x| - 1 / 2) ^ 2 + y ^ 2 = 1 / 36 := by
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · refine ⟨fun e => ?_, fun e => Or.inr (by linarith)⟩
      rcases e with e | e <;> nlinarith
    · refine ⟨fun e => ?_, fun e => Or.inl (by linarith)⟩
      rcases e with e | e <;> nlinarith
  rw [ha]
  constructor
  · rintro (e | e)
    · exact Or.inl (by rw [hexTop, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy0])
    · have h36 : (|x| - 1 / 2) ^ 2 ≤ 1 / 36 := by nlinarith
      refine Or.inr ⟨?_, by nlinarith, by nlinarith⟩
      rw [hexBottom, max_eq_right (by linarith),
        show 1 / 36 - (|x| - 1 / 2) ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy0]
  · rintro (e | ⟨e, h1, h2⟩)
    · left
      rw [e, hexTop, Real.sq_sqrt (by linarith)]
      ring
    · right
      rw [e, hexBottom, max_eq_right (by nlinarith), Real.sq_sqrt (by nlinarith)]
      ring

/-- The coordinate of the hexagon in the disc. -/
def hexCoord (p : ℝ × ℝ) : ℂ :=
  mobius (toDisc p)

/-- The coordinate is in the disc. -/
theorem hexCoord_mem {p : ℝ × ℝ} (hp : p ∈ hexagon) : hexCoord p ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_mobius_le (norm_toDisc_le hp)).1

/-- In the coordinate the rim and the axis are the two kinds of arcs of the circle. -/
theorem hexCoord_edges {p : ℝ × ℝ} (hp : p ∈ hexagon) :
    (profile 2 p.1 p.2 = 0 ↔ ‖hexCoord p‖ = 1 ∧ (hexCoord p ^ 3).im ≤ 0) ∧
      (p.2 = 0 ↔ ‖hexCoord p‖ = 1 ∧ 0 ≤ (hexCoord p ^ 3).im) := by
  obtain ⟨hx, hb, ht⟩ := mem_hexagon_iff.1 hp
  obtain ⟨x, y⟩ := p
  simp only at hx hb ht ⊢
  have hnorm : ‖hexCoord (x, y)‖ = 1 ↔ y = hexBottom x ∨ y = hexTop x :=
    ((norm_mobius_le (norm_toDisc_le hp)).2.2).trans (norm_toDisc_eq_one_iff hp)
  have hsign1 := hexCoord_top hp
  have hsign2 := hexCoord_bottom hp
  have hprof := profile_eq_zero_iff_graph hp
  have hbb : hexBottom x = 0 ↔ |x| ≤ 1 / 3 ∨ 2 / 3 ≤ |x| := by
    rw [hexBottom_eq_zero_iff]
    constructor
    · intro h
      by_contra! hc
      nlinarith
    · rintro (h | h) <;> nlinarith
  have htop1 : |x| = 1 → hexTop x = 0 ∧ hexBottom x = 0 := fun h =>
    ⟨by rw [hexTop, ← sq_abs, h]; simp, hexBottom_of_abs_eq_one h⟩
  have hy_zero : y = 0 ↔ y = hexBottom x ∧ (|x| ≤ 1 / 3 ∨ 2 / 3 ≤ |x|) := by
    constructor
    · intro e
      have h0 : hexBottom x = 0 := le_antisymm (e ▸ hb) (hexBottom_nonneg x)
      exact ⟨e.trans h0.symm, hbb.1 h0⟩
    · rintro ⟨e, h⟩
      exact e.trans (hbb.2 h)
  refine ⟨?_, ?_⟩
  · rw [hprof, hnorm]
    constructor
    · rintro (e | ⟨e, h⟩)
      · exact ⟨Or.inr e, (hsign1 e).1⟩
      · exact ⟨Or.inl e, (hsign2 e).1.2 (Or.inr h)⟩
    · rintro ⟨e | e, h⟩
      · rcases (hsign2 e).1.1 h with h' | h'
        · exact Or.inl (by rw [e, (htop1 h').1, (htop1 h').2])
        · exact Or.inr ⟨e, h'⟩
      · exact Or.inl e
  · rw [hy_zero, hnorm]
    constructor
    · rintro ⟨e, h⟩
      exact ⟨Or.inl e, (hsign2 e).2.2 h⟩
    · rintro ⟨e | e, h⟩
      · exact ⟨e, (hsign2 e).2.1 h⟩
      · by_cases h1 : |x| = 1
        · exact ⟨by rw [e, (htop1 h1).1, (htop1 h1).2], Or.inr (by rw [h1]; norm_num)⟩
        · exact absurd h ((hsign1 e).2 h1).not_ge

/-- A sixth of a turn. -/
def sixth : ℂ :=
  ⟨1 / 2, √3 / 2⟩

/-- A sixth of a turn is a unit with cube minus one. -/
theorem sixth_facts : ‖sixth‖ = 1 ∧ sixth ^ 3 = -1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [sixth]
    linarith
  · apply Complex.ext <;> simp [sixth, pow_succ, Complex.mul_re, Complex.mul_im]
    · linear_combination (-3 / 8 : ℝ) * h3
    · linear_combination (-(√3) / 8) * h3

/-- The hexagon is compact. -/
theorem isCompact_hexagon : IsCompact hexagon := by
  refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ fun p hp => ?_
  · unfold hexagon profile
    exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
        (g := fun q : ℝ × ℝ => (1 - q.1 ^ 2 - q.2 ^ 2) * ∏ i : Fin 2, hole 2 i q.1 q.2)
        continuous_const (by unfold hole; fun_prop))
  · obtain ⟨hy, h⟩ := hp
    have := (profile_two_nonneg_iff.1 h).1
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)), hy, by nlinarith⟩

/-- **The flip of the hexagon** exchanges rim and axis. -/
theorem exists_hexFlip :
    ∃ h : hexagon ≃ₜ hexagon, ∀ p : hexagon,
      (profile 2 (h p : ℝ × ℝ).1 (h p : ℝ × ℝ).2 = 0 ↔ (p : ℝ × ℝ).2 = 0) ∧
      ((h p : ℝ × ℝ).2 = 0 ↔ profile 2 (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 = 0) := by
  have : CompactSpace hexagon := isCompact_iff_compactSpace.1 isCompact_hexagon
  let F : hexagon → closedBall (0 : ℂ) 1 := fun p => ⟨hexCoord p, hexCoord_mem p.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have hm : ContinuousOn mobius (closedBall (0 : ℂ) 1) := fun z hz =>
      (ContinuousAt.div (continuousAt_id.add continuousAt_const)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (mobius_den_ne (mem_closedBall_zero_iff.1 hz)).1).continuousWithinAt
    exact hm.comp_continuous continuousOn_toDisc.domRestrict
      fun p => mem_closedBall_zero_iff.2 (norm_toDisc_le p.2)
  have hinj : Function.Injective F := fun p q e => by
    refine Subtype.ext (injOn_toDisc p.2 q.2 ?_)
    have e' : hexCoord p = hexCoord q := congrArg Subtype.val e
    rw [← (mobius_mobiusInv (norm_toDisc_le p.2)).2, ← (mobius_mobiusInv (norm_toDisc_le q.2)).2]
    exact congrArg mobiusInv e'
  have hsurj : Function.Surjective F := fun w => by
    have hw := mem_closedBall_zero_iff.1 w.2
    obtain ⟨p, hp, e⟩ := surjOn_toDisc
      (mem_closedBall_zero_iff.2 (norm_mobius_le hw).2.1)
    exact ⟨⟨p, hp⟩, Subtype.ext (by
      show mobius (toDisc p) = w
      rw [e]; exact (mobius_mobiusInv hw).1)⟩
  let e : hexagon ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF
  have hs0 : sixth ≠ 0 := norm_ne_zero_iff.1 (by rw [sixth_facts.1]; norm_num)
  let r : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (Homeomorph.mulRight₀ sixth hs0).subtype fun z => by simp [sixth_facts.1]
  refine ⟨e.trans (r.trans e.symm), fun p => ?_⟩
  set q := e.trans (r.trans e.symm) p with hq
  have hqc : hexCoord q = hexCoord p * sixth := by
    have : e q = r (e p) := by simp [hq]
    exact congrArg Subtype.val this
  have hn : ‖hexCoord q‖ = ‖hexCoord p‖ := by rw [hqc, norm_mul, sixth_facts.1, mul_one]
  have hc : (hexCoord q ^ 3).im = -(hexCoord p ^ 3).im := by
    rw [hqc, mul_pow, sixth_facts.2, mul_neg_one, Complex.neg_im]
  obtain ⟨p1, p2⟩ := hexCoord_edges p.2
  obtain ⟨q1, q2⟩ := hexCoord_edges q.2
  constructor
  · rw [q1, p2, hn, hc, neg_nonpos]
  · rw [q2, p1, hn, hc, neg_nonneg]

end HandleCalculus.DiagramModels
