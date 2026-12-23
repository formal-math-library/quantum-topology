/-
Two strands with a tube in the two windows where the tube can be cut.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Tube
import Canon.Lemmas.FurtherNotions.AnnularCobordism.TubeWindow

/-!
# Cutting the tube

In the window at the positive reals the tube between two strands is a surface of revolution around
the vertical line, in that at the negative reals one around the line of the radius.  If the tube is
cut there, two sheets remain: the two strands, or an arc that ends them and one that begins them
again.

## Main definitions

* `FurtherNotions.AnnularCobordism.sheetSq`: the squared radius of the surface of revolution.

## Main results

* `FurtherNotions.AnnularCobordism.mem_levelWindow`, `FurtherNotions.AnnularCobordism.mem_radiusWindow`: the
  surfaces in the windows.
* `FurtherNotions.AnnularCobordism.sdiff_levelWindow`, `FurtherNotions.AnnularCobordism.sdiff_radiusWindow`:
  outside the windows nothing changes.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The squared radius in the windows, squeezed to the interval from `0` to `1`, of the tube for
`x = 0` and of the two sheets into which it is cut for `x = 1`. -/
def flatSq (x s : ℝ) : ℝ := 4 * thin s ^ 2 + 1 / 2 - 4 * x * hill (thin s / 2)

/-- The squared radius in the windows. -/
def sheetSq (x s : ℝ) : ℝ := flatSq x s / (1 - flatSq x s)

/-- The squeezed squared radius is less than `1`. -/
theorem flatSq_lt {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : flatSq x s < 1 := by
  have h1 := mul_nonneg hx (hill_nonneg (thin s / 2))
  have h2 := abs_thin_lt s
  have h3 : thin s ^ 2 < 1 / 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (thin s)]
  rw [flatSq]
  linarith

/-- A point has the squared radius `sheetSq x s` exactly if its squeezed squared radius is
`flatSq x s`. -/
theorem norm_sq_eq_sheetSq {x : ℝ} (hx : 0 ≤ x) (s : ℝ) (y : ℂ) :
    ‖y‖ ^ 2 = sheetSq x s ↔ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) = flatSq x s := by
  have h1 : 0 < 1 - flatSq x s := sub_pos.2 (flatSq_lt hx s)
  have h2 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [sheetSq, eq_div_iff h1.ne', div_eq_iff h2.ne']
  constructor <;> intro h <;> linarith

/-- The cosine of the angle of a positive multiple of `twist y` is the real part of `twist y`. -/
theorem re_div_norm_smul {r : ℝ} (hr : 0 < r) (y : ℂ) :
    (r • twist y).re / ‖r • twist y‖ = (twist y).re := by
  rw [norm_smul, norm_twist, mul_one, Real.norm_of_nonneg hr.le, Complex.smul_re, smul_eq_mul,
    mul_div_cancel_left₀ _ hr.ne']

/-- In the window at the positive reals the distance from the middle of the strands is a quarter of
the squeezed first coordinate. -/
theorem offset_levelWindow (a : ℕ) (q : ℂ × ℝ) : offset a (levelWindow a q) = side q.1 / 4 := by
  have hr : 0 < a + 3 / 2 + side q.1 / 4 := radius_pos a (by
    have := abs_side_lt q.1
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  rw [offset, levelWindow, norm_smul, norm_twist, mul_one, Real.norm_of_nonneg hr.le]
  ring

/-- In the window at the negative reals the distance from the middle of the strands is half of the
squeezed third coordinate. -/
theorem offset_radiusWindow (a : ℕ) (q : ℂ × ℝ) : offset a (radiusWindow a q) = thin q.2 / 2 := by
  have hr : 0 < a + 3 / 2 + thin q.2 / 2 := radius_pos a (by
    have := abs_thin_lt q.2
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  rw [offset, radiusWindow, norm_neg, norm_smul, norm_twist, mul_one, Real.norm_of_nonneg hr.le]
  ring

/-- In the window at the positive reals the tube is the surface of revolution with the squared
radius `sheetSq e`. -/
theorem mem_levelWindow {a b : ℕ} {e : ℝ} (h : IsTube 0 1 e (1 / 8)) (q : ℂ × ℝ) :
    levelWindow a q ∈ (tube a b h).carrier ↔ ‖q.1‖ ^ 2 = sheetSq e q.2 := by
  have h1 := abs_side_lt q.1
  have h2 := abs_thin_lt q.2
  have hr : 0 < a + 3 / 2 + side q.1 / 4 := radius_pos a (by
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  have h3 : (levelWindow a q).2 - 1 / 2 = thin q.2 / 2 := by
    show 1 / 2 + thin q.2 / 2 - 1 / 2 = _
    ring
  have h4 : plateau (thin q.2 / 2) = 1 := plateau_of_le (by
    rw [← sq_abs, abs_div, Nat.abs_ofNat]
    nlinarith [abs_nonneg (thin q.2)])
  have h5 : (levelWindow a q).1.re / ‖(levelWindow a q).1‖ = (twist q.1).re :=
    re_div_norm_smul hr q.1
  have h6 := side_sq q.1
  have h7 : 0 < 1 + ‖q.1‖ ^ 2 := by positivity
  rw [mem_tube (by rw [offset_levelWindow, abs_div, Nat.abs_ofNat]; linarith),
    norm_sq_eq_sheetSq h.e_mem.1, tubeFn, h3, h4, h5, offset_levelWindow, twist_re, div_pow, h6,
    flatSq]
  have h8 : ‖q.1‖ ^ 2 / (1 + ‖q.1‖ ^ 2) = q.1.re ^ 2 / (1 + ‖q.1‖ ^ 2) +
      q.1.im ^ 2 / (1 + ‖q.1‖ ^ 2) := by
    rw [← add_div, ← norm_sq_eq]
  rw [h8, mul_div_assoc 2]
  constructor <;> intro h <;> linarith

/-- In the window at the negative reals the tube is the surface of revolution with the squared
radius `sheetSq c`. -/
theorem mem_radiusWindow {a b : ℕ} {c : ℝ} (h : IsTube c 1 0 (1 / 8)) (q : ℂ × ℝ) :
    radiusWindow a q ∈ (tube a b h).carrier ↔ ‖q.1‖ ^ 2 = sheetSq c q.2 := by
  have h1 := abs_side_lt q.1
  have h2 := abs_thin_lt q.2
  have hr : 0 < a + 3 / 2 + thin q.2 / 2 := radius_pos a (by
    rw [abs_div, Nat.abs_ofNat]
    linarith)
  have h3 : (radiusWindow a q).2 - 1 / 2 = side q.1 / 4 := by
    show 1 / 2 + side q.1 / 4 - 1 / 2 = _
    ring
  have h4 : plateau (side q.1 / 4) = 1 := plateau_of_le (by
    rw [← sq_abs, abs_div, Nat.abs_ofNat]
    nlinarith [abs_nonneg (side q.1)])
  have h5 : (radiusWindow a q).1.re / ‖(radiusWindow a q).1‖ = -(twist q.1).re := by
    rw [radiusWindow, norm_neg, Complex.neg_re, neg_div, re_div_norm_smul hr]
  have h6 := side_sq q.1
  rw [mem_tube (by rw [offset_radiusWindow, abs_div, Nat.abs_ofNat]; linarith),
    norm_sq_eq_sheetSq h.c_mem.1, tubeFn, h3, h4, h5, offset_radiusWindow, twist_re, div_pow,
    div_pow, h6, flatSq]
  have h8 : ‖q.1‖ ^ 2 / (1 + ‖q.1‖ ^ 2) = q.1.re ^ 2 / (1 + ‖q.1‖ ^ 2) +
      q.1.im ^ 2 / (1 + ‖q.1‖ ^ 2) := by
    rw [← add_div, ← norm_sq_eq]
  rw [h8, mul_div_assoc 2]
  constructor <;> intro h <;> linarith

/-- Where the hill is not zero, the square is less than `1 / 49`. -/
theorem sq_lt_of_hill_ne_zero {x : ℝ} (h : hill x ≠ 0) : x ^ 2 < 1 / 49 := by
  by_contra! h1
  exact h (hill_of_ge h1)

/-- A complex number other than zero is its norm times its direction. -/
theorem norm_smul_div_norm {z : ℂ} (hz : z ≠ 0) : ‖z‖ • ((z / ‖z‖ : ℂ)) = z := by
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

/-- The direction of a complex number other than zero has norm `1`. -/
theorem norm_div_norm {z : ℂ} (hz : z ≠ 0) : ‖z / ‖z‖‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

/-- The window at the positive reals contains the points of the tube at whose level the hill is not
zero. -/
theorem mem_range_levelWindow {a : ℕ} {e : ℝ} (h : IsTube 0 1 e (1 / 8)) {q : ℂ × ℝ}
    (hq : q.1 ≠ 0) (h0 : tubeFn a 0 1 e (1 / 8) q = 0) (hh : hill (q.2 - 1 / 2) ≠ 0) :
    q ∈ range (levelWindow a) := by
  have h1 := sq_lt_of_hill_ne_zero hh
  have h2 := mul_nonneg h.e_mem.1 (hill_nonneg (q.2 - 1 / 2))
  rw [tubeFn, plateau_of_le (by linarith)] at h0
  obtain ⟨y, hy, hy'⟩ := exists_side_twist (X := 4 * offset a q) (norm_div_norm hq) (by
    rw [Complex.div_ofReal_re]
    linarith)
  have h3 : thin (unthin (2 * (q.2 - 1 / 2))) = 2 * (q.2 - 1 / 2) := thin_unthin (by linarith)
  refine ⟨(y, unthin (2 * (q.2 - 1 / 2))), Prod.ext ?_ ?_⟩
  · show (a + 3 / 2 + side y / 4) • twist y = q.1
    rw [hy, hy', offset]
    convert norm_smul_div_norm hq using 2
    ring
  · show 1 / 2 + thin _ / 2 = q.2
    rw [h3]
    ring

/-- The window at the negative reals contains the points of the tube at whose radius the hill is not
zero. -/
theorem mem_range_radiusWindow {a : ℕ} {c : ℝ} (h : IsTube c 1 0 (1 / 8)) {q : ℂ × ℝ}
    (hq : q.1 ≠ 0) (h0 : tubeFn a c 1 0 (1 / 8) q = 0) (hh : hill (offset a q) ≠ 0) :
    q ∈ range (radiusWindow a) := by
  have h1 := sq_lt_of_hill_ne_zero hh
  have h2 := mul_nonneg h.c_mem.1 (hill_nonneg (offset a q))
  have h3 : (q.2 - 1 / 2) ^ 2 < 9 / 64 := by
    by_contra! h3
    rw [tubeFn, plateau_of_ge h3] at h0
    linarith
  have h4 := mul_le_mul_of_nonneg_right (plateau_le (q.2 - 1 / 2)) (h.factor_pos h3).le
  rw [tubeFn] at h0
  obtain ⟨y, hy, hy'⟩ := exists_side_twist (X := 4 * (q.2 - 1 / 2)) (u := -(q.1 / ‖q.1‖))
    (by rw [norm_neg, norm_div_norm hq]) (by
      rw [Complex.neg_re, Complex.div_ofReal_re]
      linarith)
  have h5 : thin (unthin (2 * offset a q)) = 2 * offset a q := thin_unthin (by linarith)
  refine ⟨(y, unthin (2 * offset a q)), Prod.ext ?_ ?_⟩
  · show -((a + 3 / 2 + thin _ / 2) • twist y) = q.1
    rw [h5, hy', smul_neg, neg_neg, offset]
    convert norm_smul_div_norm hq using 2
    ring
  · show 1 / 2 + side y / 4 = q.2
    rw [hy]
    ring

/-- Outside the window at the positive reals the tube and the two arcs agree. -/
theorem sdiff_levelWindow {a b : ℕ} {e e' : ℝ} (h : IsTube 0 1 e (1 / 8))
    (h' : IsTube 0 1 e' (1 / 8)) : (tube a b h).carrier \ range (levelWindow a) ⊆
      (tube a b h').carrier \ range (levelWindow a) := by
  rintro q ⟨hq, hr⟩
  refine ⟨?_, hr⟩
  rcases lt_or_ge |offset a q| 1 with h1 | h1
  · rw [mem_tube h1] at hq ⊢
    have h2 : hill (q.2 - 1 / 2) = 0 := by
      by_contra h2
      exact hr (mem_range_levelWindow h (fst_ne_zero_of_offset h1) hq h2)
    rw [tubeFn, h2, mul_zero] at hq ⊢
    exact hq
  · rw [mem_tube_of_ge h1] at hq ⊢
    exact hq

/-- Outside the window at the negative reals the tube and the two strands agree. -/
theorem sdiff_radiusWindow {a b : ℕ} {c c' : ℝ} (h : IsTube c 1 0 (1 / 8))
    (h' : IsTube c' 1 0 (1 / 8)) : (tube a b h).carrier \ range (radiusWindow a) ⊆
      (tube a b h').carrier \ range (radiusWindow a) := by
  rintro q ⟨hq, hr⟩
  refine ⟨?_, hr⟩
  rcases lt_or_ge |offset a q| 1 with h1 | h1
  · rw [mem_tube h1] at hq ⊢
    have h2 : hill (offset a q) = 0 := by
      by_contra h2
      exact hr (mem_range_radiusWindow h (fst_ne_zero_of_offset h1) hq h2)
    rw [tubeFn, h2, mul_zero] at hq ⊢
    exact hq
  · rw [mem_tube_of_ge h1] at hq ⊢
    exact hq

/-! ### The squared radius -/

/-- The squeezed squared radius is a smooth function of the third coordinate. -/
theorem contDiff_flatSq (x : ℝ) : ContDiff ℝ ∞ (flatSq x) :=
  ((contDiff_const.mul (contDiff_thin.pow 2)).add contDiff_const).sub
    (contDiff_const.mul (contDiff_hill.comp (contDiff_thin.div_const _)))

/-- The squared radius is a smooth function of the third coordinate. -/
theorem contDiff_sheetSq {x : ℝ} (hx : 0 ≤ x) : ContDiff ℝ ∞ (sheetSq x) :=
  (contDiff_flatSq x).div (contDiff_const.sub (contDiff_flatSq x)) fun s =>
    (sub_pos.2 (flatSq_lt hx s)).ne'

/-- The squared radius is positive exactly if the squeezed squared radius is. -/
theorem sheetSq_pos_iff {x : ℝ} (hx : 0 ≤ x) {s : ℝ} : 0 < sheetSq x s ↔ 0 < flatSq x s :=
  div_pos_iff_of_pos_right (sub_pos.2 (flatSq_lt hx s))

/-- The squared radius of the tube is positive. -/
theorem sheetSq_zero_pos (s : ℝ) : 0 < sheetSq 0 s := by
  rw [sheetSq_pos_iff le_rfl, flatSq]
  have := sq_nonneg (thin s)
  linarith

/-- From `2` on, in absolute value, the two sheets agree with the tube. -/
theorem sheetSq_eq_of_ge {x s : ℝ} (hs : 2 ≤ |s|) : sheetSq x s = sheetSq 0 s := by
  have h1 : hill (thin s / 2) = 0 := by
    refine hill_of_ge ?_
    have h2 : 4 ≤ s ^ 2 := by
      rw [← sq_abs]
      nlinarith
    rw [div_pow, thin_sq, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  simp only [sheetSq, flatSq, h1, mul_zero]

/-- The tube and the sheets are symmetric about the height `0`. -/
theorem sheetSq_neg (x s : ℝ) : sheetSq x (-s) = sheetSq x s := by
  have h1 : thin (-s) = -thin s := by simp [thin, neg_div]
  have h2 : ∀ r, hill (-r) = hill r := fun r => by simp [hill]
  simp only [sheetSq, flatSq, h1, even_two.neg_pow, neg_div, h2]

/-- On the upper side the squared radius of the sheets has a positive derivative. -/
theorem deriv_sheetSq_pos {s : ℝ} (hs : 0 < s) : 0 < deriv (sheetSq 1) s := by
  have h0 : 0 < 1 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => thin s ^ 2) (2 * s / (9 * (1 + s ^ 2) ^ 2)) s := by
    have h2 := ((hasDerivAt_pow 2 s).fun_div (((hasDerivAt_pow 2 s).const_add 1).const_mul 9)
      (by positivity))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall thin_sq)).congr_deriv ?_
    field_simp
    ring
  have h2 : flatSq 1 = fun s => 4 * thin s ^ 2 - 1 / 2 +
      Real.smoothTransition (49 / 4 * thin s ^ 2) := by
    ext s
    rw [flatSq, hill, show 49 * (thin s / 2) ^ 2 = 49 / 4 * thin s ^ 2 by ring]
    ring
  have h3 := Real.smoothTransition.monotone.deriv_nonneg (x := 49 / 4 * thin s ^ 2)
  have h4 : HasDerivAt (flatSq 1) (4 * (2 * s / (9 * (1 + s ^ 2) ^ 2)) +
      deriv Real.smoothTransition (49 / 4 * thin s ^ 2) *
        (49 / 4 * (2 * s / (9 * (1 + s ^ 2) ^ 2)))) s := by
    rw [h2]
    exact ((h1.const_mul 4).sub_const (1 / 2)).fun_add
      ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp s
        (h1.const_mul (49 / 4)))
  have h5 : 0 < 1 - flatSq 1 s := sub_pos.2 (flatSq_lt zero_le_one s)
  have h6 : 0 < 4 * (2 * s / (9 * (1 + s ^ 2) ^ 2)) + deriv Real.smoothTransition
      (49 / 4 * thin s ^ 2) * (49 / 4 * (2 * s / (9 * (1 + s ^ 2) ^ 2))) := by positivity
  have h7 : deriv (sheetSq 1) s = _ := (h4.fun_div (h4.const_sub 1) h5.ne').deriv
  rw [h7]
  refine div_pos (h6.trans_eq ?_) (by positivity)
  ring

/-- The two sheets of the cut tube. -/
theorem exists_sheetSq_zero : ∃ b : ℝ, 0 < b ∧ (∀ s, |s| < b → sheetSq 1 s < 0) ∧
    (∀ s, b < |s| → 0 < sheetSq 1 s) ∧ 0 < deriv (sheetSq 1) b ∧ deriv (sheetSq 1) (-b) < 0 := by
  have hc : Continuous (sheetSq 1) := (contDiff_sheetSq zero_le_one).continuous
  have hm : StrictMonoOn (sheetSq 1) (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hc.continuousOn fun s hs => deriv_sheetSq_pos (by rwa [interior_Ici] at hs)
  have h0 : sheetSq 1 0 < 0 := by
    have : flatSq 1 0 = -1 / 2 := by simp [flatSq, thin, hill_zero]; norm_num
    rw [sheetSq, this]
    norm_num
  have h2 : 0 < sheetSq 1 2 := by
    rw [sheetSq_eq_of_ge (by norm_num)]
    exact sheetSq_zero_pos 2
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc zero_le_two hc.continuousOn ⟨h0.le, h2.le⟩
  have hb' : 0 < b := hb.1.lt_of_ne fun h => by
    rw [← h] at hb0
    exact h0.ne hb0
  have habs : ∀ s, sheetSq 1 |s| = sheetSq 1 s := fun s => by
    rcases abs_choice s with h | h <;> rw [h]
    rw [sheetSq_neg]
  refine ⟨b, hb', fun s hs => ?_, fun s hs => ?_, deriv_sheetSq_pos hb', ?_⟩
  · rw [← habs, ← hb0]
    exact hm (abs_nonneg s) hb.1 hs
  · rw [← habs, ← hb0]
    exact hm hb.1 (abs_nonneg s) hs
  · have h3 := deriv_comp_neg (sheetSq 1) b
    rw [funext (sheetSq_neg 1)] at h3
    linarith [deriv_sheetSq_pos hb']

/-! ### Points on the sheets -/

/-- These parameters are admissible: the two strands joined by a tube. -/
theorem isTube_neck : IsTube 0 1 0 (1 / 8) := by
  constructor <;> norm_num

/-- These parameters are admissible: the two strands. -/
theorem isTube_strands : IsTube 1 1 0 (1 / 8) := by
  constructor <;> norm_num

/-- These parameters are admissible: an arc that ends the strands and one that begins them again. -/
theorem isTube_arcs : IsTube 0 1 1 (1 / 8) := by
  constructor <;> norm_num

/-- A point of the sheets on the half-plane in the middle of the windows. -/
theorem exists_sheet_point :
    ∃ y : ℂ, ‖y‖ ^ 2 = sheetSq 1 2 ∧ side y = -√(77 / 90) ∧ twist y = 1 := by
  have h1 : thin 2 ^ 2 = 4 / 45 := by
    rw [thin_sq]
    norm_num
  have h2 : sheetSq 1 2 = 77 / 13 := by
    rw [sheetSq_eq_of_ge (by norm_num), sheetSq, flatSq, h1]
    norm_num
  have h3 : ‖((-√(77 / 13) : ℝ) : ℂ)‖ ^ 2 = 77 / 13 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, even_two.neg_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨((-√(77 / 13) : ℝ) : ℂ), h3.trans h2.symm, ?_, Complex.ext ?_ ?_⟩
  · rw [side, h3, Complex.ofReal_re, neg_div, ← Real.sqrt_div (by norm_num)]
    norm_num
  · rw [twist_re, Complex.ofReal_im]
    simp
  · rw [twist_im, Complex.ofReal_im]
    simp

/-- Points of the two strands on the half-plane of the negative reals. -/
theorem mem_strands {a b : ℕ} {σ u : ℝ} (hσ : σ ^ 2 = 1) (hu : 77 / 1440 ≤ (u - 1 / 2) ^ 2) :
    (((-(a + 3 / 2 + σ * √(1 - plateau (u - 1 / 2) * (9 / 8 - 4 * (u - 1 / 2) ^ 2)) / 2) : ℝ) : ℂ),
      u) ∈ (tube a b isTube_strands).carrier := by
  set κ := 1 - plateau (u - 1 / 2) * (9 / 8 - 4 * (u - 1 / 2) ^ 2) with hκ
  have h1 : 4 / 45 ≤ κ := by
    have h2 := mul_le_mul_of_nonneg_left
      (show 9 / 8 - 4 * (u - 1 / 2) ^ 2 ≤ 41 / 45 by linarith) (plateau_nonneg (u - 1 / 2))
    have h3 := plateau_le (u - 1 / 2)
    linarith
  have h2 : κ ≤ 1 := by
    rcases lt_or_ge ((u - 1 / 2) ^ 2) (9 / 64) with h3 | h3
    · have := mul_nonneg (plateau_nonneg (u - 1 / 2))
        (show 0 ≤ 9 / 8 - 4 * (u - 1 / 2) ^ 2 by linarith)
      linarith
    · rw [hκ, plateau_of_ge h3]
      simp
  have h3 : (σ * √κ / 2) ^ 2 = κ / 4 := by
    rw [div_pow, mul_pow, hσ, Real.sq_sqrt (by linarith)]
    ring
  have h4 : |σ * √κ / 2| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have h5 : 0 < a + 3 / 2 + σ * √κ / 2 := radius_pos a (h4.trans_lt (by norm_num))
  have h6 : ‖((-(a + 3 / 2 + σ * √κ / 2) : ℝ) : ℂ)‖ = a + 3 / 2 + σ * √κ / 2 := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg h5.le]
  have h7 : offset a (((-(a + 3 / 2 + σ * √κ / 2) : ℝ) : ℂ), u) = σ * √κ / 2 := by
    rw [offset, h6]
    ring
  rw [mem_tube (by rw [h7]; linarith), tubeFn, h7, hill_of_ge (by linarith), h3, h6,
    Complex.ofReal_re, neg_div, div_self h5.ne']
  show 4 * (κ / 4) - 1 - 1 * 0 + 1 * plateau (u - 1 / 2) *
    (1 + 0 * hill (u - 1 / 2) - 1 / 8 * -1 - 4 * (u - 1 / 2) ^ 2) = 0
  rw [hκ]
  ring

/-- Points of the two arcs on the half-plane of the positive reals. -/
theorem mem_arcs {a b : ℕ} {u : ℝ} (hu : 1 / 49 ≤ (u - 1 / 2) ^ 2) :
    (((a + 3 / 2 - √(1 - plateau (u - 1 / 2) * (7 / 8 - 4 * (u - 1 / 2) ^ 2)) / 2 : ℝ) : ℂ),
      u) ∈ (tube a b isTube_arcs).carrier := by
  set κ := 1 - plateau (u - 1 / 2) * (7 / 8 - 4 * (u - 1 / 2) ^ 2) with hκ
  have h1 : 0 ≤ κ := by
    have h2 := mul_le_mul_of_nonneg_left
      (show 7 / 8 - 4 * (u - 1 / 2) ^ 2 ≤ 1 by nlinarith) (plateau_nonneg (u - 1 / 2))
    have h3 := plateau_le (u - 1 / 2)
    linarith
  have h2 : κ ≤ 1 := by
    rcases lt_or_ge ((u - 1 / 2) ^ 2) (9 / 64) with h3 | h3
    · have := mul_nonneg (plateau_nonneg (u - 1 / 2))
        (show 0 ≤ 7 / 8 - 4 * (u - 1 / 2) ^ 2 by linarith)
      linarith
    · rw [hκ, plateau_of_ge h3]
      simp
  have h3 : (-(√κ / 2)) ^ 2 = κ / 4 := by
    rw [even_two.neg_pow, div_pow, Real.sq_sqrt h1]
    ring
  have h4 : |-(√κ / 2)| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have h5 : 0 < a + 3 / 2 - √κ / 2 := radius_pos a (h4.trans_lt (by norm_num))
  have h6 : ‖((a + 3 / 2 - √κ / 2 : ℝ) : ℂ)‖ = a + 3 / 2 - √κ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h5.le]
  have h7 : offset a (((a + 3 / 2 - √κ / 2 : ℝ) : ℂ), u) = -(√κ / 2) := by
    rw [offset, h6]
    ring
  rw [mem_tube (by rw [h7]; linarith), tubeFn, h7, hill_of_ge hu, h3, h6, Complex.ofReal_re,
    div_self h5.ne', hκ]
  ring

end FurtherNotions.AnnularCobordism
