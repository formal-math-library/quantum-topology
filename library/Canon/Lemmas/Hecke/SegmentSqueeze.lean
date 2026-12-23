import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Squeezing disjoint segments of the plane

Finitely many segments `c i + [-a i, a i] · u i` lie in rectangles that are pairwise disjoint.
Moving each point along the direction of its rectangle, by a tent function of the first
coordinate faded out in the second, is a homeomorphism of the plane that is linear on each
segment and the identity outside the rectangles.

* `SegmentSqueeze.map`: the family of maps.
* `SegmentSqueeze.isHomeomorph_map`: each is a homeomorphism.
* `SegmentSqueeze.map_segment`: what it does to the segments.
* `SegmentSqueeze.exists_thickness`: disjoint segments have disjoint rectangles.
-/

open Set Filter Topology

namespace SegmentSqueeze

/-- The odd tent: `x / a` on `[-a, a]`, falling linearly to zero at `L` and at `-L`. -/
noncomputable def tent (a L x : ℝ) : ℝ :=
  max 0 (min (x / a) ((L - x) / (L - a))) - max 0 (min (-x / a) ((L + x) / (L - a)))

variable {a L : ℝ}

theorem tent_of_nonneg (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    tent a L x = max 0 (min (x / a) ((L - x) / (L - a))) := by
  have h : min (-x / a) ((L + x) / (L - a)) ≤ 0 :=
    (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hx) ha.le)
  rw [tent, max_eq_left h, sub_zero]

theorem tent_neg (a L x : ℝ) : tent a L (-x) = -tent a L x := by
  simp only [tent, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem tent_of_abs_le (ha : 0 < a) (haL : a < L) {x : ℝ} (hx : |x| ≤ a) :
    tent a L x = x / a := by
  wlog h : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [tent_neg, neg_div] at this
    linarith
  rw [tent_of_nonneg ha h, min_eq_left, max_eq_right (div_nonneg h ha.le)]
  have := (abs_le.1 hx).2
  calc x / a ≤ 1 := (div_le_one ha).2 this
    _ ≤ (L - x) / (L - a) := (one_le_div (by linarith)).2 (by linarith)

theorem tent_of_le_abs (ha : 0 < a) (haL : a < L) {x : ℝ} (hx : L ≤ |x|) : tent a L x = 0 := by
  wlog h : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [tent_neg] at this
    linarith
  rw [tent_of_nonneg ha h, max_eq_left]
  rw [abs_of_nonneg h] at hx
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem abs_tent_le (ha : 0 < a) (haL : a < L) (x : ℝ) : |tent a L x| ≤ 1 := by
  wlog h : 0 ≤ x generalizing x
  · simpa [tent_neg] using this (x := -x) (by linarith)
  rw [tent_of_nonneg ha h, abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  rcases le_total x a with hx | hx
  · exact (min_le_left _ _).trans ((div_le_one ha).2 hx)
  · exact (min_le_right _ _).trans ((div_le_one (by linarith)).2 (by linarith))

/-- The tent rises at most with slope `1 / a` and falls at most with slope `1 / (L - a)`. -/
theorem tent_sub_mem (ha : 0 < a) (haL : a < L) {x y : ℝ} (h : x ≤ y) :
    tent a L y - tent a L x ∈ Icc (-(y - x) / (L - a)) ((y - x) / a) := by
  have hLa : (0 : ℝ) < L - a := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      tent a L y - tent a L x ∈ Icc (-(y - x) / (L - a)) ((y - x) / a) := by
    intro x y hx hxy
    have e1 : y / a = x / a + (y - x) / a := by ring
    have e2 : (L - y) / (L - a) = (L - x) / (L - a) - (y - x) / (L - a) := by ring
    have e3 : -(y - x) / (L - a) = -((y - x) / (L - a)) := by ring
    have p1 : 0 ≤ (y - x) / a := div_nonneg (by linarith) ha.le
    have p2 : 0 ≤ (y - x) / (L - a) := div_nonneg (by linarith) hLa.le
    rw [tent_of_nonneg ha hx, tent_of_nonneg ha (hx.trans hxy), e1, e2, e3]
    set A := x / a
    set B := (L - x) / (L - a)
    set u := (y - x) / a
    set v := (y - x) / (L - a)
    constructor
    · have h1 : min A B - v ≤ min (A + u) (B - v) :=
        le_min (by linarith [min_le_left A B]) (by linarith [min_le_right A B])
      rcases max_cases 0 (min A B) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · linarith [le_max_left 0 (min (A + u) (B - v))]
      · linarith [le_max_right 0 (min (A + u) (B - v))]
    · have h1 : min (A + u) (B - v) ≤ min A B + u := by
        rcases min_cases A B with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · exact min_le_left _ _
        · linarith [min_le_right (A + u) (B - v)]
      have h2 := le_max_right 0 (min A B)
      have h3 := le_max_left 0 (min A B)
      rcases max_cases 0 (min (A + u) (B - v)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  rcases le_or_gt 0 x with hx | hx
  · exact key x y hx h
  rcases le_or_gt y 0 with hy | hy
  · have := key (-y) (-x) (by linarith) (by linarith)
    simp only [tent_neg, mem_Icc] at this ⊢
    rw [show -x - -y = y - x by ring] at this
    constructor <;> linarith [this.1, this.2]
  have p := key 0 y le_rfl hy.le
  have q := key 0 (-x) le_rfl (by linarith)
  have z : tent a L 0 = 0 := by simpa using tent_of_abs_le ha haL (x := 0) (by simpa using ha.le)
  simp only [tent_neg, z, sub_zero, mem_Icc] at p q ⊢
  have e1 : (y - x) / a = y / a + -x / a := by ring
  have e2 : -(y - x) / (L - a) = -y / (L - a) + -(-x) / (L - a) := by ring
  rw [e1, e2]
  constructor <;> linarith [p.1, p.2, q.1, q.2, div_nonneg hy.le hLa.le]

/-- Adding a multiple of the tent is strictly increasing while the segment keeps a positive
length and stays short of `L`. -/
theorem strictMono_add_tent (ha : 0 < a) (haL : a < L) {k : ℝ} (hk : -a < k) (hk' : k < L - a) :
    StrictMono fun x => x + k * tent a L x := by
  intro x y h
  obtain ⟨h1, h2⟩ := tent_sub_mem ha haL h.le
  rw [div_le_iff₀ (by linarith)] at h1
  rw [le_div_iff₀ ha] at h2
  dsimp only
  rcases le_or_gt 0 k with hk0 | hk0 <;> nlinarith

variable {ι : Type*} (c : ι → ℂ) (u : ι → Circle) (ε : ℝ) (a L d : ι → ℝ)

/-- The coordinates of a point in the frame at `c i` with first axis along `u i`. -/
noncomputable def loc (i : ι) (z : ℂ) : ℂ := (z - c i) / (u i : ℂ)

theorem add_loc_mul (i : ι) (z : ℂ) : c i + loc c u i z * (u i : ℂ) = z := by
  rw [loc, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]
  ring

theorem loc_add_mul (i : ι) (z r : ℂ) : loc c u i (z + r * (u i : ℂ)) = loc c u i z + r := by
  rw [loc, loc, add_sub_right_comm, add_div, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]

theorem loc_segment (i : ι) (x : ℝ) : loc c u i (c i + x * (u i : ℂ)) = x := by
  rw [loc, add_sub_cancel_left, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]

/-- The open rectangle of half sides `L i` and `ε` round `c i`. -/
def rect (i : ι) : Set ℂ := {z | |(loc c u i z).re| < L i ∧ |(loc c u i z).im| < ε}

/-- The amount by which a point moves along `u i`. -/
noncomputable def shift (τ : ℝ) (i : ι) (z : ℂ) : ℝ :=
  τ * d i * max 0 (1 - |(loc c u i z).im| / ε) * tent (a i) (L i) (loc c u i z).re

variable [Fintype ι]

/-- The maps squeezing the segments. -/
noncomputable def map (τ : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i, (shift c u ε a L d τ i z : ℂ) * (u i : ℂ)

theorem map_zero_time (z : ℂ) : map c u ε a L d 0 z = z := by
  simp [map, shift]

theorem continuous_map : Continuous fun q : ℝ × ℂ => map c u ε a L d q.1 q.2 := by
  unfold map shift tent loc
  fun_prop

variable {c u ε a L d} (ha : ∀ i, 0 < a i) (haL : ∀ i, a i < L i) (hε : 0 < ε)
  (hdisj : ∀ i j z, z ∈ rect c u ε L i → z ∈ rect c u ε L j → i = j)

omit [Fintype ι] in
include ha haL hε in
theorem shift_eq_zero (τ : ℝ) {i : ι} {z : ℂ} (h : z ∉ rect c u ε L i) :
    shift c u ε a L d τ i z = 0 := by
  simp only [rect, mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h
  · simp [shift, tent_of_le_abs (ha i) (haL i) h]
  · simp [shift, max_eq_left (sub_nonpos.2 ((one_le_div hε).2 h))]

include ha haL hε in
theorem map_of_notMem (τ : ℝ) {z : ℂ} (h : ∀ i, z ∉ rect c u ε L i) :
    map c u ε a L d τ z = z := by
  simp [map, shift_eq_zero ha haL hε τ (h _)]

include ha haL hε hdisj in
theorem map_of_mem (τ : ℝ) {i : ι} {z : ℂ} (h : z ∈ rect c u ε L i) :
    map c u ε a L d τ z = z + (shift c u ε a L d τ i z : ℂ) * (u i : ℂ) := by
  rw [map, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
  rw [shift_eq_zero ha haL hε τ fun hz => hj (hdisj j i z hz h), Complex.ofReal_zero, zero_mul]

include ha haL hε hdisj in
/-- On the segment of `i` the map is linear. -/
theorem map_segment (τ : ℝ) (i : ι) {x : ℝ} (hx : |x| ≤ a i) :
    map c u ε a L d τ (c i + x * (u i : ℂ)) =
      c i + ((x * (1 + τ * d i / a i) : ℝ) : ℂ) * (u i : ℂ) := by
  have h : c i + x * (u i : ℂ) ∈ rect c u ε L i := by
    simp only [rect, mem_ofPred_eq, loc_segment, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨hx.trans_lt (haL i), hε⟩
  rw [map_of_mem ha haL hε hdisj τ h, shift, loc_segment]
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_div, sub_zero,
    tent_of_abs_le (ha i) (haL i) hx]
  push_cast
  ring_nf
  simp

variable {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hd : ∀ i, -a i < d i ∧ d i < L i - a i)

omit [Fintype ι] in
include ha haL hε hτ hd in
theorem strictMono_line (i : ι) (y : ℝ) :
    StrictMono fun x => x + τ * d i * max 0 (1 - |y| / ε) * tent (a i) (L i) x := by
  have h1 : max 0 (1 - |y| / ε) ≤ 1 := max_le zero_le_one (by
    have := div_nonneg (abs_nonneg y) hε.le
    linarith)
  have h0 : (0 : ℝ) ≤ max 0 (1 - |y| / ε) := le_max_left _ _
  set m := max 0 (1 - |y| / ε)
  have k0 : 0 ≤ τ * m := mul_nonneg hτ.1 h0
  have k1 : τ * m ≤ 1 := mul_le_one₀ hτ.2 h0 h1
  refine strictMono_add_tent (ha i) (haL i) ?_ ?_
  · rcases le_or_gt 0 (d i) with h | h <;> nlinarith [(hd i).1, ha i]
  · rcases le_or_gt 0 (d i) with h | h <;> nlinarith [(hd i).2, haL i]

include ha haL hε hdisj hτ hd in
theorem map_mem_rect {i : ι} {z : ℂ} (h : z ∈ rect c u ε L i) :
    map c u ε a L d τ z ∈ rect c u ε L i := by
  rw [map_of_mem ha haL hε hdisj τ h]
  simp only [rect, mem_ofPred_eq, loc_add_mul, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero, shift]
  refine ⟨abs_lt.2 ?_, h.2⟩
  have hm := strictMono_line ha haL hε hτ hd i (loc c u i z).im
  obtain ⟨h1, h2⟩ := abs_lt.1 h.1
  have q1 := hm h1
  have q2 := hm h2
  have hL : L i ≤ |L i| := le_abs_self _
  simp only [tent_of_le_abs (ha i) (haL i) hL,
    tent_of_le_abs (ha i) (haL i) (x := -L i) (by rwa [abs_neg]), mul_zero, add_zero] at q1 q2
  exact ⟨q1, q2⟩

include ha haL hε hdisj hτ hd in
theorem injective_map : Function.Injective (map c u ε a L d τ) := by
  intro z z' h
  by_cases hz : ∃ i, z ∈ rect c u ε L i
  · obtain ⟨i, hz⟩ := hz
    have hz' : z' ∈ rect c u ε L i := by
      by_contra hne
      by_cases hz' : ∃ j, z' ∈ rect c u ε L j
      · obtain ⟨j, hz'⟩ := hz'
        have := map_mem_rect ha haL hε hdisj hτ hd hz
        rw [h] at this
        exact hne (hdisj i j _ this (map_mem_rect ha haL hε hdisj hτ hd hz') ▸ hz')
      · push Not at hz'
        have := map_mem_rect ha haL hε hdisj hτ hd hz
        rw [h, map_of_notMem ha haL hε τ hz'] at this
        exact hne this
    have h' := congrArg (loc c u i) h
    rw [map_of_mem ha haL hε hdisj τ hz, map_of_mem ha haL hε hdisj τ hz', loc_add_mul,
      loc_add_mul] at h'
    have him : (loc c u i z).im = (loc c u i z').im := by simpa using congrArg Complex.im h'
    have hre := congrArg Complex.re h'
    simp only [Complex.add_re, Complex.ofReal_re, shift, him] at hre
    have := (strictMono_line ha haL hε hτ hd i (loc c u i z').im).injective hre
    rw [← add_loc_mul c u i z, ← add_loc_mul c u i z', Complex.ext this him]
  · push Not at hz
    rw [map_of_notMem ha haL hε τ hz] at h
    by_cases hz' : ∃ j, z' ∈ rect c u ε L j
    · obtain ⟨j, hz'⟩ := hz'
      exact absurd (h ▸ map_mem_rect ha haL hε hdisj hτ hd hz') (hz j)
    · push Not at hz'
      rwa [map_of_notMem ha haL hε τ hz'] at h

include ha haL hε hdisj in
theorem surjective_map : Function.Surjective (map c u ε a L d τ) := by
  intro w
  by_cases hw : ∃ i, w ∈ rect c u ε L i
  · obtain ⟨i, hw1, hw2⟩ := hw
    set y := (loc c u i w).im
    let f := fun x => x + τ * d i * max 0 (1 - |y| / ε) * tent (a i) (L i) x
    have hcont : Continuous f := by unfold f tent; fun_prop
    have hL : L i ≤ |L i| := le_abs_self _
    obtain ⟨h1, h2⟩ := abs_lt.1 hw1
    have fL : f (L i) = L i := by simp [f, tent_of_le_abs (ha i) (haL i) hL]
    have fnL : f (-L i) = -L i := by
      simp [f, tent_of_le_abs (ha i) (haL i) (x := -L i) (by rwa [abs_neg])]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by linarith) hcont.continuousOn
      (show (loc c u i w).re ∈ Ioo (f (-L i)) (f (L i)) by rw [fL, fnL]; exact ⟨h1, h2⟩)
    refine ⟨c i + ((x : ℂ) + (y : ℂ) * Complex.I) * (u i : ℂ), ?_⟩
    have hloc : loc c u i (c i + ((x : ℂ) + (y : ℂ) * Complex.I) * (u i : ℂ)) =
        (x : ℂ) + (y : ℂ) * Complex.I := by
      rw [loc, add_sub_cancel_left, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
    have hz : c i + ((x : ℂ) + (y : ℂ) * Complex.I) * (u i : ℂ) ∈ rect c u ε L i := by
      simp only [rect, mem_ofPred_eq, hloc]
      simpa using ⟨abs_lt.2 hx, hw2⟩
    rw [map_of_mem ha haL hε hdisj τ hz, shift, hloc]
    conv_rhs => rw [← add_loc_mul c u i w, ← Complex.re_add_im (loc c u i w)]
    rw [← hfx]
    simp [f, y]
    ring
  · push Not at hw
    exact ⟨w, map_of_notMem ha haL hε τ hw⟩

include ha haL hε hdisj hτ hd in
/-- Each squeezing map is a homeomorphism of the plane. -/
theorem isHomeomorph_map : IsHomeomorph (map c u ε a L d τ) := by
  have hc : Continuous (map c u ε a L d τ) :=
    (continuous_map c u ε a L d).comp (continuous_const.prodMk continuous_id)
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hc, IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩),
      injective_map ha haL hε hdisj hτ hd, surjective_map ha haL hε hdisj⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact]
  set M := ∑ i, |d i|
  have hb : ∀ z, ‖z‖ - M ≤ ‖map c u ε a L d τ z‖ := by
    intro z
    have h1 : ‖∑ i, (shift c u ε a L d τ i z : ℂ) * (u i : ℂ)‖ ≤ M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, shift, abs_mul,
        abs_mul, abs_mul, abs_of_nonneg hτ.1,
        abs_of_nonneg (le_max_left 0 (1 - |(loc c u i z).im| / ε))]
      have m1 : max 0 (1 - |(loc c u i z).im| / ε) ≤ 1 := max_le zero_le_one (by
        linarith [div_nonneg (abs_nonneg (loc c u i z).im) hε.le])
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hτ.1 (abs_nonneg _))
        (le_max_left _ _)) (abs_tent_le (ha i) (haL i) _)).trans
        ((mul_le_of_le_one_right (mul_nonneg hτ.1 (abs_nonneg _)) m1).trans
          (mul_le_of_le_one_left (abs_nonneg _) hτ.2))
    have := norm_sub_norm_le z (map c u ε a L d τ z)
    rw [map, sub_add_cancel_left, norm_neg] at this
    change ‖z‖ - M ≤ ‖z + _‖
    linarith
  exact tendsto_atTop_mono hb (tendsto_atTop_add_const_right _ (-M) tendsto_norm_cocompact_atTop)

/-- Disjoint segments lie in disjoint rectangles. -/
theorem exists_thickness (c : ι → ℂ) (u : ι → Circle) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ i j (x y : ℝ), |x| ≤ a i → |y| ≤ a j →
      c i + x * (u i : ℂ) = c j + y * (u j : ℂ) → i = j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j z, z ∈ rect c u ε (fun k => a k + ε) i →
      z ∈ rect c u ε (fun k => a k + ε) j → i = j := by
  let S : ι → Set ℂ := fun i => (fun x : ℝ => c i + x * (u i : ℂ)) '' Icc (-a i) (a i)
  have hS : ∀ i, IsCompact (S i) := fun i => isCompact_Icc.image (by fun_prop)
  have hpair : ∀ i j, i ≠ j → ∃ δ, 0 < δ ∧
      Disjoint (Metric.cthickening δ (S i)) (Metric.cthickening δ (S j)) := by
    intro i j hij
    refine Disjoint.exists_cthickenings ?_ (hS i) (hS j).isClosed
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hij (h i j x y (abs_le.2 hx) (abs_le.2 hy) e.symm)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (Metric.cthickening (2 * ε) (S i)) (Metric.cthickening (2 * ε) (S j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    obtain ⟨δ, hδ, hd'⟩ := hpair i j hij
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hδ))] with ε hε' _
    have hle : 2 * ε ≤ δ := by linarith [mem_Iio.1 hε']
    exact hd'.mono (Metric.cthickening_mono hle _) (Metric.cthickening_mono hle _)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := eventually_mem_nhdsWithin
  obtain ⟨ε, hε, hdisj⟩ := (hpos.and hev).exists
  refine ⟨ε, hε, fun i j z hi hj => by_contra fun hij => ?_⟩
  have key : ∀ k, z ∈ rect c u ε (fun k => a k + ε) k → 0 ≤ a k →
      z ∈ Metric.cthickening (2 * ε) (S k) := by
    intro k hk hak
    obtain ⟨h1, h2⟩ := hk
    set x := max (-a k) (min (a k) (loc c u k z).re) with hx
    refine Metric.mem_cthickening_of_dist_le z (c k + x * (u k : ℂ)) _ _
      ⟨x, ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    nth_rw 1 [← add_loc_mul c u k z]
    rw [show c k + loc c u k z * (u k : ℂ) - (c k + (x : ℂ) * (u k : ℂ)) =
      (loc c u k z - x) * (u k : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    obtain ⟨l, r⟩ := abs_lt.1 h1
    have hxe : |(loc c u k z).re - x| ≤ ε := by
      rw [hx, abs_le]
      rcases max_cases (-a k) (min (a k) (loc c u k z).re) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases (a k) (loc c u k z).re with ⟨e', _⟩ | ⟨e', _⟩ <;>
          constructor <;> linarith
    linarith
  exact Set.disjoint_left.1 (hdisj i j hij) (key i hi (ha i).le) (key j hj (ha j).le)

end SegmentSqueeze
