/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A square pushed off along its sectors

Lines are attached to a square in space, above and below it.  The segments from its middle to these
lines cut it into sectors.  Everything off these segments and the lines is pushed away from the
middle of the square, off the square and the lines.

## Main definitions

* `FurtherTheorems.GraphHQFT.Slide.slide`: the push.

## Main results

* `FurtherTheorems.GraphHQFT.Slide.continuousAt_slide`: the push is continuous off the middle.
* `FurtherTheorems.GraphHQFT.Slide.slide_notMem`, `slide_one_notMem`: the figure that it leaves.
-/

open Set RibbonGraphB Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT.Slide

/-- The middle of the unit square. -/
def mid : ℝ × ℝ :=
  (1 / 2, 1 / 2)

/-- The size of the square about the middle through a point; the unit square has size `1`. -/
def size (q : ℝ × ℝ) : ℝ :=
  2 * ‖q - mid‖

/-- The projection from the middle to the edge of the unit square. -/
def side (q : ℝ × ℝ) : ℝ × ℝ :=
  mid + (size q)⁻¹ • (q - mid)

variable {ι : Type*} (p : ι → ℝ × Bool)

/-- The place on the bottom or top of the unit square at which a line is attached. -/
def spot (i : ι) : ℝ × ℝ :=
  ((p i).1, level (p i).2)

/-- The lines, above and below the square. -/
def lines : Set (ℝ × ℝ) :=
  {q | ∃ i, q.1 = (p i).1 ∧ if (p i).2 then 1 ≤ q.2 else q.2 ≤ 0}

/-- The segments from the middle to the lines. -/
def rays : Set (ℝ × ℝ) :=
  insert mid (⋃ i, segment ℝ mid (spot p i))

variable [Fintype ι]

/-- A function on the edge of the unit square that vanishes where lines are attached. -/
def weight (q : ℝ × ℝ) : ℝ :=
  ∏ i, dist (side q) (spot p i)

/-- The factor, less `1`, by which a point moves away from the middle. -/
def excess (ε : ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ :=
  max 0 (size x.1 * (1 + ε * weight p x.1) - |x.2| - size x.1 ^ 2) / size x.1 ^ 2

/-- **The push** off the square, at time `t`. -/
def slide (ε : ℝ) (t : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (x.1 + (t * excess p ε x) • (x.1 - mid), x.2)

theorem size_nonneg (q : ℝ × ℝ) : 0 ≤ size q :=
  mul_nonneg zero_le_two (norm_nonneg _)

theorem size_pos {q : ℝ × ℝ} (h : q ≠ mid) : 0 < size q :=
  mul_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 h))

theorem size_le_iff {q : ℝ × ℝ} {r : ℝ} :
    size q ≤ r ↔ |q.1 - 1 / 2| ≤ r / 2 ∧ |q.2 - 1 / 2| ≤ r / 2 := by
  rw [size, Prod.norm_def, ← le_div_iff₀' two_pos, max_le_iff]
  rfl

theorem size_side {q : ℝ × ℝ} (h : q ≠ mid) : size (side q) = 1 := by
  have h' := size_pos h
  rw [side, size, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg h'.le,
    mul_left_comm, ← size, inv_mul_cancel₀ h'.ne']

/-- A point is on the ray through its projection. -/
theorem sub_mid_eq {q : ℝ × ℝ} (h : q ≠ mid) : q - mid = size q • (side q - mid) := by
  rw [side, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (size_pos h).ne', one_smul]

theorem weight_nonneg (q : ℝ × ℝ) : 0 ≤ weight p q :=
  Finset.prod_nonneg fun _ _ => dist_nonneg

variable {p}

omit [Fintype ι] in
theorem dist_spot_le (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (h : size q ≤ 1) (i : ι) :
    dist q (spot p i) ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := size_le_iff.1 h
  rw [abs_le] at h₁ h₂
  have h₃ := hp i
  have h₄ : level (p i).2 ∈ Icc (0 : ℝ) 1 := by cases (p i).2 <;> simp [level]
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  simp only [spot]
  exact ⟨⟨by linarith [h₃.2], by linarith [h₃.1]⟩, by linarith [h₄.2], by linarith [h₄.1]⟩

theorem weight_le (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (h : q ≠ mid) (i : ι) :
    weight p q ≤ dist (side q) (spot p i) := by
  classical
  rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right dist_nonneg (Finset.prod_le_one (fun _ _ => dist_nonneg)
    fun j _ => dist_spot_le hp (size_side h).le j)

theorem weight_le_one (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) : weight p q ≤ 1 := by
  refine Finset.prod_le_one (fun _ _ => dist_nonneg) fun j _ => dist_spot_le hp ?_ j
  by_cases h : q = mid
  · simp [h, side, size]
  · exact (size_side h).le

/-- A point of the square off the segments has positive weight. -/
theorem weight_pos {q : ℝ × ℝ} (h : size q ≤ 1) (hq : q ∉ rays p) : 0 < weight p q := by
  have hm : q ≠ mid := fun e => hq (e ▸ mem_insert _ _)
  refine Finset.prod_pos fun i _ => dist_pos.2 fun e => hq (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
  rw [segment_eq_image']
  refine ⟨size q, ⟨size_nonneg q, h⟩, ?_⟩
  beta_reduce
  rw [← e, ← sub_mid_eq hm, add_sub_cancel]

omit [Fintype ι] in
/-- The segments are in the square. -/
theorem size_le_of_mem_rays (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ rays p) :
    size q ≤ 1 := by
  have hball : {q | size q ≤ 1} = Metric.closedBall mid (1 / 2) := by
    ext q
    rw [Metric.mem_closedBall, dist_eq_norm, mem_ofPred_eq, size, ← le_div_iff₀' two_pos]
  rcases hq with rfl | hq
  · simp [size]
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  have h : Convex ℝ {q | size q ≤ 1} := hball ▸ convex_closedBall _ _
  refine h.segment_subset (show size mid ≤ 1 by simp [size]) ?_ hi
  have h₃ := hp i
  refine size_le_iff.2 ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · exact (by linarith [h₃.1] : -(1 / 2) ≤ (p i).1 - 1 / 2)
  · exact (by linarith [h₃.2] : (p i).1 - 1 / 2 ≤ 1 / 2)
  · simp only [spot]
    cases (p i).2 <;> norm_num [level, abs_of_nonneg]

/-- **Just outside the square** there are no lines, as far as the weight. -/
theorem notMem_of_weight (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ≠ mid)
    {r : ℝ} (h₁ : 1 < r) (h₂ : r ≤ 1 + weight p q) :
    mid + r • (side q - mid) ∉ {q | size q ≤ 1} ∪ lines p := by
  have hu := size_side hq
  have hsize : size (mid + r • (side q - mid)) = r := by
    rw [size, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), mul_left_comm,
      ← size, hu, mul_one]
  rintro (h | ⟨i, h, h'⟩)
  · exact h₁.not_ge (hsize ▸ h)
  obtain ⟨h₅, h₆⟩ := hp i
  have hw := h₂.trans (add_le_add_right (weight_le hp hq i) 1)
  generalize side q = u at h h' hw hu
  obtain ⟨x, y⟩ := u
  have hn : max |x - 1 / 2| |y - 1 / 2| = 1 / 2 := by
    have : 2 * max |x - 1 / 2| |y - 1 / 2| = 1 := hu
    linarith
  change 1 / 2 + r * (x - 1 / 2) = (p i).1 at h
  change if (p i).2 then 1 ≤ 1 / 2 + r * (y - 1 / 2) else 1 / 2 + r * (y - 1 / 2) ≤ 0 at h'
  rw [Prod.dist_eq] at hw
  change r ≤ 1 + max |x - (p i).1| |y - level (p i).2| at hw
  have hx : |x - 1 / 2| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hy : |y - 1 / 2| = 1 / 2 := by
    rcases max_cases |x - 1 / 2| |y - 1 / 2| with h | h
    · linarith
    · linarith
  generalize (p i).2 = b at h' hw
  have hy' : y = level b := by
    rcases abs_cases (y - 1 / 2) with h | h <;> cases b <;> simp [level] at h' ⊢ <;> nlinarith
  rw [hy', sub_self, abs_zero, max_eq_left (abs_nonneg _), ← h, show x - (1 / 2 + r * (x - 1 / 2)) =
    (1 - r) * (x - 1 / 2) by ring, abs_mul, abs_of_neg (by linarith)] at hw
  nlinarith

/-- The part of space in which points are moved. -/
def collar (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {x | size x.1 ≤ 1 + ε ∧ |x.2| ≤ 1}

/-- **Points move away from the middle**, at most as far as the weight from the square. -/
theorem slide_cases {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : (ℝ × ℝ) × ℝ) : slide p ε t x = x ∨
      x ∈ collar ε ∧ x.1 ≠ mid ∧ ∃ r, size x.1 ≤ r ∧ r ≤ 1 + ε * weight p x.1 ∧
        slide p ε t x = (mid + r • (side x.1 - mid), x.2) := by
  obtain ⟨q, z⟩ := x
  by_cases hq : q = mid
  · exact Or.inl (by simp [slide, hq])
  by_cases hN : size q * (1 + ε * weight p q) - |z| - size q ^ 2 ≤ 0
  · exact Or.inl (by simp [slide, excess, max_eq_left hN])
  have hs := size_pos hq
  have hw := weight_le_one hp q
  have hw' := weight_nonneg p q
  rw [not_le] at hN
  have hz := abs_nonneg z
  have h₁ : size q < 1 + ε * weight p q := by nlinarith
  have h₂ : ε * weight p q ≤ ε := mul_le_of_le_one_right hε.1 hw
  have h₃ : ε * weight p q ≤ 1 := h₂.trans hε.2
  refine Or.inr ⟨⟨by linarith, ?_⟩, hq, size q * (1 + t * excess p ε (q, z)), ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (size q - 1)]
  · refine le_mul_of_one_le_right hs.le (le_add_of_nonneg_right (mul_nonneg ht.1 ?_))
    exact div_nonneg (le_max_left _ _) (sq_nonneg _)
  · have h₄ : size q * excess p ε (q, z) ≤ 1 + ε * weight p q - size q := by
      rw [excess, max_eq_right hN.le, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h₅ : 0 ≤ size q * excess p ε (q, z) :=
      mul_nonneg hs.le (div_nonneg (le_max_left _ _) (sq_nonneg _))
    nlinarith [ht.2]
  · refine Prod.ext ?_ rfl
    change q + (t * excess p ε (q, z)) • (q - mid) = mid + _ • (side q - mid)
    rw [mul_comm (size q), mul_smul _ (size q), ← sub_mid_eq hq, add_smul, one_smul, ← add_assoc,
      add_sub_cancel]

theorem isCompact_collar (ε : ℝ) : IsCompact (collar ε) := by
  have h : collar ε = Metric.closedBall mid ((1 + ε) / 2) ×ˢ Metric.closedBall 0 1 := by
    ext x
    rw [mem_prod, Metric.mem_closedBall, dist_eq_norm, mem_closedBall_zero_iff, collar,
      mem_ofPred_eq, size, ← le_div_iff₀' two_pos]
    rfl
  rw [h]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- The square and the lines. -/
def figure (p : ι → ℝ × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  ({q | size q ≤ 1} ∪ lines p) ×ˢ {0}

theorem slide_zero (ε : ℝ) (x : (ℝ × ℝ) × ℝ) : slide p ε 0 x = x := by
  simp [slide]

theorem slide_of_notMem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : (ℝ × ℝ) × ℝ} (hx : x ∉ collar ε) : slide p ε t x = x :=
  (slide_cases hε hp ht x).resolve_right fun h => hx h.1

theorem size_mid_add {q : ℝ × ℝ} (hq : q ≠ mid) {r : ℝ} (hr : 0 ≤ r) :
    size (mid + r • (side q - mid)) = r := by
  rw [size, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, mul_left_comm, ← size,
    size_side hq, mul_one]

theorem slide_mem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ collar ε) : slide p ε t x ∈ collar ε := by
  obtain h | ⟨-, hm, r, h₁, h₂, h⟩ := slide_cases hε hp ht x
  · rwa [h]
  · rw [h]
    refine ⟨(size_mid_add hm ((size_nonneg _).trans h₁)).trans_le (h₂.trans ?_), hx.2⟩
    exact add_le_add_right (mul_le_of_le_one_right hε.1 (weight_le_one hp _)) 1

/-- **Points off the figure** stay off it. -/
theorem slide_notMem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : (ℝ × ℝ) × ℝ} (hx : x ∉ figure p) : slide p ε t x ∉ figure p := by
  obtain h | ⟨-, hm, r, h₁, h₂, h⟩ := slide_cases hε hp ht x
  · rwa [h]
  rw [h]
  rintro ⟨h₃, h₄⟩
  have h₅ : 1 < size x.1 := not_le.1 fun h => hx ⟨Or.inl h, h₄⟩
  exact notMem_of_weight hp hm (h₅.trans_le h₁)
    (h₂.trans (add_le_add_right (mul_le_of_le_one_left (weight_nonneg p _) hε.2) 1)) h₃

/-- **Points off the segments and the lines** leave the figure. -/
theorem slide_one_notMem {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∉ (rays p ∪ lines p) ×ˢ {0}) : slide p ε 1 x ∉ figure p := by
  have hε' := Ioc_subset_Icc_self hε
  by_cases h₀ : x ∈ figure p
  swap
  · exact slide_notMem hε' hp (by simp) h₀
  obtain ⟨q, z⟩ := x
  obtain ⟨h, rfl : z = 0⟩ := h₀
  have hr : q ∉ rays p := fun h => hx ⟨Or.inl h, rfl⟩
  have hq : size q ≤ 1 := h.resolve_right fun h => hx ⟨Or.inr h, rfl⟩
  have hm : q ≠ mid := fun e => hr (e ▸ mem_insert _ _)
  have hs := size_pos hm
  have hw := mul_pos hε.1 (weight_pos hq hr)
  have he : slide p ε 1 (q, 0) = (mid + (1 + ε * weight p q) • (side q - mid), 0) := by
    refine Prod.ext ?_ rfl
    have h : 1 + excess p ε (q, 0) = (1 + ε * weight p q) * (size q)⁻¹ := by
      rw [excess, max_eq_right]
      · simp only [abs_zero]
        field_simp
        ring
      · simp only [abs_zero]
        nlinarith
    change q + (1 * excess p ε (q, 0)) • (q - mid) = mid + _ • (side q - mid)
    rw [side, add_sub_cancel_left, smul_smul, ← h, add_smul, one_smul, one_mul, ← add_assoc,
      add_sub_cancel]
  rw [he]
  exact fun h => notMem_of_weight hp hm (lt_add_of_pos_right 1 hw) (add_le_add_right
    (mul_le_of_le_one_left (weight_nonneg p _) hε.2) 1) h.1

theorem continuous_size : Continuous size := by
  unfold size
  fun_prop

/-- **The push is continuous** off the middle of the square. -/
theorem continuousAt_slide {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) (t : ℝ)
    {x : (ℝ × ℝ) × ℝ} (hx : x ≠ (mid, 0)) :
    ContinuousAt (fun y : ℝ × (ℝ × ℝ) × ℝ => slide p ε y.1 y.2) (t, x) := by
  obtain ⟨q, z⟩ := x
  by_cases hq : q = mid
  · subst hq
    have hz : 0 < |z| := abs_pos.2 fun h => hx (h ▸ rfl)
    have h : ∀ᶠ y : ℝ × (ℝ × ℝ) × ℝ in 𝓝 (t, mid, z), size y.2.1 * (1 + ε) - |y.2.2| < 0 := by
      refine (Continuous.continuousAt (by have := continuous_size; fun_prop)).eventually_lt_const ?_
      simpa [size] using hz
    refine continuousAt_snd.congr (h.mono fun y hy => ?_)
    have h₁ := size_nonneg y.2.1
    have h₂ : size y.2.1 * (1 + ε * weight p y.2.1) ≤ size y.2.1 * (1 + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right hε
        (weight_le_one hp _)) 1) h₁
    have h₃ : excess p ε y.2 = 0 := by
      rw [excess, max_eq_left (by nlinarith), zero_div]
    simp [slide, h₃]
  · have hs := (size_pos hq).ne'
    have h₀ : ContinuousAt size q := continuous_size.continuousAt
    have h₁ : ContinuousAt side q := by
      unfold side
      exact continuousAt_const.add ((h₀.inv₀ hs).smul (by fun_prop))
    have h₂ : ContinuousAt (weight p) q := by
      unfold weight
      exact tendsto_finsetProd _ fun i _ => h₁.dist continuousAt_const
    have h₃ : ContinuousAt (excess p ε) (q, z) := by
      have h₀ : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => size y.1) (q, z) := h₀.fst''
      have h₂ : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => weight p y.1) (q, z) := h₂.fst''
      unfold excess
      refine ContinuousAt.div₀ ?_ (h₀.pow 2) (pow_ne_zero 2 hs)
      fun_prop
    have h₄ : ContinuousAt (fun y : ℝ × (ℝ × ℝ) × ℝ => excess p ε y.2) (t, q, z) := h₃.snd''
    unfold slide
    fun_prop

end FurtherTheorems.GraphHQFT.Slide
