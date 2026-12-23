/-
The heights of the two meridians between the two positions of the basepoints of the knot.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Heights of the meridians of the move of the basepoint

The move that takes the second basepoint of the knot to the first passes two curves beside the
meridian.  Their heights are functions of the offset from the radius opposite to that of the
longitude, beside which the strands cross the meridian.  Both reach down past the height of the
first basepoint at the radius of the longitude, in a narrow dip.  The first has one further arc
above the meridian; the second lies below it everywhere, below the first one beside the strands
and above it on one short arc further on, before the place left free for a finger.

## Main definitions

* `KnotFloer.SurgeryFormula.cosineHump`: a periodic hump.
* `KnotFloer.SurgeryFormula.dippedHeight`, `loweredHeight`: the two heights.

## Main results

* `KnotFloer.SurgeryFormula.dippedHeight_eq_zero`: the first crosses the meridian transversally.
* `KnotFloer.SurgeryFormula.exists_dippedHeight_zero`: its rising zero, with the sign around it.
* `KnotFloer.SurgeryFormula.exists_loweredHeight_crossing`: the same for the difference.
-/

open Set Real Function
open scoped Real ContDiff

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The periodic hump about `p` of half width `w`: one at `p`, zero from `w` away. -/
def cosineHump (w p u : ℝ) : ℝ :=
  smoothStep (Real.cos w) 1 (Real.cos (u - p))

variable {w p u : ℝ}

/-- The cosine of a positive angle up to a half turn is below one. -/
theorem cos_lt_one_of_pos (hw : 0 < w) (hwπ : w ≤ π) : Real.cos w < 1 := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hwπ hw

/-- A hump is smooth and periodic, with values between zero and one. -/
theorem cosineHump_spec (w p : ℝ) : ContDiff ℝ ∞ (cosineHump w p) ∧
    Periodic (cosineHump w p) (2 * π) ∧ ∀ u, cosineHump w p u ∈ Icc (0 : ℝ) 1 :=
  ⟨(contDiff_smoothStep _ _).comp (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)),
    fun u => by
      rw [cosineHump, cosineHump, show u + 2 * π - p = u - p + 2 * π by ring, Real.cos_add_two_pi],
    fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩⟩

/-- A hump vanishes away from its centre. -/
theorem cosineHump_eq_zero (hw : 0 < w) (h : w ≤ |u - p|) (h' : |u - p| ≤ 2 * π - w) :
    cosineHump w p u = 0 := by
  have hwπ : w ≤ π := by linarith
  refine smoothStep_of_le (cos_lt_one_of_pos hw hwπ) ?_
  rw [← Real.cos_abs (u - p)]
  rcases le_or_gt |u - p| π with hπ | hπ
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hw.le hπ h
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hw.le (by linarith) (by linarith)

/-- A hump is one at its centre. -/
theorem cosineHump_self (hw : 0 < w) (hwπ : w ≤ π) : cosineHump w p p = 1 := by
  rw [cosineHump, sub_self, Real.cos_zero]
  exact smoothStep_of_ge (cos_lt_one_of_pos hw hwπ) le_rfl

/-- The derivative of a hump. -/
theorem deriv_cosineHump (w p u : ℝ) : deriv (cosineHump w p) u =
    deriv (smoothStep (Real.cos w) 1) (Real.cos (u - p)) * -Real.sin (u - p) := by
  have h : HasDerivAt (cosineHump w p) (deriv (smoothStep (Real.cos w) 1) (Real.cos (u - p)) *
      (-Real.sin (u - p) * 1)) u :=
    HasDerivAt.comp (h₂ := smoothStep (Real.cos w) 1) u
      ((contDiff_smoothStep _ _).differentiable (by simp) _).hasDerivAt
      ((hasDerivAt_id u).sub_const p).cos
  rw [h.deriv, mul_one]

/-- **A hump is steep on either side of its centre.** -/
theorem deriv_cosineHump_sign (hwπ : w ≤ π) :
    (u ∈ Ioo (p - w) p → 0 < deriv (cosineHump w p) u) ∧
      (u ∈ Ioo p (p + w) → deriv (cosineHump w p) u < 0) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) w, 0 < deriv (smoothStep (Real.cos w) 1) (Real.cos x) := fun x hx =>
    deriv_smoothStep_pos (Real.cos_lt_cos_of_nonneg_of_le_pi hx.1.le hwπ hx.2)
      (cos_lt_one_of_pos hx.1 (hx.2.le.trans hwπ))
  constructor <;> intro h <;> rw [deriv_cosineHump]
  · have hx : p - u ∈ Ioo (0 : ℝ) w := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [show u - p = -(p - u) by ring, Real.cos_neg, Real.sin_neg, neg_neg]
    exact mul_pos (hd _ hx) (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hwπ))
  · have hx : u - p ∈ Ioo (0 : ℝ) w := ⟨by linarith [h.1], by linarith [h.2]⟩
    exact mul_neg_of_pos_of_neg (hd _ hx)
      (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hwπ)))

/-- **Where a hump takes a value strictly between zero and one it is steep.** -/
theorem deriv_cosineHump_ne (hw : 0 < w) (hwπ : w ≤ π) (h0 : cosineHump w p u ≠ 0)
    (h1 : cosineHump w p u ≠ 1) : deriv (cosineHump w p) u ≠ 0 := by
  have hlt := cos_lt_one_of_pos hw hwπ
  rw [deriv_cosineHump]
  refine mul_ne_zero (deriv_smoothStep_pos (not_le.1 fun h => h0 (smoothStep_of_le hlt h))
    (lt_of_le_of_ne (Real.cos_le_one _) fun h => h1 ?_)).ne' (neg_ne_zero.2 fun h => ?_)
  · rw [cosineHump, h]
    exact smoothStep_of_ge hlt le_rfl
  · rcases Real.sin_eq_zero_iff_cos_eq.1 h with e | e
    · exact h1 (by rw [cosineHump, e]; exact smoothStep_of_ge hlt le_rfl)
    · exact h0 (smoothStep_of_le hlt (e.trans_le (Real.neg_one_le_cos w)))

/-- **The rising crossing of a value.**  A hump takes a value strictly between zero and one at one
point of its rising side, is steep there, and lies below it before and above it after. -/
theorem exists_cosineHump_eq (hw : 0 < w) (hwπ : w ≤ π) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ Ioo (p - w) p, cosineHump w p x = v ∧ 0 < deriv (cosineHump w p) x ∧
      ∀ u, p - 2 * π + w ≤ u → u ≤ p → u ≠ x → 0 < (u - x) * (cosineHump w p u - v) := by
  have hc : Continuous (cosineHump w p) := (cosineHump_spec w p).1.continuous
  have hl : cosineHump w p (p - w) = 0 :=
    cosineHump_eq_zero hw (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw]; linarith)
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Ioo (show p - w ≤ p by linarith) hc.continuousOn
    (show v ∈ Ioo (cosineHump w p (p - w)) (cosineHump w p p) by
      rw [hl, cosineHump_self hw hwπ]
      exact hv)
  have hd : 0 < deriv (cosineHump w p) x := (deriv_cosineHump_sign hwπ).1 hx
  have hmono : StrictMonoOn (cosineHump w p) (Icc (p - w) p) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun y hy =>
      (deriv_cosineHump_sign hwπ).1 (by rwa [interior_Icc] at hy)
  refine ⟨x, hx, hxv, hd, fun u hu hu' hne => ?_⟩
  rcases le_or_gt (p - w) u with h | h
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (by linarith)
        (by linarith [hmono ⟨h, hu'⟩ (Ioo_subset_Icc_self hx) hlt])
    · exact mul_pos (by linarith) (by linarith [hmono (Ioo_subset_Icc_self hx) ⟨h, hu'⟩ hgt])
  · rw [cosineHump_eq_zero hw (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith), zero_sub]
    exact mul_pos_of_neg_of_neg (by linarith [hx.1]) (by linarith [hv.1])

variable {κ δ : ℝ}

/-- The height of the first curve: an eighth below the meridian, above it about `2`, and `κ` below
a quarter at `π`. -/
def dippedHeight (κ u : ℝ) : ℝ :=
  -(1 / 8) + 3 / 16 * cosineHump (2 / 5) 2 u - (1 / 8 + κ) * cosineHump (1 / 4) π u

/-- The height of the second curve: `δ` below an eighth, `δ` above it about `3 / 4`, and `δ` lower
than the first one at `π`. -/
def loweredHeight (κ δ u : ℝ) : ℝ :=
  -(1 / 8) - δ + 2 * δ * cosineHump (1 / 4) (3 / 4) u - (1 / 8 + κ) * cosineHump (1 / 4) π u

/-- The two heights are smooth and periodic. -/
theorem productHeight_spec (κ δ : ℝ) :
    (ContDiff ℝ ∞ (dippedHeight κ) ∧ Periodic (dippedHeight κ) (2 * π)) ∧
      ContDiff ℝ ∞ (loweredHeight κ δ) ∧ Periodic (loweredHeight κ δ) (2 * π) :=
  ⟨⟨(contDiff_const.add (contDiff_const.mul (cosineHump_spec _ _).1)).sub
      (contDiff_const.mul (cosineHump_spec _ _).1),
    fun u => by simp only [dippedHeight, (cosineHump_spec _ _).2.1 u]⟩,
    ((contDiff_const.add (contDiff_const.mul (cosineHump_spec _ _).1)).sub
      (contDiff_const.mul (cosineHump_spec _ _).1)),
    fun u => by simp only [loweredHeight, (cosineHump_spec _ _).2.1 u]⟩

/-- The values of the two heights. -/
theorem productHeight_mem (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (u : ℝ) :
    dippedHeight κ u ∈ Icc (-(1 / 4) - κ) (1 / 16) ∧
      loweredHeight κ δ u ∈ Icc (-(1 / 4) - κ - δ) (-(1 / 8) + δ) := by
  obtain ⟨a0, a1⟩ := (cosineHump_spec (2 / 5) 2).2.2 u
  obtain ⟨b0, b1⟩ := (cosineHump_spec (1 / 4) π).2.2 u
  obtain ⟨c0, c1⟩ := (cosineHump_spec (1 / 4) (3 / 4)).2.2 u
  simp only [dippedHeight, loweredHeight, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Up to the place of the finger only the short arc disturbs the heights. -/
theorem productHeight_of_le (h : -1 ≤ u) (h' : u ≤ 3 / 2) :
    dippedHeight κ u = -(1 / 8) ∧
      loweredHeight κ δ u = -(1 / 8) - δ + 2 * δ * cosineHump (1 / 4) (3 / 4) u := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have a : cosineHump (2 / 5) 2 u = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have b : cosineHump (1 / 4) π u = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  simp only [dippedHeight, loweredHeight, a, b]
  constructor <;> ring

/-- At the radius of the longitude both heights are below a quarter. -/
theorem productHeight_pi : dippedHeight κ π = -(1 / 4) - κ ∧
    loweredHeight κ δ π = -(1 / 4) - κ - δ := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have a : cosineHump (2 / 5) 2 π = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have c : cosineHump (1 / 4) (3 / 4) π = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  simp only [dippedHeight, loweredHeight, a, c,
    cosineHump_self (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) ≤ π)]
  constructor <;> ring

/-- Two humps of disjoint supports: one of them vanishes. -/
theorem cosineHump_eq_zero_or (w' p' : ℝ) (hw : 0 < w) (hw' : 0 < w')
    (h : w + w' ≤ |p - p'|) (h' : |p - p'| ≤ 2 * π - (w + w')) (u : ℝ) :
    cosineHump w p u = 0 ∨ cosineHump w' p' u = 0 := by
  have hT := Real.two_pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u - k * (2 * π) ∈ Ico (p - π) (p + π) :=
    ⟨toIcoDiv hT (p - π) u, by
      have := toIcoMod_mem_Ico hT (p - π) u
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this
      rwa [show p + π = p - π + 2 * π by ring]⟩
  rw [← (cosineHump_spec w p).2.1.sub_int_mul_eq k, ← (cosineHump_spec w' p').2.1.sub_int_mul_eq k]
  set v := u - k * (2 * π)
  have hv : |v - p| ≤ π := abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
  rcases le_or_gt w |v - p| with hle | hlt
  · exact Or.inl (cosineHump_eq_zero hw hle (by linarith))
  · refine Or.inr (cosineHump_eq_zero hw' ?_ ?_)
    · linarith [abs_sub_le p v p', abs_sub_comm p v]
    · linarith [abs_sub_le v p p']

/-- The arc of the first height is apart from both dips and both arcs of the second. -/
theorem arc_eq_zero_or (u : ℝ) :
    (cosineHump (2 / 5) 2 u = 0 ∨ cosineHump (1 / 4) π u = 0) ∧
      (cosineHump (2 / 5) 2 u = 0 ∨ cosineHump (1 / 4) (3 / 4) u = 0) := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  constructor
  · refine cosineHump_eq_zero_or _ _ (by norm_num) (by norm_num) ?_ ?_ u
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · refine cosineHump_eq_zero_or _ _ (by norm_num) (by norm_num) ?_ ?_ u
    · norm_num
    · rw [abs_of_pos (by norm_num)]; linarith

/-- The derivatives of the first height and of the difference. -/
theorem deriv_productHeight (κ δ u : ℝ) :
    deriv (dippedHeight κ) u = 3 / 16 * deriv (cosineHump (2 / 5) 2) u -
        (1 / 8 + κ) * deriv (cosineHump (1 / 4) π) u ∧
      deriv (fun x => loweredHeight κ δ x - dippedHeight κ x) u =
        2 * δ * deriv (cosineHump (1 / 4) (3 / 4)) u -
          3 / 16 * deriv (cosineHump (2 / 5) 2) u := by
  have d : ∀ w p, HasDerivAt (cosineHump w p) (deriv (cosineHump w p) u) u := fun w p =>
    ((cosineHump_spec w p).1.differentiable (by simp) u).hasDerivAt
  refine ⟨((((d _ _).const_mul _).const_add _).sub ((d _ _).const_mul _)).deriv, ?_⟩
  rw [show (fun x => loweredHeight κ δ x - dippedHeight κ x) = fun x =>
      2 * δ * cosineHump (1 / 4) (3 / 4) x - 3 / 16 * cosineHump (2 / 5) 2 x + -δ from
    funext fun x => by simp only [loweredHeight, dippedHeight]; ring]
  exact ((((d _ _).const_mul _).sub ((d _ _).const_mul _)).add_const _).deriv

/-- A smooth nonnegative function has derivative zero at its zeros. -/
theorem deriv_cosineHump_of_eq_zero (h : cosineHump w p u = 0) :
    deriv (cosineHump w p) u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
    rw [h]
    exact ((cosineHump_spec w p).2.2 x).1)

/-- **The first curve crosses the meridian transversally.** -/
theorem dippedHeight_eq_zero (hκ : 0 ≤ κ) (h : dippedHeight κ u = 0) :
    deriv (dippedHeight κ) u ≠ 0 := by
  obtain ⟨b0, -⟩ := (cosineHump_spec (1 / 4) π).2.2 u
  have hb : cosineHump (1 / 4) π u = 0 := (arc_eq_zero_or u).1.resolve_left fun ha => by
    simp only [dippedHeight, ha] at h
    nlinarith
  have ha : cosineHump (2 / 5) 2 u = 2 / 3 := by
    simp only [dippedHeight, hb] at h
    linarith
  rw [(deriv_productHeight κ 0 u).1, deriv_cosineHump_of_eq_zero hb, mul_zero, sub_zero]
  exact mul_ne_zero (by norm_num) (deriv_cosineHump_ne (by norm_num)
    (by linarith [Real.pi_gt_three]) (by rw [ha]; norm_num) (by rw [ha]; norm_num))

/-- **The two curves cross transversally.** -/
theorem loweredHeight_eq_dippedHeight (hδ : 0 < δ)
    (h : loweredHeight κ δ u = dippedHeight κ u) :
    deriv (fun x => loweredHeight κ δ x - dippedHeight κ x) u ≠ 0 := by
  obtain ⟨a0, -⟩ := (cosineHump_spec (2 / 5) 2).2.2 u
  simp only [loweredHeight, dippedHeight] at h
  have ha : cosineHump (2 / 5) 2 u = 0 := (arc_eq_zero_or u).2.resolve_right fun hc => by
    rw [hc] at h
    linarith
  have hc : cosineHump (1 / 4) (3 / 4) u = 1 / 2 := by
    rw [ha] at h
    exact mul_left_cancel₀ (show (2 * δ : ℝ) ≠ 0 by linarith) (by linarith)
  rw [(deriv_productHeight κ δ u).2, deriv_cosineHump_of_eq_zero ha, mul_zero, sub_zero]
  exact mul_ne_zero (by linarith) (deriv_cosineHump_ne (by norm_num)
    (by linarith [Real.pi_gt_three]) (by rw [hc]; norm_num) (by rw [hc]; norm_num))

/-- **The rising zero of the first height**, past the place of the finger. -/
theorem exists_dippedHeight_zero (κ : ℝ) :
    ∃ x ∈ Ioo (8 / 5 : ℝ) 2, dippedHeight κ x = 0 ∧ 0 < deriv (dippedHeight κ) x ∧
      ∀ u ∈ Icc (-1 : ℝ) 2, u ≠ x → 0 < (u - x) * dippedHeight κ u := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  obtain ⟨x, hx, hxv, hd, hsign⟩ := exists_cosineHump_eq (w := 2 / 5) (p := 2) (by norm_num)
    (by linarith) (v := 2 / 3) ⟨by norm_num, by norm_num⟩
  have hb : ∀ u ∈ Icc (-1 : ℝ) 2, cosineHump (1 / 4) π u = 0 := fun u hu =>
    cosineHump_eq_zero (by norm_num) (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
      (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1])
  have hx' : x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hx.1], hx.2.le⟩
  refine ⟨x, ⟨by linarith [hx.1], hx.2⟩, ?_, ?_, fun u hu hne => ?_⟩
  · rw [dippedHeight, hb x hx', hxv]; ring
  · rw [(deriv_productHeight κ 0 x).1, deriv_cosineHump_of_eq_zero (hb x hx')]
    linarith
  · have := hsign u (by linarith [hu.1]) hu.2 hne
    rw [dippedHeight, hb u hu]
    nlinarith

/-- **The rising crossing of the two heights**, between the strands and the place of the
finger. -/
theorem exists_loweredHeight_crossing (κ : ℝ) (hδ : 0 < δ) :
    ∃ x ∈ Ioo (1 / 2 : ℝ) (3 / 4), loweredHeight κ δ x = dippedHeight κ x ∧
      0 < deriv (fun u => loweredHeight κ δ u - dippedHeight κ u) x ∧
      ∀ u ∈ Icc (-1 : ℝ) (3 / 4), u ≠ x →
        0 < (u - x) * (loweredHeight κ δ u - dippedHeight κ u) := by
  have hπ := Real.pi_gt_three
  obtain ⟨x, hx, hxv, hd, hsign⟩ := exists_cosineHump_eq (w := 1 / 4) (p := 3 / 4) (by norm_num)
    (by linarith) (v := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hval : ∀ u ∈ Icc (-1 : ℝ) (3 / 4), loweredHeight κ δ u - dippedHeight κ u =
      2 * δ * (cosineHump (1 / 4) (3 / 4) u - 1 / 2) := fun u hu => by
    obtain ⟨e₁, e₂⟩ := productHeight_of_le (κ := κ) (δ := δ) hu.1 (by linarith [hu.2])
    rw [e₁, e₂]
    ring
  have ha : cosineHump (2 / 5) 2 x = 0 := cosineHump_eq_zero (by norm_num)
    (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
    (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1])
  refine ⟨x, ⟨by linarith [hx.1], hx.2⟩, ?_, ?_, fun u hu hne => ?_⟩
  · rw [← sub_eq_zero, hval x ⟨by linarith [hx.1], hx.2.le⟩, hxv]; ring
  · rw [(deriv_productHeight κ δ x).2, deriv_cosineHump_of_eq_zero ha]
    linarith [mul_pos hδ hd]
  · rw [hval u hu, show (u - x) * (2 * δ * (cosineHump (1 / 4) (3 / 4) u - 1 / 2)) =
        2 * δ * ((u - x) * (cosineHump (1 / 4) (3 / 4) u - 1 / 2)) by ring]
    exact mul_pos (by linarith) (hsign u (by linarith [hu.1]) hu.2 hne)

end KnotFloer.SurgeryFormula

end
