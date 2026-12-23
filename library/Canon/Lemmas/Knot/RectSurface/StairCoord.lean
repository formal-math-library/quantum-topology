/-
One coordinate of a staircase.
-/
import Canon.Lemmas.Knot.RectSurface.StairWarp
import Canon.Lemmas.Analysis.Staircase

/-!
# One coordinate of a staircase

In a parameter with `2 m` steps the new coordinate `Knot.SpineModel.stairCoord` is constant,
equal to `X q`, on the step number `2 q + c` and moves monotonically from `X q` to `X (q + 1)` on
the step number `2 q + c + 1`.  A moving step at a marked window keeps the old function on the
window.  If the values are those of the old function at the middles of the constant steps, up to
a small error, the new function is close to the old one
(`Knot.SpineModel.IsStairValues.abs_stairCoord_sub_le`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- The step number `2 q + c + 1` has a marked window in its middle. -/
def IsBlend (S : ℤ → Prop) (m : ℕ) (c q : ℤ) : Prop :=
  ∃ n, S n ∧ 2 * q + c + 1 = n * m

/-- The part of a step on either side of a window of radius `w`. -/
def margin (w : ℝ) : ℝ := 1 / 2 - w / (2 * π)

open Classical in
/-- The staircase coordinate near the moving step number `2 q + c + 1`. -/
def coordPiece (S : ℤ → Prop) (m : ℕ) (w : ℝ) (c : ℤ) (ρ f : ℝ → ℝ) (X : ℤ → ℝ) (q : ℤ)
    (θ : ℝ) : ℝ :=
  if IsBlend S m c q then
    X q + Real.smoothTransition ((ρ θ - c - 2 * q - 1) / margin w) * (f θ - X q) +
      Real.smoothTransition ((ρ θ - c - 2 * q - 1 - (1 - margin w)) / margin w) *
        (X (q + 1) - f θ)
  else X q + (X (q + 1) - X q) * Real.smoothTransition (ρ θ - c - 2 * q - 1)

/-- The staircase coordinate made from `f` with the values `X`. -/
def stairCoord (S : ℤ → Prop) (m : ℕ) (w : ℝ) (c : ℤ) (ρ f : ℝ → ℝ) (X : ℤ → ℝ) (θ : ℝ) : ℝ :=
  coordPiece S m w c ρ f X ⌊(ρ θ - c) / 2⌋ θ

/-- Values for a staircase coordinate close to `f`. -/
structure IsStairValues (S : ℤ → Prop) (m : ℕ) (w : ℝ) (c : ℤ) (ρ f : ℝ → ℝ) (X : ℤ → ℝ)
    (η : ℝ) : Prop where
  warp : IsWarp S m w ρ
  marks : ∀ n, S (n + 2) ↔ S n
  odd : Odd (m : ℤ)
  width : 0 ≤ w
  width_lt : w < π
  err : 0 ≤ η
  smooth : ContDiff ℝ ∞ f
  periodic_f : Periodic f (2 * π)
  periodic_X : ∀ q, X (q + m) = X q
  ne : ∀ q, X (q + 1) ≠ X q
  blend : ∀ q, IsBlend S m c q →
    0 < (X (q + 1) - X q) * (f (invFun ρ (2 * q + c + 1)) - X q) ∧
      0 < (X (q + 1) - X q) * (X (q + 1) - f (invFun ρ (2 * q + c + 2))) ∧
        ∀ θ, ρ θ ∈ Icc (2 * q + c + 1 : ℝ) (2 * q + c + 2) →
          0 < (X (q + 1) - X q) * deriv f θ
  fixed : ∀ q n, S n → 2 * q + c = n * m → ∀ θ : ℝ, |θ - n * π| ≤ w → f θ = X q
  approx : ∀ q, |X q - f (invFun ρ (2 * q + c + 1 / 2))| ≤ η
  close : ∀ θ θ', θ ≤ θ' → ρ θ' - ρ θ ≤ 4 → (∀ q, IsBlend S m c q →
    ρ θ' ≤ 2 * q + c + 1 + margin w ∨ 2 * q + c + 2 - margin w ≤ ρ θ) → |f θ' - f θ| ≤ η

theorem isBlend_add {S : ℤ → Prop} (hS : ∀ n, S (n + 2) ↔ S n) (m : ℕ) (c q : ℤ) :
    IsBlend S m c (q + m) ↔ IsBlend S m c q := by
  constructor
  · rintro ⟨n, hn, e⟩
    exact ⟨n - 2, (iff_of_even_sub hS ⟨1, by ring⟩).1 hn, by linear_combination e⟩
  · rintro ⟨n, hn, e⟩
    exact ⟨n + 2, (hS n).2 hn, by linear_combination e⟩

namespace IsStairValues

variable {S : ℤ → Prop} {m : ℕ} {w : ℝ} {c : ℤ} {ρ f : ℝ → ℝ} {X : ℤ → ℝ} {η : ℝ} {q : ℤ} {θ : ℝ}

theorem margin_pos (h : IsStairValues S m w c ρ f X η) : 0 < margin w := by
  have : w / (2 * π) < 1 / 2 := (div_lt_iff₀ Real.two_pi_pos).2 (by linarith [h.width_lt])
  simp only [margin]
  linarith

theorem margin_le (h : IsStairValues S m w c ρ f X η) : margin w ≤ 1 / 2 := by
  have : 0 ≤ w / (2 * π) := div_nonneg h.width Real.two_pi_pos.le
  simp only [margin]
  linarith

theorem coordPiece_of_le (h : IsStairValues S m w c ρ f X η) (hθ : ρ θ ≤ 2 * q + c + 1) :
    coordPiece S m w c ρ f X q θ = X q := by
  have ha := h.margin_pos
  have ha' := h.margin_le
  simp only [coordPiece]
  split_ifs
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

theorem coordPiece_of_ge (h : IsStairValues S m w c ρ f X η) (hθ : 2 * q + c + 2 ≤ ρ θ) :
    coordPiece S m w c ρ f X q θ = X (q + 1) := by
  have ha := h.margin_pos
  have ha' := h.margin_le
  simp only [coordPiece]
  split_ifs
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

theorem stairCoord_eq (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Icc (2 * q + c : ℝ) (2 * q + c + 3)) :
    stairCoord S m w c ρ f X θ = coordPiece S m w c ρ f X q θ := by
  have hf : ⌊(ρ θ - c) / 2⌋ = q ∨ ⌊(ρ θ - c) / 2⌋ = q + 1 := by
    have h3 : q ≤ ⌊(ρ θ - c) / 2⌋ := Int.le_floor.2 (by linarith [hθ.1])
    have h4 : ⌊(ρ θ - c) / 2⌋ < q + 2 := Int.floor_lt.2 (by push_cast; linarith [hθ.2])
    omega
  rcases hf with hf | hf
  · simp only [stairCoord, hf]
  · have h5 : ((q + 1 : ℤ) : ℝ) ≤ (ρ θ - c) / 2 := by
      rw [← hf]
      exact Int.floor_le _
    push_cast at h5
    simp only [stairCoord, hf]
    rw [h.coordPiece_of_le (by push_cast; linarith [hθ.2]), h.coordPiece_of_ge (by linarith)]

/-- On the step number `2 q + c` the coordinate is constant. -/
theorem stairCoord_of_mem (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Icc (2 * q + c : ℝ) (2 * q + c + 1)) : stairCoord S m w c ρ f X θ = X q := by
  rw [h.stairCoord_eq ⟨hθ.1, by linarith [hθ.2]⟩, h.coordPiece_of_le hθ.2]

theorem contDiff_coordPiece (h : IsStairValues S m w c ρ f X η) (q : ℤ) :
    ContDiff ℝ ∞ (coordPiece S m w c ρ f X q) := by
  have hv : ContDiff ℝ ∞ fun θ => ρ θ - c - 2 * q - 1 :=
    ((h.warp.smooth.sub contDiff_const).sub contDiff_const).sub contDiff_const
  have hT : ∀ {e : ℝ → ℝ}, ContDiff ℝ ∞ e → ContDiff ℝ ∞ fun θ => Real.smoothTransition (e θ) :=
    fun he => Real.smoothTransition.contDiff.comp he
  unfold coordPiece
  split_ifs
  · exact (contDiff_const.add ((hT (hv.div_const _)).mul (h.smooth.sub contDiff_const))).add
      ((hT ((hv.sub contDiff_const).div_const _)).mul (contDiff_const.sub h.smooth))
  · exact contDiff_const.add (contDiff_const.mul (hT hv))

theorem eventuallyEq_coordPiece (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Ioo (2 * q + c : ℝ) (2 * q + c + 3)) :
    stairCoord S m w c ρ f X =ᶠ[𝓝 θ] coordPiece S m w c ρ f X q := by
  filter_upwards [h.warp.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hθ.1 hθ.2)]
    with t ht
  exact h.stairCoord_eq (Ioo_subset_Icc_self ht)

/-- The coordinate is smooth. -/
theorem contDiff_stairCoord (h : IsStairValues S m w c ρ f X η) :
    ContDiff ℝ ∞ (stairCoord S m w c ρ f X) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  refine (h.contDiff_coordPiece (⌈(ρ θ - c) / 2⌉ - 1)).contDiffAt.congr_of_eventuallyEq
    (h.eventuallyEq_coordPiece ⟨?_, ?_⟩)
  · have := Int.ceil_lt_add_one ((ρ θ - c) / 2)
    push_cast
    linarith
  · have := Int.le_ceil ((ρ θ - c) / 2)
    push_cast
    linarith

/-- The coordinate is periodic. -/
theorem periodic_stairCoord (h : IsStairValues S m w c ρ f X η) :
    Periodic (stairCoord S m w c ρ f X) (2 * π) := fun θ => by
  have hfl : ⌊(ρ (θ + 2 * π) - c) / 2⌋ = ⌊(ρ θ - c) / 2⌋ + m := by
    rw [h.warp.period, show (ρ θ + 2 * (m : ℝ) - c) / 2 = (ρ θ - c) / 2 + ((m : ℤ) : ℝ) by
      push_cast; ring, Int.floor_add_intCast]
  have hv : ρ (θ + 2 * π) - c - 2 * ((⌊(ρ θ - c) / 2⌋ + m : ℤ) : ℝ) - 1 =
      ρ θ - c - 2 * (⌊(ρ θ - c) / 2⌋ : ℝ) - 1 := by
    rw [h.warp.period]
    push_cast
    ring
  simp only [stairCoord]
  rw [hfl]
  by_cases hb : IsBlend S m c ⌊(ρ θ - c) / 2⌋
  · simp only [coordPiece, if_pos hb, if_pos ((isBlend_add h.marks m c _).2 hb), hv, h.periodic_f θ,
      h.periodic_X, add_right_comm _ (m : ℤ) 1]
  · simp only [coordPiece, if_neg hb, if_neg fun hb' => hb ((isBlend_add h.marks m c _).1 hb'), hv,
      h.periodic_X, add_right_comm _ (m : ℤ) 1]

/-- Two constant steps lie on either side of a moving one. -/
theorem exists_step (c : ℤ) (ρ : ℝ → ℝ) (θ : ℝ) :
    ∃ q : ℤ, ρ θ ∈ Icc (2 * q + c : ℝ) (2 * q + c + 1) ∨
      ρ θ ∈ Ioo (2 * q + c + 1 : ℝ) (2 * q + c + 2) := by
  refine ⟨⌊(ρ θ - c) / 2⌋, ?_⟩
  have h1 := Int.floor_le ((ρ θ - c) / 2)
  have h2 := Int.lt_floor_add_one ((ρ θ - c) / 2)
  rcases le_or_gt (ρ θ) (2 * (⌊(ρ θ - c) / 2⌋ : ℝ) + c + 1) with h3 | h3
  · exact Or.inl ⟨by linarith, h3⟩
  · exact Or.inr ⟨h3, by linarith⟩

theorem deriv_stairCoord_of_mem (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Icc (2 * q + c : ℝ) (2 * q + c + 1)) :
    deriv (stairCoord S m w c ρ f X) θ = 0 := by
  set J := Icc (invFun ρ (2 * q + c)) (invFun ρ (2 * q + c + 1)) with hJ
  have hlt : invFun ρ (2 * q + c : ℝ) < invFun ρ (2 * q + c + 1) := by
    rw [h.warp.invFun_lt, h.warp.apply_invFun]
    linarith
  have hθJ : θ ∈ J := ⟨h.warp.invFun_le.2 hθ.1, h.warp.le_invFun.2 hθ.2⟩
  have hmem : ∀ s ∈ J, stairCoord S m w c ρ f X s = X q := fun s hs =>
    h.stairCoord_of_mem ⟨h.warp.invFun_le.1 hs.1, h.warp.le_invFun.1 hs.2⟩
  exact (uniqueDiffOn_Icc hlt θ hθJ).eq_deriv _
    (h.contDiff_stairCoord.differentiable (by simp) θ).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const θ J (X q)).congr hmem (hmem θ hθJ))

theorem lt_apply_of_mem (h : IsStairValues S m w c ρ f X η) (hb : IsBlend S m c q)
    (hθ : ρ θ ∈ Icc (2 * q + c + 1 : ℝ) (2 * q + c + 2)) :
    0 < (X (q + 1) - X q) * (f θ - X q) ∧ 0 < (X (q + 1) - X q) * (X (q + 1) - f θ) := by
  obtain ⟨h1, h2, h3⟩ := h.blend q hb
  set Δ := X (q + 1) - X q with hΔ
  set J := Icc (invFun ρ (2 * q + c + 1)) (invFun ρ (2 * q + c + 2)) with hJ
  have hd : Differentiable ℝ f := h.smooth.differentiable (by simp)
  have hmono : StrictMonoOn (fun t => Δ * f t) J := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_const.mul h.smooth.continuous).continuousOn) fun t ht => ?_
    simp only [interior_Icc] at ht
    rw [deriv_const_mul_field']
    exact h3 t ⟨(h.warp.invFun_lt.1 ht.1).le, (h.warp.lt_invFun.1 ht.2).le⟩
  have hle : invFun ρ (2 * q + c + 1 : ℝ) ≤ invFun ρ (2 * q + c + 2) := by
    rw [h.warp.invFun_le, h.warp.apply_invFun]
    linarith
  have hθJ : θ ∈ J := ⟨h.warp.invFun_le.2 hθ.1, h.warp.le_invFun.2 hθ.2⟩
  constructor
  · have := hmono.monotoneOn (left_mem_Icc.2 hle) hθJ hθJ.1
    nlinarith
  · have := hmono.monotoneOn hθJ (right_mem_Icc.2 hle) hθJ.2
    nlinarith

/-- On the step number `2 q + c + 1` the coordinate moves strictly towards the next value. -/
theorem mul_deriv_stairCoord_pos (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Ioo (2 * q + c + 1 : ℝ) (2 * q + c + 2)) :
    0 < (X (q + 1) - X q) * deriv (stairCoord S m w c ρ f X) θ := by
  have ha := h.margin_pos
  have ha' := h.margin_le
  rw [(h.eventuallyEq_coordPiece (q := q) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).deriv_eq]
  set Δ := X (q + 1) - X q with hΔ
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.2 (h.ne q)
  set v := ρ θ - c - 2 * q - 1 with hv
  have hv0 : 0 < v := by rw [hv]; linarith [hθ.1]
  have hv1 : v < 1 := by rw [hv]; linarith [hθ.2]
  have hρ := h.warp.deriv_pos θ
  have hdv : HasDerivAt (fun t => ρ t - c - 2 * q - 1) (deriv ρ θ) θ :=
    ((((h.warp.smooth.differentiable (by simp)) θ).hasDerivAt.sub_const _).sub_const _).sub_const _
  have hT : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hT0 : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x =>
    Real.smoothTransition.monotone.deriv_nonneg
  by_cases hb : IsBlend S m c q
  swap
  · have e : coordPiece S m w c ρ f X q =
        fun t => X q + Δ * Real.smoothTransition (ρ t - c - 2 * q - 1) := by
      funext t
      simp only [coordPiece, if_neg hb, hΔ]
    have hd := (((hT v).comp θ hdv).const_mul Δ).const_add (X q)
    simp only [Function.comp_def] at hd
    rw [e, hd.deriv]
    nlinarith [mul_pos (mul_self_pos.2 hΔ0)
      (mul_pos (Real.deriv_smoothTransition_pos hv0 hv1) hρ)]
  obtain ⟨hl, hr⟩ := h.lt_apply_of_mem hb (Ioo_subset_Icc_self hθ)
  have hf' := (h.blend q hb).2.2 θ (Ioo_subset_Icc_self hθ)
  set a := margin w with hadef
  set TL := Real.smoothTransition (v / a) with hTL
  set TR := Real.smoothTransition ((v - (1 - a)) / a) with hTR
  set dL := deriv Real.smoothTransition (v / a) * (deriv ρ θ / a) with hdL
  set dR := deriv Real.smoothTransition ((v - (1 - a)) / a) * (deriv ρ θ / a) with hdR
  have e : coordPiece S m w c ρ f X q = fun t => X q +
      Real.smoothTransition ((ρ t - c - 2 * q - 1) / a) * (f t - X q) +
        Real.smoothTransition ((ρ t - c - 2 * q - 1 - (1 - a)) / a) * (X (q + 1) - f t) := by
    funext t
    simp only [coordPiece, if_pos hb, hadef]
  have hdf := ((h.smooth.differentiable (by simp)) θ).hasDerivAt
  have hd := ((((hT (v / a)).comp θ (hdv.div_const a)).mul (hdf.sub_const (X q))).const_add
    (X q)).add (((hT ((v - (1 - a)) / a)).comp θ ((hdv.sub_const (1 - a)).div_const a)).mul
      (hdf.const_sub (X (q + 1))))
  rw [e, HasDerivAt.deriv (show HasDerivAt (fun t => X q +
    Real.smoothTransition ((ρ t - c - 2 * q - 1) / a) * (f t - X q) +
      Real.smoothTransition ((ρ t - c - 2 * q - 1 - (1 - a)) / a) * (X (q + 1) - f t)) _ θ from hd)]
  simp only [Function.comp_apply]
  rw [← hv, ← hTL, ← hTR, ← hdL, ← hdR]
  have hLR : TR ≤ TL := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hL0 : 0 ≤ dL := mul_nonneg (hT0 _) (div_nonneg hρ.le ha.le)
  have hR0 : 0 ≤ dR := mul_nonneg (hT0 _) (div_nonneg hρ.le ha.le)
  have key : 0 < dL * (Δ * (f θ - X q)) + dR * (Δ * (X (q + 1) - f θ)) +
      (TL - TR) * (Δ * deriv f θ) := by
    rcases lt_or_ge v a with hva | hva
    · have : 0 < dL := mul_pos (Real.deriv_smoothTransition_pos (div_pos hv0 ha)
        ((div_lt_one ha).2 hva)) (div_pos hρ ha)
      nlinarith [mul_nonneg hR0 hr.le, mul_nonneg (sub_nonneg.2 hLR) hf'.le, mul_pos this hl]
    rcases le_or_gt v (1 - a) with hvb | hvb
    · have h1 : TL = 1 := Real.smoothTransition.one_of_one_le ((one_le_div ha).2 hva)
      have h2 : TR = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
      nlinarith [mul_nonneg hR0 hr.le, mul_nonneg hL0 hl.le]
    · have : 0 < dR := mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith) ha)
        ((div_lt_one ha).2 (by linarith))) (div_pos hρ ha)
      nlinarith [mul_nonneg hL0 hl.le, mul_nonneg (sub_nonneg.2 hLR) hf'.le, mul_pos this hr]
  linear_combination key

/-- The derivative has the sign of the differences of the values that are passed. -/
theorem mul_deriv_stairCoord_nonneg (h : IsStairValues S m w c ρ f X η) {s : ℝ}
    (hs : ∀ q : ℤ, ρ θ ∈ Ioo (2 * q + c + 1 : ℝ) (2 * q + c + 2) → 0 < s * (X (q + 1) - X q)) :
    0 ≤ s * deriv (stairCoord S m w c ρ f X) θ := by
  obtain ⟨q, hq | hq⟩ := exists_step c ρ θ
  · rw [h.deriv_stairCoord_of_mem hq, mul_zero]
  · have h1 := h.mul_deriv_stairCoord_pos hq
    have h2 := hs q hq
    have h3 := mul_pos h1 h2
    have h4 : 0 < (X (q + 1) - X q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (h.ne q))
    by_contra hneg
    nlinarith [mul_neg_of_pos_of_neg h4 (not_le.1 hneg)]

theorem exists_blend_or_fixed (m : ℕ) (c n : ℤ) :
    (∃ q : ℤ, 2 * q + c + 1 = n * m) ∨ ∃ q : ℤ, 2 * q + c = n * m := by
  rcases Int.even_or_odd' (n * m - c) with ⟨q, hq | hq⟩
  · exact Or.inr ⟨q, by linarith⟩
  · exact Or.inl ⟨q, by linarith⟩

/-- On the marked windows the coordinate is the old function. -/
theorem stairCoord_of_window (h : IsStairValues S m w c ρ f X η) {n : ℤ} (hn : S n)
    (hθ : |θ - n * π| ≤ w) : stairCoord S m w c ρ f X θ = f θ := by
  have ha := h.margin_pos
  have hu := h.warp.window n hn θ hθ
  have hd : |(θ - n * π) / (2 * π)| ≤ 1 / 2 - margin w := by
    rw [margin, sub_sub_cancel, abs_div, abs_of_pos Real.two_pi_pos]
    exact div_le_div_of_nonneg_right hθ Real.two_pi_pos.le
  rw [abs_le] at hd
  rcases exists_blend_or_fixed m c n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have e : ((n : ℝ) * m) = 2 * q + c + 1 := by exact_mod_cast hq.symm
    rw [h.stairCoord_eq (q := q) ⟨by linarith, by linarith⟩, coordPiece,
      if_pos ⟨n, hn, hq⟩, Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith)),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)]
    ring
  · have e : ((n : ℝ) * m) = 2 * q + c := by exact_mod_cast hq.symm
    rw [h.stairCoord_of_mem (q := q) ⟨by linarith, by linarith⟩, h.fixed q n hn hq θ hθ]

theorem abs_sub_le_left (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Icc (2 * q + c : ℝ) (2 * q + c + 2))
    (hb : IsBlend S m c q → ρ θ ≤ 2 * q + c + 1 + margin w) : |X q - f θ| ≤ 2 * η := by
  have ha := h.margin_pos
  have ha' := h.margin_le
  set p := invFun ρ (2 * q + c + 1 / 2 : ℝ) with hp
  have hρp : ρ p = 2 * q + c + 1 / 2 := h.warp.apply_invFun _
  have key : |f θ - f p| ≤ η := by
    have hav : ∀ lo hi : ℝ, 2 * q + c ≤ lo → hi ≤ max (ρ θ) (2 * q + c + 1 / 2) →
        ∀ q', IsBlend S m c q' →
          hi ≤ 2 * q' + c + 1 + margin w ∨ 2 * q' + c + 2 - margin w ≤ lo := by
      intro lo hi hlo hhi q' hq'
      rcases lt_trichotomy q' q with hlt | rfl | hlt
      · right
        have : (q' : ℝ) + 1 ≤ q := by exact_mod_cast hlt
        linarith
      · left
        have := hb hq'
        rcases max_cases (ρ θ) (2 * q' + c + 1 / 2 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      · left
        have : (q : ℝ) + 1 ≤ q' := by exact_mod_cast hlt
        rcases max_cases (ρ θ) (2 * q + c + 1 / 2 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          linarith [hθ.2]
    rcases le_total p θ with hle | hle
    · exact h.close p θ hle (by linarith [hθ.2]) fun q' hq' =>
        hav (ρ p) (ρ θ) (by linarith) (le_max_left _ _) q' hq'
    · rw [abs_sub_comm]
      exact h.close θ p hle (by linarith [hθ.1]) fun q' hq' =>
        hav (ρ θ) (ρ p) hθ.1 (hρp.le.trans (le_max_right _ _)) q' hq'
  calc |X q - f θ| = |(X q - f p) - (f θ - f p)| := by ring_nf
    _ ≤ |X q - f p| + |f θ - f p| := abs_sub _ _
    _ ≤ 2 * η := by linarith [h.approx q]

theorem abs_sub_le_right (h : IsStairValues S m w c ρ f X η)
    (hθ : ρ θ ∈ Icc (2 * q + c + 1 : ℝ) (2 * q + c + 3))
    (hb : IsBlend S m c q → 2 * q + c + 2 - margin w ≤ ρ θ) : |X (q + 1) - f θ| ≤ 2 * η := by
  have ha := h.margin_pos
  have ha' := h.margin_le
  set p := invFun ρ (2 * q + c + 5 / 2 : ℝ) with hp
  have hρp : ρ p = 2 * q + c + 5 / 2 := h.warp.apply_invFun _
  have happ : |X (q + 1) - f p| ≤ η := by
    have := h.approx (q + 1)
    push_cast at this
    rwa [show 2 * ((q : ℝ) + 1) + c + 1 / 2 = 2 * q + c + 5 / 2 by ring] at this
  have key : |f θ - f p| ≤ η := by
    have hav : ∀ lo hi : ℝ, hi ≤ 2 * q + c + 3 → min (ρ θ) (2 * q + c + 5 / 2) ≤ lo →
        ∀ q', IsBlend S m c q' →
          hi ≤ 2 * q' + c + 1 + margin w ∨ 2 * q' + c + 2 - margin w ≤ lo := by
      intro lo hi hhi hlo q' hq'
      rcases lt_trichotomy q' q with hlt | rfl | hlt
      · right
        have : (q' : ℝ) + 1 ≤ q := by exact_mod_cast hlt
        rcases min_cases (ρ θ) (2 * q + c + 5 / 2 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [hθ.1]
      · right
        have := hb hq'
        rcases min_cases (ρ θ) (2 * q' + c + 5 / 2 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      · left
        have : (q : ℝ) + 1 ≤ q' := by exact_mod_cast hlt
        linarith
    rcases le_total p θ with hle | hle
    · exact h.close p θ hle (by linarith [hθ.2]) fun q' hq' =>
        hav (ρ p) (ρ θ) hθ.2 ((min_le_right _ _).trans hρp.ge) q' hq'
    · rw [abs_sub_comm]
      exact h.close θ p hle (by linarith [hθ.1]) fun q' hq' =>
        hav (ρ θ) (ρ p) (by linarith) (min_le_left _ _) q' hq'
  calc |X (q + 1) - f θ| = |(X (q + 1) - f p) - (f θ - f p)| := by ring_nf
    _ ≤ |X (q + 1) - f p| + |f θ - f p| := abs_sub _ _
    _ ≤ 2 * η := by linarith

/-- The new coordinate is close to the old one. -/
theorem abs_stairCoord_sub_le (h : IsStairValues S m w c ρ f X η) (θ : ℝ) :
    |stairCoord S m w c ρ f X θ - f θ| ≤ 4 * η := by
  have hη := h.err
  have ha := h.margin_pos
  have ha' := h.margin_le
  obtain ⟨q, hq | hq⟩ := exists_step c ρ θ
  · rw [h.stairCoord_of_mem hq]
    linarith [h.abs_sub_le_left ⟨hq.1, by linarith [hq.2]⟩ fun _ => by linarith [hq.2]]
  rw [h.stairCoord_eq (q := q) ⟨by linarith [hq.1], by linarith [hq.2]⟩, coordPiece]
  set v := ρ θ - c - 2 * q - 1 with hv
  have conv : ∀ {T z B : ℝ}, 0 ≤ T → T ≤ 1 → 0 ≤ B → (T ≠ 0 → |z| ≤ B) → |T * z| ≤ B := by
    intro T z B h0 h1 hB hz
    rcases eq_or_ne T 0 with rfl | hT
    · simpa using hB
    · rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg z, hz hT]
  split_ifs with hb
  · set TL := Real.smoothTransition (v / margin w) with hTL
    set TR := Real.smoothTransition ((v - (1 - margin w)) / margin w) with hTR
    have e : X q + TL * (f θ - X q) + TR * (X (q + 1) - f θ) - f θ =
        (1 - TL) * (X q - f θ) + TR * (X (q + 1) - f θ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(1 - TL) * (X q - f θ)| ≤ 2 * η :=
      conv (sub_nonneg.2 (Real.smoothTransition.le_one _))
        (by linarith [Real.smoothTransition.nonneg (v / margin w)]) (by linarith) fun hne =>
          h.abs_sub_le_left ⟨by linarith [hq.1], hq.2.le⟩ fun _ => by
            by_contra hc
            exact hne (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
              ((one_le_div ha).2 (by rw [hv]; linarith))).symm)
    have h2 : |TR * (X (q + 1) - f θ)| ≤ 2 * η :=
      conv (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (by linarith)
        fun hne => h.abs_sub_le_right ⟨hq.1.le, by linarith [hq.2]⟩ fun _ => by
            by_contra hc
            exact hne (Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by rw [hv]; linarith) ha.le))
    linarith
  · set T := Real.smoothTransition v with hT
    rw [show X q + (X (q + 1) - X q) * T - f θ = (1 - T) * (X q - f θ) + T * (X (q + 1) - f θ) by
      ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(1 - T) * (X q - f θ)| ≤ 2 * η :=
      conv (sub_nonneg.2 (Real.smoothTransition.le_one _))
        (by linarith [Real.smoothTransition.nonneg v]) (by linarith) fun _ =>
          h.abs_sub_le_left ⟨by linarith [hq.1], hq.2.le⟩ fun hb' => absurd hb' hb
    have h2 : |T * (X (q + 1) - f θ)| ≤ 2 * η :=
      conv (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (by linarith)
        fun _ => h.abs_sub_le_right ⟨hq.1.le, by linarith [hq.2]⟩ fun hb' => absurd hb' hb
    linarith

end IsStairValues

end Knot.SpineModel

end
