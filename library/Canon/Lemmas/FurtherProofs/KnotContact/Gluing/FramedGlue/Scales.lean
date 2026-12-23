/-
The marked points of pieces that are glued, and their scales and weights.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Nest
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Scales and weights of glued pieces

The marked points of a glued piece are those of the first piece and, at small scales about some of
them, those of the others.  So its scale is comparable to that of the first piece away from these
points, and near each of them to that of the piece there; and so are the weights.

## Main definition

* `KnotContact.Gluing.IsSmallScale C r Λ l`: the half circle of radius `√l` lies between those of
  radius `C * l` and `r`, with room for the factor `exp Λ`.

## Main results

* `KnotContact.Gluing.IsNest.scale_outer`, `KnotContact.Gluing.IsNest.scale_inner`: the scales.
* `KnotContact.Gluing.compare_endWeight`: the weights are comparable where the scales are.
* `KnotContact.Gluing.isWeight_glue`: the weight of a glued piece.
-/

open Set

namespace KnotContact.Gluing

open Compactness (Target)
open ScaledHalfPlane (IsMarking IsWeight scale scale_le_mul_scale scale_pos)

section Weight

variable {X X' : Finset ℂ} {δ δ' K B δ₁ δ₂ : ℝ} {z : ℂ}

private theorem endWeight_le (hX : 0 < scale X z) (hX' : 0 < scale X' z) (hK : 0 < K) (hδ : 0 ≤ δ)
    (h : scale X z ≤ K * scale X' z) (hd : (1 + ‖z‖ ^ 2) ^ δ₂ ≤ B * (1 + ‖z‖ ^ 2) ^ δ₁) :
    endWeight X' δ δ₂ z ≤ K ^ δ * B * endWeight X δ δ₁ z := by
  have h₁ := Real.rpow_le_rpow_of_nonpos hX h (neg_nonpos.2 hδ)
  rw [Real.mul_rpow hK.le hX'.le, Real.rpow_neg hK.le, inv_mul_le_iff₀ (by positivity)] at h₁
  rw [endWeight, endWeight, mul_mul_mul_comm]
  exact mul_le_mul h₁ hd (by positivity) (by positivity)

/-- Where the scales for two sets of marked points are comparable, so are the weights. -/
theorem compare_endWeight (hX : X.Nonempty) (hX' : X'.Nonempty) (hz : z ∉ X) (hz' : z ∉ X')
    (hδ : 0 ≤ δ) (hK : 1 ≤ K) (hB : 1 ≤ B) (h : scale X z ≤ K * scale X' z)
    (h' : scale X' z ≤ K * scale X z) (hd : (1 + ‖z‖ ^ 2) ^ δ₂ ≤ B * (1 + ‖z‖ ^ 2) ^ δ₁)
    (hd' : (1 + ‖z‖ ^ 2) ^ δ₁ ≤ B * (1 + ‖z‖ ^ 2) ^ δ₂) :
    scale X z ≤ K * (K ^ δ * B) * scale X' z ∧ scale X' z ≤ K * (K ^ δ * B) * scale X z ∧
      endWeight X' δ δ₂ z ≤ K * (K ^ δ * B) * endWeight X δ δ₁ z ∧
      endWeight X δ δ₁ z ≤ K * (K ^ δ * B) * endWeight X' δ δ₂ z := by
  have h₁ := scale_pos hX hz
  have h₂ := scale_pos hX' hz'
  have hK0 := zero_lt_one.trans_le hK
  have h₃ : 1 ≤ K ^ δ * B := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK hδ) hB
  have h₄ : K ≤ K * (K ^ δ * B) := le_mul_of_one_le_right hK0.le h₃
  have h₅ : K ^ δ * B ≤ K * (K ^ δ * B) := le_mul_of_one_le_left (zero_le_one.trans h₃) hK
  refine ⟨h.trans (mul_le_mul_of_nonneg_right h₄ h₂.le),
    h'.trans (mul_le_mul_of_nonneg_right h₄ h₁.le), (endWeight_le h₁ h₂ hK0 hδ h hd).trans
      (mul_le_mul_of_nonneg_right h₅ ?_), (endWeight_le h₂ h₁ hK0 hδ h' hd').trans
        (mul_le_mul_of_nonneg_right h₅ ?_)⟩ <;> rw [endWeight] <;> positivity

/-- Powers of bounded numbers are bounded. -/
theorem rpow_le_rpow_abs {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (δ' : ℝ) :
    a ^ δ' ≤ b ^ |δ'| ∧ 1 ≤ b ^ |δ'| * a ^ δ' := by
  have ha0 := zero_lt_one.trans_le ha
  have h₁ (s : ℝ) (hs : |s| = |δ'|) : a ^ s ≤ b ^ |δ'| :=
    (Real.rpow_le_rpow_of_exponent_le ha (hs ▸ le_abs_self s)).trans
      (Real.rpow_le_rpow ha0.le hb (abs_nonneg _))
  refine ⟨h₁ _ rfl, ?_⟩
  have h₂ := h₁ (-δ') (abs_neg δ')
  rwa [Real.rpow_neg ha0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos ha0 _)] at h₂

/-- The weight of a piece at another scale. -/
theorem placed_endWeight (X : Finset ℂ) (δ : ℝ) {l : ℝ} (hl : 0 < l) (a : ℝ) (z : ℂ) :
    (l ^ δ)⁻¹ * endWeight X δ 0 ((z - a) / l) =
      endWeight (X.image fun b : ℂ => l * b + a) δ 0 z := by
  have h : 0 ≤ scale X ((z - a) / l) := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [endWeight, endWeight, ScaledHalfPlane.scale_image_eq hl, Real.mul_rpow hl.le h,
    Real.rpow_neg hl.le, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]

end Weight

section SmallScale

variable {C r Λ l : ℝ}

/-- The scale `l` is small: the half circle of radius `√l` lies between those of radius `C * l` and
`r`, with room for the factor `exp Λ`. -/
structure IsSmallScale (C r Λ l : ℝ) : Prop where
  pos : 0 < l
  le_one : l ≤ 1
  le_outer : 2 * (C * l) ≤ Real.exp (-Λ) * √l
  inner_le : Real.exp Λ * √l ≤ r / 2

theorem exists_isSmallScale (C Λ : ℝ) (hr : 0 < r) :
    ∃ l₀ > 0, ∀ l, 0 < l → l < l₀ → IsSmallScale C r Λ l := by
  have h₁ : 0 < min 1 (min (Real.exp (-Λ) / (2 * (|C| + 1))) (r / 2 / Real.exp Λ)) := by positivity
  refine ⟨_, pow_pos h₁ 2, fun l hl h => ?_⟩
  have h₂ := (Real.sqrt_lt' h₁).2 h
  have h₃ := Real.sqrt_pos.2 hl
  obtain ⟨h₄, h₅⟩ := lt_min_iff.1 h₂
  obtain ⟨h₅, h₆⟩ := lt_min_iff.1 h₅
  rw [lt_div_iff₀ (by positivity)] at h₅ h₆
  have h₇ := Real.sq_sqrt hl.le
  refine ⟨hl, by nlinarith, ?_, by linarith⟩
  have h₈ : C * l ≤ (|C| + 1) * l := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hl.le
  have h₉ : √l * (2 * (|C| + 1)) * √l = 2 * ((|C| + 1) * l) := by
    linear_combination 2 * (|C| + 1) * h₇
  linarith [mul_lt_mul_of_pos_right h₅ h₃]

theorem exp_neg_mul_sqrt_le (hΛ : 0 ≤ Λ) (l : ℝ) : Real.exp (-Λ) * √l ≤ Real.exp Λ * √l :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_nonneg _)

namespace IsSmallScale

variable (h : IsSmallScale C r Λ l)

include h

theorem norm_mul_le {ζ : ℂ} (hζ : √l * ‖ζ‖ < Real.exp Λ) : l * ‖ζ‖ ≤ r / 2 := by
  rw [← Real.mul_self_sqrt h.pos.le, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hζ.le (Real.sqrt_nonneg _)).trans ?_
  rw [mul_comm]
  exact h.inner_le

theorem outer_le (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) : Real.exp (-Λ) * √l ≤ r := by
  linarith [h.inner_le, exp_neg_mul_sqrt_le hΛ l]

theorem two_mul_le (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) : 2 * (C * l) ≤ r :=
  h.le_outer.trans (h.outer_le hΛ hr)

theorem le_norm_div {z : ℂ} (hz : Real.exp (-Λ) * √l ≤ ‖z‖) : C ≤ ‖z / l‖ := by
  rw [norm_div, Complex.norm_of_nonneg h.pos.le, le_div_iff₀ h.pos]
  linarith [h.le_outer, norm_nonneg z]

theorem sqrt_mul_lt (hΛ : 0 ≤ Λ) : √l * C < Real.exp Λ := by
  have h₁ := Real.sqrt_pos.2 h.pos
  refine lt_of_mul_lt_mul_left ?_ h₁.le
  rw [← mul_assoc, Real.mul_self_sqrt h.pos.le]
  linarith [h.le_outer, mul_comm l C, mul_comm √l (Real.exp Λ), exp_neg_mul_sqrt_le hΛ l,
    mul_pos (Real.exp_pos Λ) h₁]

end IsSmallScale

end SmallScale

variable {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*} {P₀ : Piece U Q}
  {P : ∀ i, Piece (U' i) (Q' i)} {x lam : ι → ℝ} {r C Λ δ δ' : ℝ} {T : Target} {u : ℂ → Phase}
  {z : ℂ}

namespace Piece

theorem mem_marks_glue {a : ℂ} : a ∈ (P₀.glue P x lam δ T u).marks ↔
    (a ∈ P₀.marks ∧ ∀ i, a ≠ x i) ∨ ∃ i, a ∈ (P i).marks.image fun a : ℂ => lam i * a + x i := by
  simp only [Piece.glue, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_biUnion, not_exists, eq_comm]

theorem nonempty_marks_glue (hP₀ : P₀.marks.Nonempty) (hP : ∀ i, (P i).marks.Nonempty) :
    (P₀.glue P x lam δ T u).marks.Nonempty := by
  obtain ⟨a, ha⟩ := hP₀
  by_cases h₁ : ∃ i, a = x i
  · obtain ⟨i, rfl⟩ := h₁
    obtain ⟨b, hb⟩ := (hP i).image fun a : ℂ => lam i * a + x i
    exact ⟨b, mem_marks_glue.2 (.inr ⟨i, hb⟩)⟩
  · exact ⟨a, mem_marks_glue.2 (.inl ⟨ha, not_exists.1 h₁⟩)⟩

theorem card_marks_glue_le {n : ℕ} (h₀ : P₀.marks.card ≤ n) (h : ∀ i, (P i).marks.card ≤ n) :
    (P₀.glue P x lam δ T u).marks.card ≤ n + Fintype.card ι * n :=
  (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_le_card Finset.sdiff_subset).trans h₀)
    (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => Finset.card_image_le.trans (h i)))

theorem isMarking_glue (h₀ : IsMarking P₀.marks) (h : ∀ i, IsMarking (P i).marks)
    (hl : ∀ i, 0 < lam i) : IsMarking (P₀.glue P x lam δ T u).marks := by
  refine ⟨nonempty_marks_glue h₀.1 fun i => (h i).1, fun a ha => ?_⟩
  obtain ha | ⟨i, ha⟩ := mem_marks_glue.1 ha
  · exact h₀.2 a ha.1
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    simpa using mul_nonpos_of_nonneg_of_nonpos (hl i).le ((h i).2 b hb)

end Piece

namespace IsNest

omit [Fintype ι] in
theorem norm_sub_le (h : IsNest P₀ P x r C) {i : ι} (hl : 0 < lam i) {a : ℂ}
    (ha : a ∈ (P i).marks.image fun a : ℂ => lam i * a + x i) : ‖a - x i‖ ≤ C * lam i := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg hl.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.norm_le_marks i b hb) hl.le

/-- Away from the points `x i` the scales of the glued piece and of the first one are comparable. -/
theorem scale_outer (h : IsNest P₀ P x r C) (hl : ∀ i, 0 < lam i) (hP₀ : P₀.marks.Nonempty)
    (hP : ∀ i, (P i).marks.Nonempty) (hz : z ∉ P₀.marks)
    (hz' : z ∉ (P₀.glue P x lam δ T u).marks) (hzx : ∀ i, 2 * (C * lam i) ≤ ‖z - x i‖) :
    scale (P₀.glue P x lam δ T u).marks z ≤ 2 * √P₀.marks.card * scale P₀.marks z ∧
      scale P₀.marks z ≤
        2 * √(P₀.glue P x lam δ T u).marks.card * scale (P₀.glue P x lam δ T u).marks z := by
  have key (i : ι) {a : ℂ} (ha : a ∈ (P i).marks.image fun a : ℂ => lam i * a + x i) :
      ‖z - a‖ ≤ 2 * ‖z - x i‖ ∧ ‖z - x i‖ ≤ 2 * ‖z - a‖ := by
    have h₁ := h.norm_sub_le (hl i) ha
    have h₂ := norm_sub_le_norm_sub_add_norm_sub z (x i) a
    have h₃ := norm_sub_le_norm_sub_add_norm_sub z a (x i)
    rw [norm_sub_rev (x i : ℂ) a] at h₂
    exact ⟨by linarith [hzx i], by linarith [hzx i]⟩
  refine ⟨scale_le_mul_scale hP₀ hz hz' zero_le_two fun a ha => ?_,
    scale_le_mul_scale (Piece.nonempty_marks_glue hP₀ hP) hz' hz zero_le_two fun a ha => ?_⟩
  · by_cases h₁ : ∃ i, a = x i
    · obtain ⟨i, rfl⟩ := h₁
      obtain ⟨b, hb⟩ := (hP i).image fun a : ℂ => lam i * a + x i
      exact ⟨b, Piece.mem_marks_glue.2 (.inr ⟨i, hb⟩), (key i hb).1⟩
    · exact ⟨a, Piece.mem_marks_glue.2 (.inl ⟨ha, not_exists.1 h₁⟩),
        le_mul_of_one_le_left (norm_nonneg _) one_le_two⟩
  · obtain ha | ⟨i, ha⟩ := Piece.mem_marks_glue.1 ha
    · exact ⟨a, ha.1, le_mul_of_one_le_left (norm_nonneg _) one_le_two⟩
    · exact ⟨x i, h.mem i, (key i ha).2⟩

/-- The marked points of the glued piece near `x i` are those of `P i`. -/
theorem le_norm_sub (h : IsNest P₀ P x r C) (hr : 0 ≤ r)
    (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r) {i : ι} {a : ℂ}
    (ha : a ∈ (P₀.glue P x lam δ T u).marks)
    (ha' : a ∉ (P i).marks.image fun a : ℂ => lam i * a + x i) : 5 / 2 * r ≤ ‖a - x i‖ := by
  obtain ha | ⟨j, ha⟩ := Piece.mem_marks_glue.1 ha
  · linarith [h.apart i a ha.1 (ha.2 i)]
  · have hij : (x j : ℂ) ≠ x i := fun h₁ => by
      obtain rfl := h.injective (Complex.ofReal_injective h₁)
      exact ha' ha
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (x j : ℂ) a (x i)
    rw [norm_sub_rev (x j : ℂ) a] at h₁
    linarith [h.apart i (x j) (h.mem j) hij, h.norm_sub_le (hl j).1 ha, (hl j).2]

/-- Near the point `x i` the scales of the glued piece and of `P i` are comparable. -/
theorem scale_inner (h : IsNest P₀ P x r C) (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r) {i : ι}
    (hP : (P i).marks.Nonempty) (hz : z ∉ (P i).marks.image fun a : ℂ => lam i * a + x i)
    (hz' : z ∉ (P₀.glue P x lam δ T u).marks) (hzx : ‖z - x i‖ ≤ r) :
    scale (P₀.glue P x lam δ T u).marks z ≤
        2 * √((P i).marks.image fun a : ℂ => lam i * a + x i).card *
          scale ((P i).marks.image fun a : ℂ => lam i * a + x i) z ∧
      scale ((P i).marks.image fun a : ℂ => lam i * a + x i) z ≤
        2 * √(P₀.glue P x lam δ T u).marks.card * scale (P₀.glue P x lam δ T u).marks z := by
  have hr := (norm_nonneg _).trans hzx
  have hle : ∀ a, ‖z - a‖ ≤ 2 * ‖z - a‖ := fun a =>
    le_mul_of_one_le_left (norm_nonneg _) one_le_two
  obtain ⟨b, hb⟩ := hP.image fun a : ℂ => lam i * a + x i
  have hb' := Piece.mem_marks_glue (P₀ := P₀) (δ := δ) (T := T) (u := u).2 (.inr ⟨i, hb⟩)
  refine ⟨scale_le_mul_scale ⟨b, hb⟩ hz hz' zero_le_two fun a ha =>
    ⟨a, Piece.mem_marks_glue.2 (.inr ⟨i, ha⟩), hle a⟩,
    scale_le_mul_scale ⟨b, hb'⟩ hz' hz zero_le_two fun a ha => ?_⟩
  by_cases ha' : a ∈ (P i).marks.image fun a : ℂ => lam i * a + x i
  · exact ⟨a, ha', hle a⟩
  · refine ⟨b, hb, ?_⟩
    have h₁ := h.le_norm_sub hr hl ha ha'
    have h₂ := h.norm_sub_le (hl i).1 hb
    have h₃ := norm_sub_le_norm_sub_add_norm_sub z (x i) b
    have h₄ := norm_sub_le_norm_sub_add_norm_sub a z (x i)
    rw [norm_sub_rev (x i : ℂ) b] at h₃
    rw [norm_sub_rev a z] at h₄
    linarith [(hl i).2]

/-- Away from the points `x i` the glued piece has no other marked points than the first one. -/
theorem notMem_marks_of_outer (h : IsNest P₀ P x r C) (hl : ∀ i, IsSmallScale C r Λ (lam i))
    (hz : z ∉ P₀.marks) (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :
    z ∉ (P₀.glue P x lam δ T u).marks := fun h₁ => by
  obtain h₁ | ⟨i, h₁⟩ := Piece.mem_marks_glue.1 h₁
  · exact hz h₁.1
  · have h₂ := h.norm_sub_le (hl i).pos h₁
    linarith [(hl i).le_outer, hzx i, norm_nonneg (z - x i)]

/-- Near the point `x i` the glued piece has no other marked points than `P i`. -/
theorem notMem_marks_of_inner (h : IsNest P₀ P x r C) (hl : ∀ i, IsSmallScale C r Λ (lam i))
    (hΛ : 0 ≤ Λ) (hr : 0 < r) {i : ι} (hz : z ∉ (P i).marks) (hz' : √(lam i) * ‖z‖ < Real.exp Λ) :
    x i + lam i * z ∉ (P₀.glue P x lam δ T u).marks := fun h₁ => by
  have h₂ := h.le_norm_sub hr.le (fun i => ⟨(hl i).pos, (hl i).two_mul_le hΛ hr.le⟩) h₁ (i := i)
    fun h₂ => by
      obtain ⟨b, hb, h₃⟩ := Finset.mem_image.1 h₂
      rw [add_comm, add_right_inj, mul_right_inj' (Complex.ofReal_ne_zero.2 (hl i).pos.ne')] at h₃
      exact hz (h₃ ▸ hb)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (hl i).pos.le] at h₂
  linarith [(hl i).norm_mul_le hz']

/-- The weight of a glued piece. -/
theorem isWeight_glue (h : IsNest P₀ P x r C) (h₀ : IsMarking P₀.marks)
    (h' : ∀ i, IsMarking (P i).marks) (hl : ∀ i, 0 < lam i ∧ lam i ≤ 1) (hδ : 0 < δ)
    (hw : IsWeight P₀.marks C (endWeight P₀.marks δ δ')) :
    IsWeight (P₀.glue P x lam δ T u).marks (|C| + (δ + |δ'| * (2 + 2 * |C|)))
      (endWeight (P₀.glue P x lam δ T u).marks δ δ') := by
  obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · have h₁ : (P₀.glue P x lam δ T u).marks = P₀.marks := by simp [Piece.glue]
    rw [h₁]
    exact hw.mono (by linarith [le_abs_self C, (by positivity : 0 ≤ δ + |δ'| * (2 + 2 * |C|))])
  · obtain ⟨b, hb⟩ := (h' i).1.image fun a : ℂ => lam i * a + x i
    refine (isWeight_endWeight_of_mem (Piece.isMarking_glue h₀ h' fun i => (hl i).1)
      (Piece.mem_marks_glue.2 (.inr ⟨i, hb⟩)) δ δ').mono ?_
    have h₁ := h.norm_sub_le (hl i).1 hb
    have h₂ := norm_le_norm_add_norm_sub' b (x i)
    have h₃ := h.abs_le i
    rw [Complex.norm_real, Real.norm_eq_abs] at h₂
    have h₄ : C * lam i ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C) (hl i).1.le).trans
      (mul_le_of_le_one_right (abs_nonneg C) (hl i).2)
    have h₅ : ‖b‖ ≤ 2 * |C| := by linarith [le_abs_self C]
    rw [abs_neg, abs_of_pos hδ, mul_one]
    have h₆ := mul_le_mul_of_nonneg_left h₅ (abs_nonneg δ')
    linarith [abs_nonneg C]

end IsNest

end KnotContact.Gluing
