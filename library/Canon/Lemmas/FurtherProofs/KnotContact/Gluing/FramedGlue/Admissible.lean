/-
The bounds of a glued map and of its linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Near
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Unknowns

/-!
# Bounds of glued maps

Every point of the half plane lies in the part where a glued map is near the first piece or in one
of those where it is near another one.  So the map and its linearised equation have the bounds of
the pieces, up to factors that do not depend on the scales.

## Main results

* `KnotContact.Gluing.IsGluedMap.isBoundedMap`: the map.
* `KnotContact.Gluing.IsGluedMap.isAdmissible`: its linearised equation.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily gradientSize)
open ScaledHalfPlane (aestronglyMeasurable_of_continuousOn continuousOn_scale mapsTo_affine
  mul_sub_div_add scale scale_pos)

section Bounded

variable {L : Set Phase} {N : Phase → Phase} {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*}
  {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)} {x lam c : ι → ℝ} {r C Λ δ η κ η' : ℝ}
  {T : Target} {u : ℂ → Phase}

/-- Each point of the half plane lies in the part of the first piece or in that of another one. -/
theorem outer_or_inner (hl : ∀ i, 0 < lam i) (hΛ : 0 < Λ) {z : ℂ}
    (hz : z ∉ (P₀.glue P x lam δ T u).marks) :
    (z ∉ P₀.marks ∧ ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) ∨
      ∃ i, ‖z - x i‖ < Real.exp Λ * √(lam i) ∧ (z - x i) / lam i ∉ (P i).marks := by
  by_cases h : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖
  · refine .inl ⟨fun h₁ => hz (Piece.mem_marks_glue.2 (.inl ⟨h₁, ?_⟩)), h⟩
    rintro i rfl
    have h₂ := h i
    rw [sub_self, norm_zero] at h₂
    exact h₂.not_ge (by positivity)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h₂ := Real.sqrt_pos.2 (hl i)
    refine .inr ⟨i, hi.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) h₂),
      fun h₁ => hz (Piece.mem_marks_glue.2 (.inr ⟨i, Finset.mem_image.2 ⟨_, h₁, ?_⟩⟩))⟩
    exact mul_sub_div_add (hl i) (x i) z

theorem notMem_image_of_notMem {X : Finset ℂ} {l a : ℝ} (hl : 0 < l) {z : ℂ}
    (hz : (z - a) / l ∉ X) : z ∉ X.image fun b : ℂ => l * b + a := fun h => by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at hz
  exact hz hb

variable [DecidableEq ι] [DecidableEq U] [∀ i, DecidableEq (U' i)]

/-- **Glued maps are bounded.** -/
theorem IsGluedMap.isBoundedMap (hu : IsGluedMap L P₀ P x lam c r C Λ η δ T u)
    (h₀ : IsBoundedMap L P₀.marks C P₀.map) (h : ∀ i, IsBoundedMap L (P i).marks C (P i).map)
    (hX₀ : P₀.marks.Nonempty) (hX : ∀ i, (P i).marks.Nonempty) (hl : ∀ i, 0 < lam i ∧ 0 < c i)
    (hΛ : 0 < Λ) (hη : η ≤ 1 / 2) {w₀ w : ℂ → ℝ} {w' : ι → ℂ → ℝ} (hκ : 1 ≤ κ)
    (hn₀ : (P₀.operator N w₀).IsNear ((P₀.glue P x lam δ T u).operator N w)
      {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ η')
    (hn : ∀ i, (((P i).operator N (w' i)).placed (x i) (lam i) (lam i ^ δ)).IsNear
      ((P₀.glue P x lam δ T u).operator N w) {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ η') :
    IsBoundedMap L (P₀.glue P x lam δ T u).marks (κ * (2 * (|C| + 1))) u := by
  have hC := le_abs_self C
  have hC' : |C| + 1 ≤ κ * (2 * (|C| + 1)) :=
    (by linarith [abs_nonneg C] : |C| + 1 ≤ 2 * (|C| + 1)).trans
      (le_mul_of_one_le_left (by positivity) hκ)
  have hg (z : ℂ) : 0 ≤ gradientSize upperHalf u z := by
    rw [gradientSize]
    positivity
  have key : ∀ z ∈ upperHalf \ (P₀.glue P x lam δ T u).marks, (u z).2 ≠ 0 ∧ ‖(u z).1‖ ≤ |C| + 1 ∧
      scale (P₀.glue P x lam δ T u).marks z * gradientSize upperHalf u z ≤
        κ * (2 * (|C| + 1)) := fun z hz => by
    obtain ⟨hz₀, hzx⟩ | ⟨i, hzx, hzi⟩ := outer_or_inner (fun i => (hl i).1) hΛ hz.2
    · have hz₁ : z ∈ upperHalf \ P₀.marks := ⟨hz.1, hz₀⟩
      obtain ⟨h₁, h₂, h₃⟩ := bounds_of_jetDist (scale_pos hX₀ hz₀).le
        (h₀.fibre_ne_zero z hz₁) ((h₀.norm_le z hz₁).trans hC) ((h₀.gradient_le z hz₁).trans hC)
          (hu.outer z hz₁ hzx) hη
      refine ⟨h₁, h₂, ?_⟩
      have h₄ : scale (P₀.glue P x lam δ T u).marks z ≤ κ * scale P₀.marks z :=
        (hn₀.1 z ⟨⟨hzx, hz.1⟩, by simpa only [Finset.coe_union, mem_union, not_or] using
          ⟨hz₀, hz.2⟩⟩).2.1
      refine (mul_le_mul_of_nonneg_right h₄ (hg z)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hκ)
    · have hzζ : (x i + lam i * ((z - x i) / lam i) : ℂ) = z := by
        rw [add_comm]
        exact mul_sub_div_add (hl i).1 (x i) z
      have hζ : (z - x i) / lam i ∈ upperHalf \ (P i).marks :=
        ⟨mapsTo_affine (hl i).1 (x i) hz.1, hzi⟩
      have hζ' : √(lam i) * ‖(z - x i) / lam i‖ < Real.exp Λ := by
        refine lt_of_mul_lt_mul_left ?_ (Real.sqrt_nonneg (lam i))
        rw [← mul_assoc, Real.mul_self_sqrt (hl i).1.le, norm_div,
          Complex.norm_of_nonneg (hl i).1.le, mul_div_cancel₀ _ (hl i).1.ne', mul_comm]
        exact hzx
      obtain ⟨h₁, h₂, h₃⟩ := bounds_of_jetDist (scale_pos (hX i) hzi).le
        ((h i).fibre_ne_zero _ hζ) (((h i).norm_le _ hζ).trans hC)
          (((h i).gradient_le _ hζ).trans hC) (hu.inner i _ hζ hζ') hη
      rw [gradientSize_scaleFibre_comp_affine (hl i).1 (inv_pos.2 (hl i).2) hζ.1 (by
        rw [hzζ]
        exact (ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz).differentiableWithinAt
          (by simp))] at h₃
      rw [hzζ] at h₁ h₂ h₃
      refine ⟨fun h₄ => h₁ ?_, h₂, ?_⟩
      · rw [scaleFibre, h₄, smul_zero]
      · have h₄ : scale (P₀.glue P x lam δ T u).marks z ≤
            κ * (lam i * scale (P i).marks ((z - x i) / lam i)) := by
          rw [← ScaledHalfPlane.scale_image_eq (hl i).1]
          refine ((hn i).1 z ⟨⟨hzx, hz.1⟩, ?_⟩).2.1
          simp only [Finset.coe_union, mem_union, not_or]
          exact ⟨notMem_image_of_notMem (hl i).1 hzi, hz.2⟩
        refine (mul_le_mul_of_nonneg_right h₄ (hg z)).trans ?_
        rw [mul_assoc, mul_assoc, mul_left_comm (lam i)]
        exact mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hκ)
  exact ⟨hu.contDiffOn, fun z hz => (key z hz).1, fun z hz => (key z hz).2.1.trans hC',
    fun z hz => (key z hz).2.2, hu.boundary⟩

end Bounded

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι U Q : Type} [Fintype ι]
  {U' Q' : ι → Type} [DecidableEq ι] [Fintype U] [DecidableEq U] [Fintype Q] [∀ i, Fintype (U' i)]
  [∀ i, DecidableEq (U' i)] [∀ i, Fintype (Q' i)] {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)}
  {x lam c : ι → ℝ} {r C M Λ δ δ' η : ℝ} {T : Target} {u : ℂ → Phase} {n : ℕ}

/-- **The linearised equation of a glued map is admissible.** -/
theorem IsGluedMap.isAdmissible (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (hr : 0 < r)
    (hδ : 0 < δ) (hΛ : 0 < Λ) (h₀ : P₀.IsFramed 𝒯 L N n C M (endWeight P₀.marks δ δ'))
    (h : ∀ i, (P i).IsFramed 𝒯 L N n C M (endWeight (P i).marks δ 0)) (hnest : IsNest P₀ P x r C)
    (hl : ∀ i, IsSmallScale C r Λ (lam i) ∧ 0 < c i) (hT : T ∈ 𝒯)
    (hu : IsGluedMap L P₀ P x lam c r C Λ η δ T u) {C₁ κ η' : ℝ}
    (hC₁ : IsBoundedMap L (P₀.glue P x lam δ T u).marks C₁ u)
    (hm : Continuous (P₀.glue P x lam δ T u).motion.part) (hκ : 1 ≤ κ) (hη' : η' ≤ 1)
    (hn₀ : (P₀.operator N (endWeight P₀.marks δ δ')).IsNear
      ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
      {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ η')
    (hn : ∀ i, (((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i)
      (lam i ^ δ)).IsNear
        ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
        {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ η') :
    ((P₀.glue P x lam δ T u).operator N
      (endWeight (P₀.glue P x lam δ T u).marks δ δ')).IsAdmissible (n + Fintype.card ι * n)
        (κ ^ 3 * (|C| + 1) + (|C| + (δ + |δ'| * (2 + 2 * |C|)))) := by
  set R := P₀.glue P x lam δ T u
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hκC {b : ℝ} (hb : b ≤ |C| + 1) {k : ℕ} (hk : k ≤ 3) :
      κ ^ k * b ≤ κ ^ 3 * (|C| + 1) + (|C| + (δ + |δ'| * (2 + 2 * |C|))) := by
    have : κ ^ k * b ≤ κ ^ 3 * (|C| + 1) := (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ hk) (by positivity))
    exact this.trans (le_add_of_nonneg_right (by positivity))
  have hC := (le_abs_self C).trans (lt_add_one _).le
  have hpl (i : ι) := (h i).isAdmissible.placed (x i) (hl i).1.pos
    (Real.rpow_pos_of_pos (hl i).1.pos δ)
  have hmark := Piece.isMarking_glue (x := x) (δ := δ) (T := T) (u := u) h₀.isAdmissible.isMarking
    (fun i => (h i).isAdmissible.isMarking) fun i => (hl i).1.pos
  have hweight := hnest.isWeight_glue (T := T) (u := u) h₀.isAdmissible.isMarking
    (fun i => (h i).isAdmissible.isMarking) (fun i => ⟨(hl i).1.pos, (hl i).1.le_one⟩) hδ
      h₀.isAdmissible.isWeight
  have hvec (j) : ContinuousOn ((R.operator N (endWeight R.marks δ δ')).vector j)
      (upperHalf \ R.marks) := by
    have h₁ : Continuous fun z => R.motion.part z (Pi.single j 1) := hm.clm_apply continuous_const
    have h₂ : ContinuousOn (fun z => (complexFrame T.acs (u z)).inverse) (upperHalf \ R.marks) :=
      fun z hz => ContinuousAt.comp_continuousWithinAt (f := fun z => complexFrame T.acs (u z))
        ((isInvertible_complexFrame h𝒯 hT (hC₁.fibre_ne_zero z hz)).contDiffAt_map_inverse
          (n := 1)).continuousAt ((contDiffAt_complexFrame (h𝒯.contDiffOn_acs T hT)
            (hC₁.fibre_ne_zero z hz)).continuousAt.comp_continuousWithinAt
              (hu.contDiffOn.continuousOn z hz))
    exact ((continuous_const.mul (continuous_fst.comp h₁)).sub
      (continuous_snd.comp h₁)).continuousOn.smul (h₂.clm_apply
        ((ScaledHalfPlane.continuousOn_fderivWithin hu.contDiffOn).clm_apply continuousOn_const))
  have hf₀ (j : Q) : ∀ z ∈ (P₀.form j).support,
      z ∈ {z : ℂ | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} \ R.marks := fun z hz => by
    have h₁ (i : ι) : Real.exp (-Λ) * √(lam i) < ‖z - x i‖ := by
      linarith [hnest.le_form i j z hz, (hl i).1.inner_le, exp_neg_mul_sqrt_le hΛ.le (lam i)]
    exact ⟨h₁, hnest.notMem_marks_of_outer (fun i => (hl i).1)
      (h₀.isAdmissible.form_mem j z hz).2 h₁⟩
  have hf (i : ι) (j : Q' i) : ∀ z ∈ ((((P i).operator N (endWeight (P i).marks δ 0)).placed (x i)
      (lam i) (lam i ^ δ)).form j).support,
      z ∈ {z : ℂ | ‖z - x i‖ < Real.exp Λ * √(lam i)} \ R.marks := fun z hz => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.support_smul hz))
    have h₂ : √(lam i) * ‖b‖ < Real.exp Λ := (mul_le_mul_of_nonneg_left (hnest.form_le i j b hb)
      (Real.sqrt_nonneg _)).trans_lt ((hl i).1.sqrt_mul_lt hΛ.le)
    refine ⟨?_, ?_⟩
    · rw [mem_ofPred_eq, add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg (hl i).1.pos.le,
        mul_comm (Real.exp Λ)]
      nth_rw 1 [← Real.mul_self_sqrt (hl i).1.pos.le]
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left h₂ (Real.sqrt_pos.2 (hl i).1.pos)
    · have := hnest.notMem_marks_of_inner (δ := δ) (T := T) (u := u) (fun i => (hl i).1) hΛ.le hr
        ((h i).isAdmissible.form_mem j b hb).2 h₂
      rwa [add_comm] at this
  obtain ⟨_, hterm⟩ := hN.exists_norm_linearTerm_le h𝒯 C₁
  refine ⟨hmark, Piece.card_marks_glue_le (δ := δ) (T := T) (u := u) h₀.isAdmissible.card_le
    fun i => (h i).isAdmissible.card_le, hweight.mono (le_add_of_nonneg_left (by positivity)),
    (hterm T hT R.marks u hmark hC₁).1, fun z hz => ?_, hvec, fun j => ?_, fun j z hz => ?_,
    fun j => ?_⟩
  · have h₁ := hκC (add_le_add (le_abs_self C) hη') (k := 1) (by norm_num)
    rw [pow_one] at h₁
    obtain ⟨hz₀, hzx⟩ | ⟨i, hzx, hzi⟩ := outer_or_inner (δ := δ) (T := T) (u := u)
      (fun i => (hl i).1.pos) hΛ hz.2
    · exact (hn₀.norm_term_le h₀.isAdmissible ⟨⟨hzx, hz.1⟩, by
        simpa only [Finset.coe_union, mem_union, not_or] using ⟨hz₀, hz.2⟩⟩ hκ0).trans h₁
    · refine ((hn i).norm_term_le (hpl i) ⟨⟨hzx, hz.1⟩, ?_⟩ hκ0).trans h₁
      simp only [Finset.coe_union, mem_union, not_or]
      exact ⟨notMem_image_of_notMem (hl i).1.pos hzi, hz.2⟩
  · have h₁ := aestronglyMeasurable_of_continuousOn ((continuousOn_scale hmark).smul (hvec j))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hκC hC le_rfl))
    rw [ENNReal.ofReal_mul (by positivity)]
    obtain j | ⟨i, j⟩ := j
    · refine (hn₀.eLpNorm_le h₀.isAdmissible hmark hweight hκ
        (aestronglyMeasurable_of_continuousOn ((continuousOn_scale
          h₀.isAdmissible.isMarking).smul (h₀.isAdmissible.continuousOn_vector j))) h₁
            fun z hz => ?_).trans (mul_le_mul_right (h₀.isAdmissible.eLpNorm_vector_le j) _)
      have hz' := hz.2
      simp only [Finset.coe_union, mem_union, not_or] at hz'
      rw [Pi.smul_apply', Pi.smul_apply', hu.vector_inl (w' := endWeight P₀.marks δ δ') hnest hr.le
        (fun i => (hl i).1.outer_le hΛ.le hr.le) ⟨hz.1, hz'.2⟩]
      by_cases hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖
      · refine .inr ⟨hzx, ?_⟩
        rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg (scale_pos hmark.1 hz'.2).le,
          Real.norm_of_nonneg (scale_pos h₀.isAdmissible.isMarking.1 hz'.1).le]
        exact mul_le_mul_of_nonneg_right (hn₀.1 z ⟨⟨hzx, hz.1⟩, hz.2⟩).2.1 (norm_nonneg _)
      · push Not at hzx
        obtain ⟨i, hi⟩ := hzx
        rw [Piece.vector_eq_zero (hnest.part_eq_zero i z
          (hi.trans ((hl i).1.outer_le hΛ.le hr.le))), smul_zero]
        exact .inl rfl
    · refine ((hn i).eLpNorm_le (hpl i) hmark hweight hκ
        (aestronglyMeasurable_of_continuousOn ((continuousOn_scale
          (hpl i).isMarking).smul ((hpl i).continuousOn_vector j))) h₁
            fun z hz => ?_).trans (mul_le_mul_right ((hpl i).eLpNorm_vector_le j) _)
      have hz' := hz.2
      simp only [Finset.coe_union, mem_union, not_or] at hz'
      rw [Pi.smul_apply', Pi.smul_apply', hu.vector_inr (w' := endWeight (P i).marks δ 0) hnest
        (hl i).1.pos (hl i).2 ((hl i).1.sqrt_mul_lt hΛ.le).le ⟨hz.1, hz'.2⟩]
      by_cases hzx : ‖z - x i‖ < Real.exp Λ * √(lam i)
      · refine .inr ⟨hzx, ?_⟩
        rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg (scale_pos hmark.1 hz'.2).le,
          Real.norm_of_nonneg (scale_pos (hpl i).isMarking.1 hz'.1).le]
        exact mul_le_mul_of_nonneg_right ((hn i).1 z ⟨⟨hzx, hz.1⟩, hz.2⟩).2.1 (norm_nonneg _)
      · have h₂ : ((P i).operator N (endWeight (P i).marks δ 0)).vector j ((z - x i) / lam i) = 0 :=
          Piece.vector_eq_zero (hnest.part_eq_zero_top i _ ((hl i).1.le_norm_div
            ((exp_neg_mul_sqrt_le hΛ.le _).trans (not_lt.1 hzx)))) j
        left
        change _ • _ • _ = _
        rw [h₂, smul_zero, smul_zero]
  · obtain j | ⟨i, j⟩ := j
    · exact ⟨(h₀.isAdmissible.form_mem j z hz).1, (hf₀ j z hz).2⟩
    · exact ⟨((hpl i).form_mem j z hz).1, (hf i j z hz).2⟩
  · have h₁ := hκC hC (k := 1) (by norm_num)
    rw [pow_one] at h₁
    obtain j | ⟨i, j⟩ := j
    · exact (hn₀.sum_form_le h₀.isAdmissible hweight hκ0 (hf₀ j)).trans h₁
    · exact ((hn i).sum_form_le (hpl i) hweight hκ0 (hf i j)).trans h₁

end KnotContact.Gluing

end
