/-
The linearised equation of a glued piece is put together from those of the pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Admissible
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.PatchedOperators

/-!
# Operators of glued pieces

A glued piece has the motions and the added equations of all pieces.  So an operator with these
unknowns and equations is put together from operators for the pieces as soon as it is near them, at
their scales.

## Main definition

* `KnotContact.Gluing.Piece.IsOperator P B`: the operator `B` has the marked points, the unknowns
  and the equations of the piece `P`.

## Main results

* `KnotContact.Gluing.IsNest.isAssembled`: operators for a glued piece.
* `KnotContact.Gluing.IsNest.eLpNorm_part_glue_le`: the norms of its motions.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily)
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area)

section Piece

variable {U Q : Type*} {P : Piece U Q} {w : ℂ → ℝ}

/-- The operator `B` has the marked points, the unknowns and the equations of the piece `P`. -/
structure Piece.IsOperator (P : Piece U Q) (B : BorderedOperator 3 U Q) : Prop where
  marks_eq : B.marks = P.marks
  form_eq : B.form = P.form
  vector_eq_zero : ∀ z, P.motion.part z = 0 → ∀ j, B.vector j z = 0
  form_mem : ∀ j, ∀ z ∈ (P.form j).support, z ∉ P.marks

theorem Piece.isOperator_operator [DecidableEq U] {N : Phase → Phase}
    (h : ∀ j, ∀ z ∈ (P.form j).support, z ∉ P.marks) : P.IsOperator (P.operator N w) :=
  ⟨rfl, rfl, fun _ hz j => Piece.vector_eq_zero hz j, h⟩

/-- The unknowns of a piece are continuous. -/
theorem Piece.continuousOn_vector [Fintype U] [DecidableEq U] {𝒯 : Set Target} {L : Set Phase}
    {N : Phase → Phase} {C : ℝ} (h𝒯 : IsFamily 𝒯) (hT : P.target ∈ 𝒯)
    (hb : IsBoundedMap L P.marks C P.map) (hm : Continuous P.motion.part) (j : U) :
    ContinuousOn ((P.operator N w).vector j) (upperHalf \ P.marks) := by
  have h₁ : Continuous fun z => P.motion.part z (Pi.single j 1) := hm.clm_apply continuous_const
  have h₂ : ContinuousOn (fun z => (complexFrame P.target.acs (P.map z)).inverse)
      (upperHalf \ P.marks) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z => complexFrame P.target.acs (P.map z))
      ((isInvertible_complexFrame h𝒯 hT (hb.fibre_ne_zero z hz)).contDiffAt_map_inverse
        (n := 1)).continuousAt ((contDiffAt_complexFrame (h𝒯.contDiffOn_acs _ hT)
          (hb.fibre_ne_zero z hz)).continuousAt.comp_continuousWithinAt
            (hb.contDiffOn.continuousOn z hz))
  exact ((continuous_const.mul (continuous_fst.comp h₁)).sub
    (continuous_snd.comp h₁)).continuousOn.smul (h₂.clm_apply
      ((ScaledHalfPlane.continuousOn_fderivWithin hb.contDiffOn).clm_apply continuousOn_const))

end Piece

variable {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*} {P₀ : Piece U Q}
  {P : ∀ i, Piece (U' i) (Q' i)} {x lam : ι → ℝ} {r C C' C'' Λ κ η δ : ℝ} {T : Target}
  {u : ℂ → Phase} {n : ℕ} {B₀ : BorderedOperator 3 U Q} {B : ∀ i, BorderedOperator 3 (U' i) (Q' i)}
  {R : BorderedOperator 3 (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i)}

namespace IsNest

/-- **The operator of a glued piece is put together from those of the pieces.** -/
theorem isAssembled (h : IsNest P₀ P x r C) (hr : 0 < r) (hΛ : 0 < Λ)
    (hl : ∀ i, IsSmallScale C r Λ (lam i)) (hB₀ : P₀.IsOperator B₀)
    (hB : ∀ i, (P i).IsOperator (B i)) (hRm : R.marks = (P₀.glue P x lam δ T u).marks)
    (hRf : R.form = (P₀.glue P x lam δ T u).form)
    (hv₀ : ∀ j, ∀ z ∈ upperHalf \ R.marks, R.vector (.inl j) z = B₀.vector j z)
    (hv : ∀ i j, ∀ z ∈ upperHalf \ R.marks,
      R.vector (.inr ⟨i, j⟩) z = ((B i).placed (x i) (lam i) (lam i ^ δ)).vector j z)
    (hn₀ : B₀.IsNear R {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ η)
    (hn : ∀ i, ((B i).placed (x i) (lam i) (lam i ^ δ)).IsNear R
      {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ η) :
    BorderedOperator.IsAssembled B₀ (fun i => (B i).placed (x i) (lam i) (lam i ^ δ)) R x
      (fun i => √(lam i)) κ Λ η := by
  have hf₀ (j : Q) : ∀ z ∈ (P₀.form j).support, z ∉ (P₀.glue P x lam δ T u).marks := fun z hz =>
    h.notMem_marks_of_outer hl (hB₀.form_mem j z hz) fun i => by
      linarith [h.le_form i j z hz, (hl i).inner_le, exp_neg_mul_sqrt_le hΛ.le (lam i)]
  have hf (i : ι) (j : Q' i) {b : ℂ} (hb : b ∈ ((P i).form j).support) :
      lam i * b + x i ∉ (P₀.glue P x lam δ T u).marks := by
    rw [add_comm]
    exact h.notMem_marks_of_inner hl hΛ.le hr ((hB i).form_mem j b hb)
      ((mul_le_mul_of_nonneg_left (h.form_le i j b hb) (Real.sqrt_nonneg _)).trans_lt
        ((hl i).sqrt_mul_lt hΛ.le))
  have hsupp (i : ι) (j : Q' i) {z : ℂ}
      (hz : z ∈ (((B i).placed (x i) (lam i) (lam i ^ δ)).form j).support) :
      ∃ b ∈ ((P i).form j).support, lam i * b + x i = z := by
    rw [← (hB i).form_eq]
    exact Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hz))
  have hform : R.form = Sum.elim B₀.form fun k =>
      ((B k.1).placed (x k.1) (lam k.1) (lam k.1 ^ δ)).form k.2 := by
    rw [hRf, hB₀.form_eq]
    refine congrArg (Sum.elim P₀.form) (funext fun k => ?_)
    rw [← (hB k.1).form_eq]
    rfl
  refine
    { isNear := hn₀
      isNear_inner := hn
      pos := fun i => ⟨hB₀.marks_eq ▸ h.mem i, Real.sqrt_pos.2 (hl i).pos⟩
      apart := fun i j hij => ?_
      mem_marks := fun a ha hax => hRm ▸ Piece.mem_marks_glue.2 (.inl ⟨hB₀.marks_eq ▸ ha, hax⟩)
      subset_marks := fun i a ha => hRm ▸ Piece.mem_marks_glue.2 (.inr ⟨i, (hB i).marks_eq ▸ ha⟩)
      vector_eq_zero := fun i j z _ hz => hB₀.vector_eq_zero z (h.part_eq_zero i z ?_) j
      vector_inner_eq_zero := fun i j z _ hz => ?_
      vector_inl := hv₀
      vector_inr := hv
      form_eq := hform
      le_form := fun i j z hz => ?_
      form_le := fun i j z hz => ?_
      notMem_marks := fun j z hz => ?_ }
  · have h₁ := h.apart j (x i) (h.mem i) fun h₁ => hij (h.injective (Complex.ofReal_injective h₁))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
    linarith [(hl i).inner_le, (hl j).inner_le]
  · linarith [(hl i).inner_le]
  · exact (congrArg _ ((hB i).vector_eq_zero _ (h.part_eq_zero_top i _
      ((hl i).le_norm_div hz.le)) j)).trans (smul_zero _)
  · rw [hB₀.form_eq] at hz
    linarith [h.le_form i j z hz, (hl i).inner_le]
  · obtain ⟨b, hb, rfl⟩ := hsupp i j hz
    rw [add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg (hl i).pos.le]
    have h₁ := mul_le_mul_of_nonneg_left (h.form_le i j b hb) (hl i).pos.le
    have h₂ : 0 ≤ lam i * ‖b‖ := mul_nonneg (hl i).pos.le (norm_nonneg _)
    linarith [(hl i).le_outer, mul_comm C (lam i)]
  · rw [hRm]
    rw [hform] at hz
    obtain j | ⟨i, j⟩ := j
    · exact hf₀ j z (hB₀.form_eq ▸ hz)
    · obtain ⟨b, hb, rfl⟩ := hsupp i j hz
      exact hf i j hb

/-- The norms of the motions of a glued piece. -/
theorem eLpNorm_part_glue_le [DecidableEq ι] [Fintype U] [DecidableEq U] [∀ i, Fintype (U' i)]
    [∀ i, DecidableEq (U' i)] (h : IsNest P₀ P x r C) (hr : 0 ≤ r) (hΛ : 0 ≤ Λ)
    (hl : ∀ i, IsSmallScale C r Λ (lam i)) (hB₀ : B₀.IsAdmissible n C')
    (hB : ∀ i, (B i).IsAdmissible n C') (hR : IsMarking R.marks)
    (hRw : IsWeight R.marks C'' R.weight) (hκ : 1 ≤ κ)
    (hn₀ : B₀.IsNear R {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ η)
    (hn : ∀ i, ((B i).placed (x i) (lam i) (lam i ^ δ)).IsNear R
      {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ η)
    (hm₀ : Continuous P₀.motion.part) (hm : ∀ i, Continuous (P i).motion.part)
    (hp₀ : ∀ j, eLpNorm (fun z => P₀.motion.part z (Pi.single j 1)) 4 (area B₀.marks B₀.weight) ≤
      ENNReal.ofReal C)
    (hp : ∀ i j, eLpNorm (fun z => (P i).motion.part z (Pi.single j 1)) 4
      (area (B i).marks (B i).weight) ≤ ENNReal.ofReal C) (j : U ⊕ Σ i, U' i) :
    eLpNorm (fun z => (P₀.glue P x lam δ T u).motion.part z (Pi.single j 1)) 4
      (area R.marks R.weight) ≤ ENNReal.ofReal (κ ^ 3 * C) := by
  rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hκ) 3)]
  obtain j | ⟨i, j⟩ := j
  · have h₁ : (fun z => (P₀.glue P x lam δ T u).motion.part z (Pi.single (.inl j) 1)) =
        fun z => P₀.motion.part z (Pi.single j 1) := funext fun z => Motion.glue_part_inl z j
    have h₂ : Continuous fun z => P₀.motion.part z (Pi.single j 1) := hm₀.clm_apply continuous_const
    rw [h₁]
    refine (hn₀.eLpNorm_le hB₀ hR hRw hκ h₂.aestronglyMeasurable h₂.aestronglyMeasurable
      fun z _ => ?_).trans (mul_le_mul_right (hp₀ j) _)
    by_cases hz : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖
    · exact .inr ⟨hz, le_mul_of_one_le_left (norm_nonneg _) hκ⟩
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      rw [h.part_eq_zero i z (hi.trans ((hl i).outer_le hΛ hr))]
      exact .inl rfl
  · have hl0 := (hl i).pos
    have hs := Real.rpow_pos_of_pos hl0 δ
    have h₁ : (fun z => (P₀.glue P x lam δ T u).motion.part z (Pi.single (.inr ⟨i, j⟩) 1)) =
        fun z => lam i ^ δ • (P i).motion.part ((z - x i) / lam i) (Pi.single j 1) :=
      funext fun z => Motion.glue_part_inr z i j
    have h₂ : Continuous fun z : ℂ => (P i).motion.part ((z - x i) / lam i) (Pi.single j 1) :=
      ((hm i).comp (f := fun z : ℂ => (z - x i) / lam i) (by fun_prop)).clm_apply continuous_const
    have h₃ := (h₂.const_smul (lam i ^ δ)).aestronglyMeasurable (μ := volume.restrict upperHalf)
    rw [h₁]
    refine ((hn i).eLpNorm_le ((hB i).placed (x i) hl0 hs) hR hRw hκ h₃ h₃
      fun z _ => ?_).trans (mul_le_mul_right ((ScaledHalfPlane.eLpNorm_comp_affine hl0 hs (x i)
        (B i).marks (B i).weight fun z => (P i).motion.part z (Pi.single j 1)).trans_le (hp i j)) _)
    by_cases hz : ‖z - x i‖ < Real.exp Λ * √(lam i)
    · exact .inr ⟨hz, le_mul_of_one_le_left (norm_nonneg _) hκ⟩
    · left
      change lam i ^ δ • (P i).motion.part ((z - x i) / lam i) (Pi.single j 1) = 0
      rw [h.part_eq_zero_top i _ ((hl i).le_norm_div
        ((exp_neg_mul_sqrt_le hΛ _).trans (not_lt.1 hz))), zero_apply, smul_zero]

end IsNest

end KnotContact.Gluing

end
