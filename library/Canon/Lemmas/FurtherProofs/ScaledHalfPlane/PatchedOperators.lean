/-
Bordered operators that are put together at necks.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Necks
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# Operators that are put together

An operator on a marked half plane is put together from others if it is near one of them away from
some of its marked points, and near the others about these points.  Then it has their bounds, and if
they are invertible, so is the operator.

## Main definition

* `ScaledHalfPlane.BorderedOperator.IsAssembled P₀ P R x ρ κ Λ η`: the operator `R` is put together
  from `P₀` and from the operators `P i` about the points `x i`.

## Main results

* `ScaledHalfPlane.BorderedOperator.isAdmissible_of_isNear`: the bounds of an operator.
* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_isAssembled`: the bounds of its inverse.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)

namespace ScaledHalfPlane.BorderedOperator

section Near

variable {d n : ℕ} {U Q U' Q' : Type*} {P P' : BorderedOperator d U Q}
  {R R' : BorderedOperator d U' Q'} {O : Set ℂ} {κ η C C' : ℝ}

/-- Nearness on a part of the half plane depends on the operators there. -/
theorem IsNear.congr (h : P.IsNear R O κ η) (hPm : P'.marks = P.marks) (hPw : P'.weight = P.weight)
    (hRm : R'.marks = R.marks) (hRw : R'.weight = R.weight)
    (hPb : ∀ s : ℝ, (s : ℂ) ∈ O \ P.marks → P'.boundary s = P.boundary s)
    (hRb : ∀ s : ℝ, (s : ℂ) ∈ O \ P.marks → R'.boundary s = R.boundary s)
    (hPt : ∀ z ∈ (O ∩ upperHalf) \ P.marks, P'.term z = P.term z)
    (hRt : ∀ z ∈ (O ∩ upperHalf) \ P.marks, R'.term z = R.term z) : P'.IsNear R' O κ η := by
  obtain ⟨h₁, G, h₂, h₃, h₄⟩ := h
  unfold IsNear
  rw [hPm, hPw, hRm, hRw]
  refine ⟨h₁, G, h₂, fun s hs => ?_, fun z hz => ?_⟩
  · rw [hPb s hs, hRb s hs, h₃ s hs]
  · rw [hPt z hz, hRt z hz]
    exact h₄ z hz

/-- The norm of an added right-hand side that lives where the operators are near. -/
theorem IsNear.eLpNorm_vector_le (h : P.IsNear R O κ η) (hP : P.IsAdmissible n C)
    (hR : IsMarking R.marks) (hR' : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ) {f : ℂ → Fin d → ℂ}
    (hf : ContinuousOn f (upperHalf \ R.marks)) {j : U}
    (hj : ∀ z ∈ upperHalf \ R.marks, f z = P.vector j z ∧ (z ∈ O ∨ P.vector j z = 0)) :
    eLpNorm (fun z => scale R.marks z • f z) 4 (area R.marks R.weight) ≤
      ENNReal.ofReal (κ ^ 3 * C) := by
  rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hκ) 3)]
  refine (h.eLpNorm_le hP hR hR' hκ (aestronglyMeasurable_of_continuousOn
    ((continuousOn_scale hP.isMarking).smul (hP.continuousOn_vector j)))
      (aestronglyMeasurable_of_continuousOn ((continuousOn_scale hR).smul hf))
        fun z hz => ?_).trans (mul_le_mul_right (hP.eLpNorm_vector_le j) _)
  have hz' := hz.2
  simp only [Finset.coe_union, mem_union, not_or] at hz'
  obtain ⟨h₁, h₂⟩ := hj z ⟨hz.1, hz'.2⟩
  rw [Pi.smul_apply', Pi.smul_apply', h₁]
  refine h₂.symm.imp (fun h₂ => by rw [h₂, smul_zero]) fun hzO => ⟨hzO, ?_⟩
  rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg (scale_pos hR.1 hz'.2).le,
    Real.norm_of_nonneg (scale_pos hP.isMarking.1 hz'.1).le]
  exact mul_le_mul_of_nonneg_right (h.1 z ⟨⟨hzO, hz.1⟩, hz.2⟩).2.1 (norm_nonneg _)

end Near

variable {d n n' : ℕ} {ι U Q : Type*} {U' Q' : ι → Type*} {P₀ : BorderedOperator d U Q}
  {P : ∀ i, BorderedOperator d (U' i) (Q' i)}
  {R : BorderedOperator d (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i)} {κ η C C' : ℝ}

/-- **An operator that is put together from others** has their bounds. -/
theorem isAdmissible_of_isNear {O₀ : Set ℂ} {O : ι → Set ℂ} (h₀ : P₀.IsAdmissible n C)
    (h : ∀ i, (P i).IsAdmissible n C) (hX : IsMarking R.marks) (hcard : R.marks.card ≤ n')
    (hw : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ) (hη : η ≤ 1) (hn₀ : P₀.IsNear R O₀ κ η)
    (hn : ∀ i, (P i).IsNear R (O i) κ η)
    (hcover : ∀ z ∈ upperHalf \ R.marks, z ∈ O₀ \ P₀.marks ∨ ∃ i, z ∈ O i \ (P i).marks)
    (hterm : ContinuousOn R.term (upperHalf \ R.marks))
    (hvec : ∀ j, ContinuousOn (R.vector j) (upperHalf \ R.marks))
    (hvec₀ : ∀ j, ∀ z ∈ upperHalf \ R.marks,
      R.vector (.inl j) z = P₀.vector j z ∧ (z ∈ O₀ ∨ P₀.vector j z = 0))
    (hvec' : ∀ i j, ∀ z ∈ upperHalf \ R.marks,
      R.vector (.inr ⟨i, j⟩) z = (P i).vector j z ∧ (z ∈ O i ∨ (P i).vector j z = 0))
    (hform : R.form = Sum.elim P₀.form fun k => (P k.1).form k.2)
    (hform₀ : ∀ j, ∀ z ∈ (P₀.form j).support, z ∈ O₀ \ R.marks)
    (hform' : ∀ i j, ∀ z ∈ ((P i).form j).support, z ∈ O i \ R.marks) :
    R.IsAdmissible n' (κ ^ 3 * (|C| + 1) + |C'|) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hκC {b : ℝ} (hb : b ≤ |C| + 1) {k : ℕ} (hk : k ≤ 3) :
      κ ^ k * b ≤ κ ^ 3 * (|C| + 1) + |C'| := by
    have : κ ^ k * b ≤ κ ^ 3 * (|C| + 1) := (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ hk) (by positivity))
    exact this.trans (le_add_of_nonneg_right (by positivity))
  have hC := (le_abs_self C).trans (lt_add_one _).le
  refine ⟨hX, hcard, hw.mono ((le_abs_self C').trans (le_add_of_nonneg_left (by positivity))),
    hterm, fun z hz => ?_, hvec, fun j => ?_, fun j z hz => ?_, fun j => ?_⟩
  · have h₁ := hκC (add_le_add (le_abs_self C) hη) (k := 1) (by norm_num)
    rw [pow_one] at h₁
    obtain hz₀ | ⟨i, hzi⟩ := hcover z hz
    · exact (hn₀.norm_term_le h₀ ⟨⟨hz₀.1, hz.1⟩, by
        simpa only [Finset.coe_union, mem_union, not_or] using ⟨hz₀.2, hz.2⟩⟩ hκ0).trans h₁
    · exact ((hn i).norm_term_le (h i) ⟨⟨hzi.1, hz.1⟩, by
        simpa only [Finset.coe_union, mem_union, not_or] using ⟨hzi.2, hz.2⟩⟩ hκ0).trans h₁
  · obtain j | ⟨i, j⟩ := j
    · exact (hn₀.eLpNorm_vector_le h₀ hX hw hκ (hvec _) (hvec₀ j)).trans
        (ENNReal.ofReal_le_ofReal (hκC hC le_rfl))
    · exact ((hn i).eLpNorm_vector_le (h i) hX hw hκ (hvec _) (hvec' i j)).trans
        (ENNReal.ofReal_le_ofReal (hκC hC le_rfl))
  · rw [hform] at hz
    obtain j | ⟨i, j⟩ := j
    · exact ⟨(h₀.form_mem j z hz).1, (hform₀ j z hz).2⟩
    · exact ⟨((h i).form_mem j z hz).1, (hform' i j z hz).2⟩
  · have h₁ := hκC hC (k := 1) (by norm_num)
    rw [pow_one] at h₁
    rw [hform]
    obtain j | ⟨i, j⟩ := j
    · exact (hn₀.sum_form_le h₀ hw hκ0 (hform₀ j)).trans h₁
    · exact ((hn i).sum_form_le (h i) hw hκ0 (hform' i j)).trans h₁

/-- The operator `R` is put together from `P₀` and from the operators `P i` about the points `x i`,
at necks of radius `ρ i`; up to the factor `exp Λ` beyond the necks it is within `η` of each of
them. -/
structure IsAssembled (P₀ : BorderedOperator d U Q) (P : ∀ i, BorderedOperator d (U' i) (Q' i))
    (R : BorderedOperator d (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i)) (x ρ : ι → ℝ) (κ Λ η : ℝ) : Prop where
  isNear : P₀.IsNear R {z | ∀ i, Real.exp (-Λ) * ρ i < ‖z - x i‖} κ η
  isNear_inner : ∀ i, (P i).IsNear R {z | ‖z - x i‖ < Real.exp Λ * ρ i} κ η
  pos : ∀ i, (x i : ℂ) ∈ P₀.marks ∧ 0 < ρ i
  apart : ∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|
  mem_marks : ∀ a ∈ P₀.marks, (∀ i, a ≠ x i) → a ∈ R.marks
  subset_marks : ∀ i, (P i).marks ⊆ R.marks
  vector_eq_zero : ∀ i j, ∀ z ∈ upperHalf, ‖z - x i‖ < Real.exp Λ * ρ i → P₀.vector j z = 0
  vector_inner_eq_zero : ∀ i j, ∀ z ∈ upperHalf, Real.exp (-Λ) * ρ i < ‖z - x i‖ →
    (P i).vector j z = 0
  vector_inl : ∀ j, ∀ z ∈ upperHalf \ R.marks, R.vector (.inl j) z = P₀.vector j z
  vector_inr : ∀ i j, ∀ z ∈ upperHalf \ R.marks, R.vector (.inr ⟨i, j⟩) z = (P i).vector j z
  form_eq : R.form = Sum.elim P₀.form fun k => (P k.1).form k.2
  le_form : ∀ i j, ∀ z ∈ (P₀.form j).support, Real.exp Λ * ρ i ≤ ‖z - x i‖
  form_le : ∀ i j, ∀ z ∈ ((P i).form j).support, ‖z - x i‖ ≤ Real.exp (-Λ) * ρ i
  notMem_marks : ∀ j, ∀ z ∈ (R.form j).support, z ∉ R.marks

theorem IsAssembled.mono {x ρ : ι → ℝ} {Λ Λ' η' : ℝ} (h : IsAssembled P₀ P R x ρ κ Λ' η')
    (hΛ : Λ ≤ Λ') (hη : η' ≤ η) : IsAssembled P₀ P R x ρ κ Λ η := by
  have h₁ (i : ι) : Real.exp Λ * ρ i ≤ Real.exp Λ' * ρ i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (h.pos i).2.le
  have h₂ (i : ι) : Real.exp (-Λ') * ρ i ≤ Real.exp (-Λ) * ρ i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hΛ)) (h.pos i).2.le
  exact
    { h with
      isNear := h.isNear.mono (fun z hz i => (h₂ i).trans_lt (hz i)) hη
      isNear_inner := fun i => (h.isNear_inner i).mono (fun z hz => hz.trans_le (h₁ i)) hη
      apart := fun i j hij => (by linarith [h₁ i, h₁ j] :
        Real.exp Λ * (ρ i + ρ j) ≤ Real.exp Λ' * (ρ i + ρ j)).trans (h.apart i j hij)
      vector_eq_zero := fun i j z hz hzx => h.vector_eq_zero i j z hz (hzx.trans_le (h₁ i))
      vector_inner_eq_zero := fun i j z hz hzx =>
        h.vector_inner_eq_zero i j z hz ((h₂ i).trans_lt hzx)
      le_form := fun i j z hz => (h₁ i).trans (h.le_form i j z hz)
      form_le := fun i j z hz => (h.form_le i j z hz).trans (h₂ i) }

/-- **Operators that are put together at necks** are admissible and invertible, with bounds that do
not depend on the radii of the necks. -/
theorem exists_isInvertible_of_isAssembled [Fintype ι] [Fintype U] [Fintype Q] [∀ i, Fintype (U' i)]
    [∀ i, Fintype (Q' i)] (d n n' : ℕ) (C C' M : ℝ) (hκ : 1 ≤ κ) :
    ∃ Λ₀ η₀ C'' M' : ℝ, 0 < η₀ ∧ ∀ (P₀ : BorderedOperator d U Q)
      (P : ∀ i, BorderedOperator d (U' i) (Q' i))
      (R : BorderedOperator d (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i)) (x ρ : ι → ℝ) (Λ η : ℝ),
      P₀.IsAdmissible n C → (∀ i, (P i).IsAdmissible n C) → P₀.IsInvertible M →
      (∀ i, (P i).IsInvertible M) → IsMarking R.marks → R.marks.card ≤ n' →
      IsWeight R.marks C' R.weight → ContinuousOn R.term (upperHalf \ R.marks) →
      (∀ j, ContinuousOn (R.vector j) (upperHalf \ R.marks)) → Λ₀ ≤ Λ → η ≤ η₀ →
      IsAssembled P₀ P R x ρ κ Λ η → R.IsAdmissible n' C'' ∧ R.IsInvertible M' := by
  set C'' : ℝ := κ ^ 3 * (|C| + 1) + |C'|
  obtain ⟨Λ₁, η₁, M', hη₁, key⟩ := exists_isInvertible_of_necks (ι := ι) (U₀ := U) (Q₀ := Q)
    (U := U') (Q := Q') d (max n n') (max C C'') κ M
  refine ⟨max Λ₁ 1, min η₁ 1, C'', M', lt_min hη₁ one_pos, fun P₀ P R x ρ Λ η h₀ h hM₀ hM hX hcard
    hw hterm hvec hΛ hη hp => ?_⟩
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le ((le_max_right _ _).trans hΛ)
  have hρ (i : ι) : Real.exp (-Λ) * ρ i < Real.exp Λ * ρ i :=
    mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (hp.pos i).2
  have hR : R.IsAdmissible n' C'' := by
    refine isAdmissible_of_isNear h₀ h hX hcard hw hκ (hη.trans (min_le_right _ _)) hp.isNear
      hp.isNear_inner (fun z hz => ?_) hterm hvec (fun j z hz => ⟨hp.vector_inl j z hz, ?_⟩)
      (fun i j z hz => ⟨hp.vector_inr i j z hz, ?_⟩) hp.form_eq (fun j z hz => ⟨fun i => ?_, ?_⟩)
      fun i j z hz => ⟨?_, ?_⟩
    · by_cases h₁ : ∀ i, Real.exp (-Λ) * ρ i < ‖z - x i‖
      · refine .inl ⟨h₁, fun h₂ => hz.2 (hp.mem_marks z h₂ ?_)⟩
        rintro i rfl
        have h₃ := h₁ i
        rw [sub_self, norm_zero] at h₃
        exact h₃.not_ge (mul_pos (Real.exp_pos _) (hp.pos i).2).le
      · push Not at h₁
        obtain ⟨i, hi⟩ := h₁
        exact .inr ⟨i, hi.trans_lt (hρ i), fun h₂ => hz.2 (hp.subset_marks i h₂)⟩
    · by_cases h₁ : ∀ i, Real.exp (-Λ) * ρ i < ‖z - x i‖
      · exact .inl h₁
      · push Not at h₁
        obtain ⟨i, hi⟩ := h₁
        exact .inr (hp.vector_eq_zero i j z hz.1 (hi.trans_lt (hρ i)))
    · exact (lt_or_ge ‖z - x i‖ (Real.exp Λ * ρ i)).imp_right fun h₁ =>
        hp.vector_inner_eq_zero i j z hz.1 ((hρ i).trans_le h₁)
    · exact (hρ i).trans_le (hp.le_form i j z hz)
    · exact hp.notMem_marks (.inl j) z (by rwa [hp.form_eq])
    · exact (hp.form_le i j z hz).trans_lt (hρ i)
    · exact hp.notMem_marks (.inr ⟨i, j⟩) z (by rwa [hp.form_eq])
  refine ⟨hR, ?_⟩
  have hp' := hp.mono ((le_max_left _ _).trans hΛ) (hη.trans (min_le_left _ _))
  refine key P₀ P R x ρ (h₀.mono (le_max_left _ _) (le_max_left _ _))
    (fun i => (h i).mono (le_max_left _ _) (le_max_left _ _))
    (hR.mono (le_max_right _ _) (le_max_right _ _)) hM₀ hM hp'.pos hp'.apart hp'.isNear
    hp'.isNear_inner hp'.vector_eq_zero hp'.vector_inner_eq_zero hp'.le_form hp'.form_le
    (fun j => ?_) hp'.form_eq
  refine (eLpNorm_congr_ae (g := 0) ?_).trans_le (by rw [eLpNorm_zero]; exact zero_le)
  filter_upwards [ae_mem_area R.marks R.weight] with z hz
  obtain j | ⟨i, j⟩ := j
  · simp [hp.vector_inl j z hz]
  · simp [hp.vector_inr i j z hz]

end ScaledHalfPlane.BorderedOperator
