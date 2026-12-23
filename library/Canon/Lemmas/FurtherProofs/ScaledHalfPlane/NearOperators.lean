/-
Bounds of bordered operators that are near others.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierMap
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Placed

/-!
# Operators near others

A bordered operator that is near an admissible one on a part of the half plane has its bounds there,
up to a factor.  Nearness is invariant under real affine maps.

## Main results

* `ScaledHalfPlane.BorderedOperator.isNear_of_eq`: equal operators are near.
* `ScaledHalfPlane.BorderedOperator.IsNear.placed`: nearness at another scale.
* `ScaledHalfPlane.BorderedOperator.IsNear.norm_term_le`,
  `ScaledHalfPlane.BorderedOperator.IsNear.eLpNorm_le`,
  `ScaledHalfPlane.BorderedOperator.IsNear.sum_form_le`: the bounds.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

namespace ScaledHalfPlane

theorem IsWeight.mono {X : Finset ℂ} {C C' : ℝ} {w : ℂ → ℝ} (hw : IsWeight X C w) (h : C ≤ C') :
    IsWeight X C' w :=
  ⟨hw.contDiffOn, hw.pos, fun z hz => (hw.slope z hz).trans
    (mul_le_mul_of_nonneg_right h (hw.pos z hz).le)⟩

namespace BorderedOperator

variable {d N N' : ℕ} {U Q U' Q' U'' Q'' : Type*} {P : BorderedOperator d U Q}
  {R : BorderedOperator d U' Q'} {O O' : Set ℂ} {κ κ' η η' C C' : ℝ}

theorem IsAdmissible.mono (h : P.IsAdmissible N C) (hN : N ≤ N') (hC : C ≤ C') :
    P.IsAdmissible N' C' where
  isMarking := h.isMarking
  card_le := h.card_le.trans hN
  isWeight := h.isWeight.mono hC
  continuousOn_term := h.continuousOn_term
  norm_term_le z hz := (h.norm_term_le z hz).trans hC
  continuousOn_vector := h.continuousOn_vector
  eLpNorm_vector_le j := (h.eLpNorm_vector_le j).trans (ENNReal.ofReal_le_ofReal hC)
  form_mem := h.form_mem
  sum_form_le i := (h.sum_form_le i).trans hC

theorem IsInvertible.mono [Fintype U] [Fintype Q] {M M' : ℝ} (h : P.IsInvertible M) (hM : M ≤ M') :
    P.IsInvertible M' :=
  let ⟨e, he, h'⟩ := h
  ⟨e, he.trans hM, h'⟩

theorem IsNear.mono (h : P.IsNear R O κ η) (hO : O' ⊆ O) (hη : η ≤ η') : P.IsNear R O' κ η' := by
  obtain ⟨h₁, G, h₂, h₃, h₄⟩ := h
  refine ⟨fun z hz => h₁ z ⟨⟨hO hz.1.1, hz.1.2⟩, hz.2⟩, G,
    h₂.mono fun z hz => ⟨⟨hO hz.1.1, hz.1.2⟩, hz.2⟩, fun s hs => h₃ s ⟨hO hs.1, hs.2⟩,
    fun z hz => ?_⟩
  obtain ⟨h₅, h₆, h₇⟩ := h₄ z ⟨⟨hO hz.1.1, hz.1.2⟩, hz.2⟩
  exact ⟨h₅.trans hη, h₆.trans hη, h₇.trans hη⟩

/-- Operators that are equal on a part of the half plane are near there. -/
theorem isNear_of_eq {R : BorderedOperator d U' Q'} {O : Set ℂ} {κ η : ℝ} (hη : 0 ≤ η)
    (h : ∀ z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ),
      scale P.marks z ≤ κ * scale R.marks z ∧ scale R.marks z ≤ κ * scale P.marks z ∧
        R.weight z ≤ κ * P.weight z ∧ P.weight z ≤ κ * R.weight z)
    (hb : ∀ s : ℝ, (s : ℂ) ∈ O \ P.marks → R.boundary s = P.boundary s)
    (ht : ∀ z ∈ (O ∩ upperHalf) \ P.marks, R.term z = P.term z) : P.IsNear R O κ η := by
  refine ⟨h, fun _ => .id ℝ _, contDiffOn_const, fun s hs => ?_, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · rw [hb s hs]
    exact Submodule.map_id _
  · simpa using hη
  · rw [fderivWithin_const_apply, ContinuousLinearMap.opNorm_zero, mul_zero]
    exact hη
  · simpa [ht z hz] using hη

private theorem norm_fderivWithin_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {r : ℝ} (hr : 0 < r) (x : ℝ) {z : ℂ} (hz : z ∈ upperHalf)
    (hf : DifferentiableWithinAt ℝ f upperHalf ((z - x) / r)) :
    r * ‖fderivWithin ℝ (fun z => f ((z - x) / r)) upperHalf z‖ =
      ‖fderivWithin ℝ f upperHalf ((z - x) / r)‖ := by
  have h := (hf.hasFDerivWithinAt.comp z (hasFDerivWithinAt_affine r x upperHalf z)
    (mapsTo_affine hr x)).fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
  rw [← Function.comp_def f, h, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    mul_inv_cancel_left₀ hr.ne']

/-- Nearness is invariant under real affine maps: `R` is near an operator at another scale if it is
`S` at that scale, on the part `O`, and `S` is near. -/
theorem IsNear.placed {S : BorderedOperator d U'' Q''} (h : P.IsNear S O κ' η) (hO : IsOpen O)
    {x r m : ℝ} (hr : 0 < r)
    (hR : ∀ z ∈ ({z : ℂ | (z - x) / r ∈ O} ∩ upperHalf) \
        ((P.placed x r m).marks ∪ R.marks : Finset ℂ),
      scale (P.placed x r m).marks z ≤ κ * scale R.marks z ∧
      scale R.marks z ≤ κ * scale (P.placed x r m).marks z ∧
      R.weight z ≤ κ * (P.placed x r m).weight z ∧ (P.placed x r m).weight z ≤ κ * R.weight z)
    (hb : ∀ s : ℝ, (((s - x) / r : ℝ) : ℂ) ∈ O \ P.marks →
      R.boundary s = S.boundary ((s - x) / r))
    (ht : ∀ z ∈ upperHalf, (z - x) / r ∈ O \ P.marks →
      R.term z = (r : ℂ)⁻¹ • S.term ((z - x) / r)) :
    (P.placed x r m).IsNear R {z | (z - x) / r ∈ O} κ η := by
  obtain ⟨-, G, h₂, h₃, h₄⟩ := h
  have hm {z : ℂ} (hz : z ∉ (P.placed x r m).marks) : (z - x) / r ∉ P.marks := fun h =>
    hz (Finset.mem_image.2 ⟨_, h, mul_sub_div_add hr x z⟩)
  have hs {s : ℝ} : (((s - x) / r : ℝ) : ℂ) = (s - x) / r := by push_cast; rfl
  refine ⟨hR, fun z => G ((z - x) / r), h₂.comp (f := fun z : ℂ => (z - x) / r) (by fun_prop)
    fun z hz => ⟨⟨hz.1.1, mapsTo_affine hr x hz.1.2⟩, hm hz.2⟩, fun s hs' => ?_, fun z hz => ?_⟩
  · have h₅ : (((s - x) / r : ℝ) : ℂ) ∈ O \ P.marks := hs ▸ ⟨hs'.1, hm hs'.2⟩
    rw [hb s h₅, ← h₃ _ h₅, hs]
    rfl
  · have h₅ : (z - x) / r ∈ (O ∩ upperHalf) \ P.marks :=
      ⟨⟨hz.1.1, mapsTo_affine hr x hz.1.2⟩, hm hz.2⟩
    obtain ⟨h₆, h₇, h₈⟩ := h₄ _ h₅
    have h₉ : DifferentiableWithinAt ℝ G upperHalf ((z - x) / r) := by
      refine ((h₂ _ h₅).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
      rw [inter_sdiff_right_comm]
      exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
        ((hO.sdiff P.marks.finite_toSet.isClosed).mem_nhds ⟨h₅.1.1, h₅.2⟩)) self_mem_nhdsWithin
    have hsc : scale (P.placed x r m).marks z = r * scale P.marks ((z - x) / r) :=
      scale_image_eq hr x z
    refine ⟨h₆, ?_, ?_⟩
    · rwa [hsc, mul_right_comm, norm_fderivWithin_comp_affine hr x hz.1.2 h₉, mul_comm]
    · rw [hsc, ht z hz.1.2 ⟨h₅.1.1, h₅.2⟩]
      refine le_of_eq_of_le ?_ h₈
      change _ * ‖_ - (r : ℂ)⁻¹ • P.term ((z - x) / r)‖ = _
      rw [← smul_sub (r : ℂ)⁻¹ (S.term _) (P.term _), norm_smul, norm_inv,
        Complex.norm_of_nonneg hr.le, mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', one_mul]

/-- The terms of order zero. -/
theorem IsNear.norm_term_le (h : P.IsNear R O κ η) (hP : P.IsAdmissible N C) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ)) (hκ : 0 ≤ κ) :
    scale R.marks z * ‖R.term z‖ ≤ κ * (C + η) := by
  have hz' := hz.2
  simp only [Finset.coe_union, mem_union, not_or] at hz'
  obtain ⟨h₁, G, -, -, h₂⟩ := h
  have h₃ := (h₂ z ⟨hz.1, hz'.1⟩).2.2
  have h₄ := hP.norm_term_le z ⟨hz.1.2, hz'.1⟩
  have h₅ := scale_pos hP.isMarking.1 hz'.1
  refine (mul_le_mul_of_nonneg_right (h₁ z hz).2.1 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have h₆ := mul_le_mul_of_nonneg_left (norm_add_le (R.term z - P.term z) (P.term z)) h₅.le
  rw [sub_add_cancel, mul_add] at h₆
  linarith

/-- The norms of functions that live where the operators are near. -/
theorem IsNear.eLpNorm_le (h : P.IsNear R O κ η) (hP : P.IsAdmissible N C) (hR : IsMarking R.marks)
    (hR' : IsWeight R.marks C' R.weight) (hκ : 1 ≤ κ) {E : Type*} [NormedAddCommGroup E]
    {f g : ℂ → E} (hf : AEStronglyMeasurable f (volume.restrict upperHalf))
    (hg : AEStronglyMeasurable g (volume.restrict upperHalf))
    (hfg : ∀ z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ),
      g z = 0 ∨ z ∈ O ∧ ‖g z‖ ≤ κ * ‖f z‖) :
    eLpNorm g 4 (area R.marks R.weight) ≤
      ENNReal.ofReal (κ ^ 3) * eLpNorm f 4 (area P.marks P.weight) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  rw [show κ ^ 3 = κ * κ * κ by ring]
  refine eLpNorm_area_le hP.isMarking hR hP.isWeight hR' hf hg (mul_nonneg hκ0 hκ0) hκ ?_
  rw [← restrict_upperHalf_diff (P.marks ∪ R.marks)]
  filter_upwards [ae_restrict_mem (measurableSet_upperHalf.diff
    (P.marks ∪ R.marks).finite_toSet.measurableSet)] with z hz
  refine (hfg z hz).imp_right fun h₁ => ?_
  have h₂ := h.1 z ⟨⟨h₁.1, hz.1⟩, hz.2⟩
  have hz' := hz.2
  simp only [Finset.coe_union, mem_union, not_or] at hz'
  have h₃ := hP.isWeight.pos z ⟨hz.1, hz'.1⟩
  refine ⟨?_, h₂.1⟩
  calc R.weight z * ‖g z‖ ≤ κ * P.weight z * (κ * ‖f z‖) :=
        mul_le_mul h₂.2.2.1 h₁.2 (norm_nonneg _) (mul_nonneg hκ0 h₃.le)
    _ = κ * κ * (P.weight z * ‖f z‖) := by ring

/-- The added equations that read values where the operators are near. -/
theorem IsNear.sum_form_le (h : P.IsNear R O κ η) (hP : P.IsAdmissible N C)
    (hR : IsWeight R.marks C' R.weight) (hκ : 0 ≤ κ) {i : Q}
    (hi : ∀ z ∈ (P.form i).support, z ∈ O \ R.marks) :
    ((P.form i).sum fun z ℓ => ‖ℓ‖ / R.weight z) ≤ κ * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hP.sum_form_le i) hκ)
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have h₁ := hP.form_mem i z hz
  have h₂ := hP.isWeight.pos z h₁
  have h₃ := hR.pos z ⟨h₁.1, (hi z hz).2⟩
  have h₄ := (h.1 z ⟨⟨(hi z hz).1, h₁.1⟩, by
    simpa only [Finset.coe_union, mem_union, not_or] using ⟨h₁.2, (hi z hz).2⟩⟩).2.2.2
  rw [← mul_div_assoc, div_le_div_iff₀ h₃ h₂]
  nlinarith [norm_nonneg ((P.form i) z)]

end BorderedOperator

end ScaledHalfPlane
