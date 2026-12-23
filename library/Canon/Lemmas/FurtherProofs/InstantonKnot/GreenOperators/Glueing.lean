/-
Operators over a line with a Green operator are glued.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits

/-!
# Operators with a Green operator are glued

The operators `1 + b R` whose terms have two given limits are comparable Fredholm operators if the
constant operators with these limits are invertible. Two operators with a common limit in the middle
are glued to one operator.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.isOperatorClass`: operators with given limits.
* `FurtherProofs.InstantonKnot.IsGreen.isSplitting_followed`: terms which follow each other.
* `FurtherProofs.InstantonKnot.IsGreen.isGlueing`: **operators are glued.**
* `FurtherProofs.InstantonKnot.IsGreen.exists_isMoving`: they move with their limits.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open ContinuousLinearMap (IsFredholm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {σ : ℝ} {β₀ β₁ β₂ : H →L[ℝ] H}
  {K K' : SquarePaths H →L[ℝ] SquarePaths H}

theorem const_mem_greenOperators (σ : ℝ) (R : SquarePaths H →L[ℝ] SquarePaths H) (β : H →L[ℝ] H) :
    greenOperator R (.const ℝ β) ∈ greenOperators σ R β β :=
  ⟨_, tendsto_const_nhds, tendsto_const_nhds, rfl⟩

private theorem mul_cancel_left (hσ : σ * σ = 1) (t : ℝ) : σ * (σ * t) = t := by
  rw [← mul_assoc, hσ, one_mul]

/-- A path which converges at early times is followed by a constant path. -/
private theorem stopped_mem (hσ : σ * σ = 1) (c : ℝ) {b : ℝ →ᵇ H →L[ℝ] H}
    (hb : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀)) :
    greenOperator R (stopped σ c β₁ b) ∈ greenOperators σ R β₀ β₁ := by
  refine ⟨_, ?_, ?_, rfl⟩
  · exact tendsto_stopped_of_atBot (tendsto_id.congr fun t => (mul_cancel_left hσ t).symm) hb
  · exact tendsto_stopped_of_atTop (tendsto_id.congr fun t => (mul_cancel_left hσ t).symm)

private theorem norm_stopped_le (σ c : ℝ) (β : H →L[ℝ] H) (b : ℝ →ᵇ H →L[ℝ] H) :
    ‖stopped σ c β b‖ ≤ ‖β‖ + (‖b‖ + ‖β‖) :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

private theorem tendsto_mul_div (C B : ℝ) :
    Tendsto (fun r : Ioi (0 : ℝ) => C * (B / r + 0)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun r : Ioi (0 : ℝ) => B / r) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (map_val_Ioi_atTop 0).le _
  simpa using (h3.add_const 0).const_mul C

variable [CompleteSpace H]

/-- **Operators with invertible limits** are Fredholm operators. -/
theorem IsGreen.isFredholm (hR : IsGreen R) (hσ : σ * σ = 1)
    (h₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (h₁ : (greenOperator R (.const ℝ β₁)).IsInvertible) (hK : K ∈ greenOperators σ R β₀ β₁) :
    IsFredholm K := by
  obtain ⟨b, hb₀, hb₁, rfl⟩ := hK
  obtain ⟨C, -, hC⟩ := hR.exists_isSplit hσ
  refine isFredholm_of_isSplit (isExhausting_timePieces hσ 0).exists_isBoundedBy (h₀.prodMap h₁)
    fun ε hε => ?_
  have h5 (r : Ioi (0 : ℝ)) : ‖b.compContinuous ⟨(· + σ * (2 * r - 2 * 0)), by fun_prop⟩‖ ≤ ‖b‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg b)).2 fun t => b.norm_coe_le_norm _
  filter_upwards [(tendsto_mul_div C (‖b‖ + 2 * ‖β₀‖ + 2 * ‖β₁‖)).eventually_le_const hε] with r hr
  refine ⟨(greenOperator R (stopped σ (3 / 2 * r) β₀ b)).prodMap
    (greenOperator R (stopped (-σ) (3 / 2 * r) β₁
      (b.compContinuous ⟨(· + σ * (2 * r - 2 * 0)), by fun_prop⟩))), ?_, ?_⟩
  · refine prodMap_mem_approximable (hR.sub_mem_approximable hσ
      (const_mem_greenOperators σ R β₀) (stopped_mem hσ _ hb₀))
        (hR.sub_mem_approximable hσ (const_mem_greenOperators σ R β₁) ⟨_, ?_, ?_, rfl⟩)
    · refine tendsto_stopped_of_atTop ?_
      simpa only [neg_mul, mul_cancel_left hσ] using tendsto_neg_atBot_atTop
    · refine tendsto_stopped_of_atBot ?_ ?_
      · simpa only [neg_mul, mul_cancel_left hσ] using tendsto_neg_atTop_atBot
      · have h4 := hb₁.comp (tendsto_atTop_add_const_right atTop (2 * (r : ℝ) - 2 * 0) tendsto_id)
        refine h4.congr fun t => ?_
        change b (σ * (t + _)) = b (σ * t + _)
        rw [mul_add]
  · have h6 := norm_nonneg β₀
    have h7 := norm_nonneg β₁
    refine (hC le_rfl (by linarith) ((norm_stopped_le _ _ _ _).trans (by linarith))
      ((norm_stopped_le _ _ _ _).trans (by linarith [h5 r])) (fun t ht => ?_)
        fun t ht => ?_).mono hr
    · exact (norm_stopped_sub_eq_zero (by linarith)).le
    · exact (norm_stopped_sub_eq_zero ht.le).le

/-- **Operators with two given limits** are comparable Fredholm operators. -/
theorem IsGreen.isOperatorClass (hR : IsGreen R) (hσ : σ * σ = 1)
    (h₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (h₁ : (greenOperator R (.const ℝ β₁)).IsInvertible) :
    IsOperatorClass (greenOperators σ R β₀ β₁) := by
  have h2 := stopped_mem (R := R) hσ (β₀ := β₀) (β₁ := β₁) (b := .const ℝ β₀) 0 tendsto_const_nhds
  exact isOperatorClass_of_isFredholm (hR.sub_mem_approximable hσ) h2 (hR.isFredholm hσ h₀ h₁ h2)

omit [CompleteSpace H] in
/-- **Operators split in the limit** if their terms do. -/
private theorem isSplitting_greenOperator (hR : IsGreen R) (hσ : σ * σ = 1) {a B : ℝ}
    {b : Ioi (0 : ℝ) → ℝ →ᵇ H →L[ℝ] H} {b' b'' : ℝ →ᵇ H →L[ℝ] H} (hb : ∀ r, ‖b r‖ ≤ B)
    (hb' : ‖b'‖ ≤ B) (hb'' : ‖b''‖ ≤ B)
    (h' : ∀ ε > 0, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ t, σ * t + 2 * a < 3 / 2 * r →
      ‖b' t - b r t‖ ≤ ε)
    (h'' : ∀ ε > 0, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ t, -σ * t < 3 / 2 * r →
      ‖b'' t - b r (t + σ * (2 * r - 2 * a))‖ ≤ ε) :
    IsSplitting atTop (timePieces hσ a) (fun r => greenOperator R (b r))
      ((greenOperator R b').prodMap (greenOperator R b'')) := fun ε hε => by
  obtain ⟨C, hC0, hC⟩ := hR.exists_isSplit hσ
  have h2 : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [(tendsto_mul_div C B).eventually_le_const (half_pos hε), h' _ h2, h'' _ h2]
    with r h1 h3 h4
  refine (hC h2.le (hb r) hb' hb'' h3 h4).mono ?_
  have h5 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [add_zero] at h1
  rw [mul_add]
  linarith

omit [CompleteSpace H] in
/-- **Terms which follow each other** give operators which split. -/
theorem IsGreen.isSplitting_followed (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    {b b' : ℝ →ᵇ H →L[ℝ] H} (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁))
    (hb' : Tendsto (fun t => b' (σ * t)) atBot (𝓝 β₁)) : IsSplitting atTop (timePieces hσ a)
      (fun r => greenOperator R (followed β₁ (-(σ * (2 * r - 2 * a))) b b'))
        ((greenOperator R b).prodMap (greenOperator R b')) := by
  have h2 (r : Ioi (0 : ℝ)) (t : ℝ) : σ * (t + -(σ * (2 * r - 2 * a))) =
      σ * t - (2 * r - 2 * a) := by
    rw [mul_add, mul_neg, mul_cancel_left hσ, ← sub_eq_add_neg]
  have h0 (c : ℝ) : ‖followed β₁ c b b'‖ ≤ ‖b‖ + (‖b'‖ + ‖β₁‖) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    exact (norm_add_le _ _).trans (add_le_add (b.norm_coe_le_norm t)
      ((norm_sub_le _ _).trans (add_le_add_left (b'.norm_coe_le_norm _) _)))
  refine isSplitting_greenOperator hR hσ (fun r => h0 _)
    (by linarith [norm_nonneg b', norm_nonneg β₁])
    (by linarith [norm_nonneg b, norm_nonneg β₁]) (fun ε hε => ?_) fun ε hε => ?_
  · have h3 := eventually_forall_norm_sub_le_of_atBot hσ hb' hε
    filter_upwards [(Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le).eventually h3] with
      r hr t ht
    exact (norm_sub_followed _ t b b').trans_le (hr _ (by rw [h2]; linarith))
  · have h3 := eventually_forall_norm_sub_le_of_atTop hσ hb hε
    have h4 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2 - 2 * a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le)
    filter_upwards [h4.eventually h3] with r hr t ht
    have h5 := norm_sub_followed' (β := β₁) (-(σ * (2 * r - 2 * a))) t b b'
    rw [neg_neg] at h5
    refine h5.trans_le (hr _ ?_)
    rw [mul_add, mul_cancel_left hσ]
    linarith

omit [CompleteSpace H] in
/-- The limits of terms which follow each other. -/
theorem tendsto_followed_terms (hσ : σ * σ = 1) (c : ℝ) {b b' : ℝ →ᵇ H →L[ℝ] H}
    (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁))
    (hb₁' : Tendsto (fun t => b' (σ * t)) atBot (𝓝 β₁))
    (hb₂ : Tendsto (fun t => b' (σ * t)) atTop (𝓝 β₂)) :
    Tendsto (fun t => followed β₁ c b b' (σ * t)) atBot (𝓝 β₀) ∧
      Tendsto (fun t => followed β₁ c b b' (σ * t)) atTop (𝓝 β₂) :=
  ⟨tendsto_followed (fun c => tendsto_atBot_add_const_right _ c tendsto_id) hσ _ hb₀ hb₁'
      (by rw [sub_self, add_zero]),
    tendsto_followed (fun c => tendsto_atTop_add_const_right _ c tendsto_id) hσ _ hb₁ hb₂
      (add_sub_cancel _ _)⟩

omit [CompleteSpace H] in
/-- **Operators are glued**: the limits in the middle have to agree. -/
theorem IsGreen.exists_isSplit_of_mem (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    (hK : K ∈ greenOperators σ R β₀ β₁) (hK' : K' ∈ greenOperators σ R β₁ β₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∃ G ∈ greenOperators σ R β₀ β₂,
      (timePieces hσ a r).IsSplit G (K.prodMap K') ε := by
  obtain ⟨b, hb₀, hb₁, rfl⟩ := hK
  obtain ⟨b', hb₁', hb₂, rfl⟩ := hK'
  filter_upwards [hR.isSplitting_followed hσ a hb₁ hb₁' ε hε] with r hr
  have h1 := tendsto_followed_terms hσ (-(σ * (2 * r - 2 * a))) hb₀ hb₁ hb₁' hb₂
  exact ⟨_, ⟨_, h1.1, h1.2, rfl⟩, hr⟩

omit [CompleteSpace H] in
/-- **An operator splits** into itself and its limit. -/
theorem IsGreen.isSplitting (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    (hK : K ∈ greenOperators σ R β₀ β₁) : IsSplitting atTop (timePieces hσ a) (fun _ => K)
      (K.prodMap (greenOperator R (.const ℝ β₁))) := by
  obtain ⟨b, -, hb, rfl⟩ := hK
  refine isSplitting_greenOperator hR hσ (B := ‖b‖ + ‖β₁‖) (fun _ => by linarith [norm_nonneg β₁])
    (by linarith [norm_nonneg β₁]) ((BoundedContinuousFunction.norm_const_le β₁).trans
      (by linarith [norm_nonneg b])) (fun ε hε => .of_forall fun r t _ => ?_) fun ε hε => ?_
  · exact (norm_eq_zero.2 (sub_self (b t))).trans_le hε.le
  · have h4 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2 - 2 * a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le)
    filter_upwards [h4.eventually (eventually_forall_norm_sub_le_of_atTop hσ hb hε)]
      with r hr t ht
    refine (norm_sub_rev _ _).trans_le (hr _ ?_)
    rw [mul_add, mul_cancel_left hσ]
    linarith

/-- **The operators are glued** from two others. -/
theorem IsGreen.isGlueing (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    (h₀ : (greenOperator R (.const ℝ β₀)).IsInvertible)
    (h₁ : (greenOperator R (.const ℝ β₁)).IsInvertible)
    (h₂ : (greenOperator R (.const ℝ β₂)).IsInvertible) :
    IsGlueing atTop (timePieces hσ a) (greenOperators σ R β₀ β₂) (greenOperators σ R β₀ β₁)
      (greenOperators σ R β₁ β₂) where
  isExhausting := isExhausting_timePieces hσ a
  whole := hR.isOperatorClass hσ h₀ h₂
  first := hR.isOperatorClass hσ h₀ h₁
  second := hR.isOperatorClass hσ h₁ h₂
  exists_isSplit hK hK' hε := hR.exists_isSplit_of_mem hσ a hK hK' hε

omit [CompleteSpace H] in
/-- Bounded terms with two limits which depend continuously on the limits. -/
theorem exists_terms (hσ : σ * σ = 1) {Z : Type*} [TopologicalSpace Z] {β₀ β₁ : Z → H →L[ℝ] H}
    (h₀ : Continuous β₀) (h₁ : Continuous β₁) : ∃ b : Z → ℝ →ᵇ H →L[ℝ] H, Continuous b ∧ ∀ z,
      Tendsto (fun t => b z (σ * t)) atBot (𝓝 (β₀ z)) ∧
      Tendsto (fun t => b z (σ * t)) atTop (𝓝 (β₁ z)) := by
  let χ : ℝ →ᵇ ℝ := stopped σ 0 0 (.const ℝ 1)
  have c0 : Tendsto (fun t => χ (σ * t)) atBot (𝓝 1) :=
    tendsto_stopped_of_atBot (tendsto_id.congr fun t => (mul_cancel_left hσ t).symm)
      tendsto_const_nhds
  have c1 : Tendsto (fun t => χ (σ * t)) atTop (𝓝 0) :=
    tendsto_stopped_of_atTop (tendsto_id.congr fun t => (mul_cancel_left hσ t).symm)
  let b (z : Z) : ℝ →ᵇ H →L[ℝ] H := χ • .const ℝ (β₀ z) + (1 - χ) • .const ℝ (β₁ z)
  have hb0 (z) : Tendsto (fun t => b z (σ * t)) atBot (𝓝 (β₀ z)) := by
    have h1 := (c0.smul_const (β₀ z)).add ((c0.const_sub 1).smul_const (β₁ z))
    rwa [one_smul, sub_self, zero_smul, add_zero] at h1
  have hb1 (z) : Tendsto (fun t => b z (σ * t)) atTop (𝓝 (β₁ z)) := by
    have h1 := (c1.smul_const (β₀ z)).add ((c1.const_sub 1).smul_const (β₁ z))
    rwa [zero_smul, zero_add, sub_zero, one_smul] at h1
  have hc : Continuous (BoundedContinuousFunction.const ℝ : (H →L[ℝ] H) → ℝ →ᵇ H →L[ℝ] H) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  exact ⟨b, ((continuous_const_smul χ).comp (hc.comp h₀)).add
    ((continuous_const_smul (1 - χ)).comp (hc.comp h₁)), fun z => ⟨hb0 z, hb1 z⟩⟩

/-- The operators move with their limits. -/
theorem IsGreen.exists_isMoving (hR : IsGreen R) (hσ : σ * σ = 1) {Z : Type*} [TopologicalSpace Z]
    {β₀ β₁ : Z → H →L[ℝ] H} (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (hi₀ : ∀ z, (greenOperator R (.const ℝ (β₀ z))).IsInvertible)
    (hi₁ : ∀ z, (greenOperator R (.const ℝ (β₁ z))).IsInvertible) :
    ∃ D, IsMoving D fun z => greenOperators σ R (β₀ z) (β₁ z) := by
  obtain ⟨b, hb, h2⟩ := exists_terms hσ h₀ h₁
  refine ⟨fun z => greenOperator R (b z), continuous_const.add
    (((FloerAnalysis.fibreMul volume 2).continuous.comp hb).clm_comp continuous_const),
      fun z => hR.isOperatorClass hσ (hi₀ z) (hi₁ z), ?_⟩
  rintro z _ ⟨a, ha, ha', rfl⟩ z'
  refine ⟨a + (b z' - b z), ?_, ?_, ?_⟩
  · have h1 := ha.add ((h2 z').1.sub (h2 z).1)
    rwa [add_sub_cancel] at h1
  · have h1 := ha'.add ((h2 z').2.sub (h2 z).2)
    rwa [add_sub_cancel] at h1
  · refine eq_sub_iff_add_eq'.1 ?_
    rw [greenOperator_sub, greenOperator_sub, add_sub_cancel_left]

end FurtherProofs.InstantonKnot
