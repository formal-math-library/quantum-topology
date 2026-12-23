/-
Operators over a cylinder with invertible limits are Fredholm operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSplit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitFredholm

/-!
# Operators over a cylinder with invertible limits

If the constant operators with the limits of an operator over a cylinder are invertible, it is a
Fredholm operator.

## Main definition

* `FurtherProofs.InstantonKnot.stopped σ c β b`: the path `b` up to the time `c`, and then `β`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isFredholm_of_mem_lineOperators`: the theorem.
* `FurtherProofs.InstantonKnot.MetricBundle.isOperatorClass_lineOperators`: the operators with two
  given limits are comparable.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Path

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The path `b` up to the time `c`, and from the time `c + 1` on the constant path `β`.  The time
is multiplied by `σ`. -/
def stopped (σ c : ℝ) (β : X) (b : ℝ →ᵇ X) : ℝ →ᵇ X :=
  .ofNormedAddCommGroup (fun t => β + max 0 (min 1 (c + 1 - σ * t)) • (b t - β)) (by fun_prop)
    (‖β‖ + (‖b‖ + ‖β‖)) fun t => (norm_add_le _ _).trans (add_le_add_right ((norm_smul _ _).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) ((Real.norm_of_nonneg (le_max_left _ _)).trans_le
        (max_le zero_le_one (min_le_left _ _)))).trans ((norm_sub_le _ _).trans
          (add_le_add_left (b.norm_coe_le_norm t) _)))) _)

variable {σ c t : ℝ} {β : X} {b : ℝ →ᵇ X}

theorem stopped_of_le (h : σ * t ≤ c) : stopped σ c β b t = b t := by
  change β + max 0 (min 1 (c + 1 - σ * t)) • (b t - β) = _
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul, add_sub_cancel]

theorem stopped_of_ge (h : c + 1 ≤ σ * t) : stopped σ c β b t = β := by
  change β + max 0 (min 1 (c + 1 - σ * t)) • (b t - β) = _
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul, add_zero]

theorem norm_stopped_sub_eq_zero (h : σ * t ≤ c) : ‖stopped σ c β b t - b t‖ = 0 := by
  rw [stopped_of_le h, sub_self, norm_zero]

theorem norm_stopped_sub_le : ‖stopped σ c β b t - b t‖ ≤ ‖b t - β‖ := by
  have h1 : stopped σ c β b t - b t = (max 0 (min 1 (c + 1 - σ * t)) - 1) • (b t - β) := by
    change β + max 0 (min 1 (c + 1 - σ * t)) • (b t - β) - b t = _
    rw [sub_smul, one_smul]
    abel
  rw [h1, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [le_max_left 0 (min 1 (c + 1 - σ * t))]
  · linarith [max_le zero_le_one (min_le_left 1 (c + 1 - σ * t))]

variable {ι : Type*} {l : Filter ι} {f : ι → ℝ}

theorem tendsto_stopped_of_atTop (h : Tendsto (fun i => σ * f i) l atTop) :
    Tendsto (fun i => stopped σ c β b (f i)) l (𝓝 β) :=
  tendsto_const_nhds.congr' <| (h.eventually_ge_atTop (c + 1)).mono fun _ hi =>
    (stopped_of_ge hi).symm

theorem tendsto_stopped_of_atBot (h : Tendsto (fun i => σ * f i) l atBot) {β' : X}
    (hb : Tendsto (fun i => b (f i)) l (𝓝 β')) :
    Tendsto (fun i => stopped σ c β b (f i)) l (𝓝 β') :=
  hb.congr' <| (h.eventually_le_atBot c).mono fun _ hi => (stopped_of_le hi).symm

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

open MetricFrame.End (laterPieces)

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
theorem MetricFrame.End.sign_mul_cancel_left (Ψ : T.End J) (t : ℝ) : Ψ.sign * (Ψ.sign * t) = t := by
  rw [← mul_assoc, Ψ.sign_mul_self, one_mul]

omit [FiniteDimensional ℝ W] in
theorem MetricBundle.const_mem_lineOperators
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.lineOperator F' γ L L' (.const ℝ β) ∈ F.lineOperators F' γ L L' β β :=
  ⟨_, tendsto_const_nhds, tendsto_const_nhds, rfl⟩

omit [FiniteDimensional ℝ W] in
/-- A path which converges at early times is followed by a constant path. -/
theorem MetricBundle.stopped_mem_lineOperators (c : ℝ)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : Tendsto (fun t => b (Ψ.sign * t)) atBot (𝓝 β₀)) :
    F.lineOperator F' γ L L' (stopped Ψ.sign c β₁ b) ∈ F.lineOperators F' γ L L' β₀ β₁ := by
  refine ⟨_, ?_, ?_, rfl⟩
  · exact tendsto_stopped_of_atBot (tendsto_id.congr fun t => (Ψ.sign_mul_cancel_left t).symm) hb
  · exact tendsto_stopped_of_atTop (tendsto_id.congr fun t => (Ψ.sign_mul_cancel_left t).symm)

/-- **Operators with invertible limits** are Fredholm operators. -/
theorem MetricBundle.isFredholm_of_mem_lineOperators
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (h₀ : (F.lineOperator F' γ L L' (.const ℝ β₀)).IsInvertible)
    (h₁ : (F.lineOperator F' γ L L' (.const ℝ β₁)).IsInvertible)
    {K : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) : IsFredholm K := by
  obtain ⟨b, hb₀, hb₁, rfl⟩ := hK
  refine isFredholm_of_isSplit (MetricFrame.End.isExhausting_laterPieces W hF' 0).exists_isBoundedBy
    (h₀.prodMap h₁) fun ε hε => ?_
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => 2 * (‖symbolMap γ‖ * (neckSlope / r) + ‖L'‖ * 0 * ‖L‖))
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : Ioi (0 : ℝ) => neckSlope / r) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (map_val_Ioi_atTop 0).le _
    simpa using (h3.const_mul ‖symbolMap γ‖).const_mul 2
  filter_upwards [h2.eventually_le_const hε] with r hr
  refine ⟨(F.lineOperator F' γ L L' (stopped Ψ.sign (3 / 2 * r) β₀ b)).prodMap
    (F.lineOperator F' γ L L' (stopped (-Ψ.sign) (3 / 2 * r) β₁
      (b.compContinuous ⟨(· + Ψ.sign * (2 * r - 2 * 0)), by fun_prop⟩))), ?_, ?_⟩
  · refine prodMap_mem_approximable (sub_mem_approximable_of_mem_lineOperators
      (const_mem_lineOperators β₀) (stopped_mem_lineOperators _ hb₀))
        (sub_mem_approximable_of_mem_lineOperators (const_mem_lineOperators β₁) ⟨_, ?_, ?_, rfl⟩)
    · refine tendsto_stopped_of_atTop ?_
      simpa only [neg_mul, Ψ.sign_mul_cancel_left] using tendsto_neg_atBot_atTop
    · refine tendsto_stopped_of_atBot ?_ ?_
      · simpa only [neg_mul, Ψ.sign_mul_cancel_left] using tendsto_neg_atTop_atBot
      · have h4 := hb₁.comp (tendsto_atTop_add_const_right atTop (2 * (r : ℝ) - 2 * 0) tendsto_id)
        refine h4.congr fun t => ?_
        change b (Ψ.sign * (t + _)) = b (Ψ.sign * t + _)
        rw [mul_add]
  · refine (isSplit_lineOperator hF' le_rfl (fun t ht => ?_) fun t ht => ?_).mono hr
    · exact (norm_stopped_sub_eq_zero (by linarith)).le
    · exact (norm_stopped_sub_eq_zero ht.le).le

/-- **Operators with two given limits** are comparable Fredholm operators. -/
theorem MetricBundle.isOperatorClass_lineOperators
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (h₀ : (F.lineOperator F' γ L L' (.const ℝ β₀)).IsInvertible)
    (h₁ : (F.lineOperator F' γ L L' (.const ℝ β₁)).IsInvertible) :
    IsOperatorClass (F.lineOperators F' γ L L' β₀ β₁) := by
  have h2 := stopped_mem_lineOperators (F' := F') (γ := γ) (L := L) (L' := L') (β₀ := β₀)
    (β₁ := β₁) (b := .const ℝ β₀) 0 tendsto_const_nhds
  exact isOperatorClass_of_isFredholm sub_mem_approximable_of_mem_lineOperators h2
    (isFredholm_of_mem_lineOperators hF' h₀ h₁ h2)

end FurtherProofs.InstantonKnot
