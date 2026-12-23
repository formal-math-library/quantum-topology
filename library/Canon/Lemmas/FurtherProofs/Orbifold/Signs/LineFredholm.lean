/-
Operators over a cylinder with invertible limits are Fredholm operators, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCompact
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSplit

/-!
# Operators over a cylinder with invertible limits over orbifolds

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isFredholm_of_mem_lineOperators`: the theorem.
* `FurtherProofs.Orbifold.MetricBundle.isOperatorClass_lineOperators`: the operators with two
  given limits are comparable.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (IsOperatorClass isFredholm_of_isSplit isOperatorClass_of_isFredholm neckSlope
  norm_stopped_sub_eq_zero stopped symbolMap tendsto_stopped_of_atBot tendsto_stopped_of_atTop
  translate)
open FurtherProofs.PropertyP
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {Ψ : T.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

omit [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless] in
/-- The sign of an end is its own inverse. -/
theorem MetricFrame.End.sign_mul_cancel_left (Ψ : T.End J) (t : ℝ) : Ψ.sign * (Ψ.sign * t) = t := by
  rw [← mul_assoc, Ψ.sign_mul_self, one_mul]

omit [FiniteDimensional ℝ W] [I.Boundaryless] in
theorem MetricBundle.const_mem_lineOperators
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.lineOperator F' γ L L' (.const ℝ β) ∈ F.lineOperators F' γ L L' β β :=
  ⟨_, tendsto_const_nhds, tendsto_const_nhds, rfl⟩

omit [FiniteDimensional ℝ W] [I.Boundaryless] in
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

end FurtherProofs.Orbifold
