/-
Operators over a cylinder which is moved or read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved

/-!
# Cylinders which are read backwards

If a cylinder is read backwards, the limits of the operators over it change their places.
Translations keep the signs of the operators with given limits.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.keepsSigns_lineOperators`: translations.
* `FurtherProofs.InstantonKnot.MetricBundle.lineOperators_neg`: a cylinder which is read
  backwards.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

section Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [CompleteSpace W] {Ψ : T.End J} {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
  {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Translations keep the signs** of the operators over a cylinder. -/
theorem keepsSigns_lineOperators {σ : BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
    (h : IsOperatorClass (F.lineOperators F' γ L L' β₀ β₁))
    (hσ : Orients (F.lineOperators F' γ L L' β₀ β₁) σ) (c : ℝ) :
    KeepsSigns (MetricFrame.End.moveJets hF' c) (Ψ.moveLp W c) (F.lineOperators F' γ L L' β₀ β₁)
      σ :=
  hσ.keepsSigns h (fun _ hK => moveLp_symm_comp_mem_lineOperators hF' hK (c / 2))
    (fun x => (MetricFrame.End.moveJets_moveJets hF' (c / 2) x).trans
      (congrArg (MetricFrame.End.moveJets hF' · x) (add_halves c)))
    fun x => (MetricFrame.End.moveLp_moveLp (c / 2) x).trans
      (congrArg (Ψ.moveLp W · x) (add_halves c))

end Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I N n} {V V' W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ε : ℝ} {hε : ε * ε = 1} {F : MetricBundle (T.cylinderEnd ε hε).frame V}
  {F' : MetricBundle (T.cylinderEnd ε hε).frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W}
  {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- **A cylinder which is read backwards** has the limits in the other order. -/
theorem lineOperators_neg (hε' : -ε * -ε = 1)
    (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    lineOperators (Ψ := T.cylinderEnd (-ε) hε') F F' γ L L' β₀ β₁ =
      F.lineOperators F' γ L L' β₁ β₀ := by
  have h1 (b : ℝ → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
      (fun t => b (-ε * t)) = (fun t => b (ε * t)) ∘ Neg.neg := funext fun t =>
    congrArg b (neg_mul_comm ε t)
  have h2 (b : ℝ → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
      Tendsto (fun t => b (-ε * t)) atBot (𝓝 β₀) ↔ Tendsto (fun t => b (ε * t)) atTop (𝓝 β₀) := by
    rw [h1, ← tendsto_map'_iff, map_neg_atBot]
  have h3 (b : ℝ → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
      Tendsto (fun t => b (-ε * t)) atTop (𝓝 β₁) ↔ Tendsto (fun t => b (ε * t)) atBot (𝓝 β₁) := by
    rw [h1, ← tendsto_map'_iff, map_neg_atTop]
  unfold lineOperators lineOperator
  refine Set.ext fun K => exists_congr fun b => ?_
  exact (and_congr (h2 b) (and_congr_left' (h3 b))).trans and_left_comm

end FurtherProofs.InstantonKnot.MetricBundle
