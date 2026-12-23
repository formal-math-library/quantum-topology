/-
Operators of Dirac type with given limits at the ends of an orbifold, for all metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DiracEnds

/-!
# Limits at the ends of orbifolds for all metrics

Operators over the cylinders over the ends of an orbifold are given which do not depend on the time
and are invertible.  For each metric which is the given one off a compact set there are operators of
first order with these limits.  They move with the metric, so coherent signs for all metrics exist.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.metricOperator_one`: the operator for the given
  metric.
* `FurtherProofs.Orbifold.IsParallelSymbol.hasEnds_isMoving`: the limits for all metrics.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (HasEnds IsMoving endClass symbolMap symbolMap_apply translate)

private theorem isFredholm_add_add_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c : E →L[ℝ] F} (h : (c + b).IsFredholm) :
    (a + b + (c - a)).IsFredholm := by
  rwa [add_right_comm, add_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The operator for the given metric. -/
theorem MetricBundle.metricOperator_one {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V}
    {a : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (ha : Continuous a)
    {γ : Fin n → V →L[ℝ] W} (h : a 1 = symbolMap γ) :
    F.metricOperator ha 1 = F.diracOperator γ 0 := ContinuousLinearMap.ext fun J => Lp.ext <| by
  filter_upwards [coeFn_fieldMulL ((1 : T.Metric).memLp ha T.volume) (F.jetGradient J),
    coeFn_diracOperator_zero (γ := γ) J] with x h1 h2
  exact h1.trans (((congrArg (fun a => a (F.jetGradient J x)) h).trans (symbolMap_apply _ _)).trans
    h2.symm)

variable [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ W] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {τ : M → ℝ} {Φ : κ → T.End J} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W}
  {β : Fin n → S →L[ℝ] S} {F : MetricBundle T V} {F' : MetricBundle T W}
  {F₁ : ∀ k, MetricBundle (Φ k).frame S} {G : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  {a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (PiLp 2 fun _ : Fin (n + 1) => V) →L[ℝ] W}
  {𝓛 : κ → Type*}
  {b : ∀ k, 𝓛 k → Completion (SmoothSection (F₁ k)) →L[ℝ] Completion (SmoothSection (F₁ k))}

/-- **Operators with given limits at the ends** for all metrics.  Changes of the metric keep
Fredholm operators by assumption. -/
theorem IsParallelSymbol.hasEnds_isMoving (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ)
    (h : IsEndSystem τ Φ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
    (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hG : ∀ k c, (G k).IsIdentification (G k) (translate (Φ k).Slice c))
    (hG' : ∀ k, (G k).IsIdentification F (Φ k).map)
    (hρ : ∀ k, IsParallel (G k) (F₁ k).cylinder ρ.toLinearEquiv.toLinearMap) (ha : Continuous a)
    (ha' : a 1 = symbolMap γ)
    (hf : ∀ b, F.IsLowerTerm b → (F.metricOperator ha 1 + b).IsFredholm →
      ∀ g, (F.metricOperator ha g + b).IsFredholm)
    (hb : ∀ k s, ((F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (b k s))).IsInvertible) :
    (∀ g : T.Metric, HasEnds atTop (fun k => h.pieces k W (hG k) (hG' k))
        (fun k r => MetricFrame.End.laterPieces W (hG k) r)
        (fun x => endClass atTop (fun k => h.pieces k W (hG k) (hG' k)) (F.metricOperator ha g)
          fun k => (F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (b k (x k))))
        fun k s t => (F₁ k).lineOperators (G k) γ ρ σ.symm (b k s) (b k t)) ∧
      ∀ x : ∀ k, 𝓛 k, IsMoving (F.metricOperator ha) fun g =>
        endClass atTop (fun k => h.pieces k W (hG k) (hG' k)) (F.metricOperator ha g)
          fun k => (F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (b k (x k))) := by
  have : SigmaCompactSpace M := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have e := MetricBundle.metricOperator_one (F := F) ha ha'
  refine (hγ.exists_isFredholm_mem_endClass hγ' h hF' hσ hβ hσβ hG hG' hρ).elim fun s hs =>
    hs.elim fun b₀ hb₀ => ?_
  have h1 (k : κ) := h.hasCylinder (hG k) (hG' k) (𝓛 := Option (𝓛 k)) (γ := γ) (L := ρ)
    (L' := σ.symm) (β := fun o => o.elim (s k • .id ℝ _) (b k)) (Option.rec (hb₀.2.2.1 k) (hb k))
  have h2 := (h.areEndCuts (W := W) hG hG').hasEnds_isMoving h1 (F.continuous_metricOperator ha)
    (z₀ := 1) (x₀ := fun _ => none) (T := F.metricOperator ha 1 + b₀)
    (fun g g' k => h.isSplitting_of_isSmallFarOut (hG k) (hG' k)
      (F.isSmallFarOut_metricOperator_sub ha _ (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous g
        g')) (by rw [e]; exact hb₀.2.2.2)
    fun g => isFredholm_add_add_sub (hf b₀ hb₀.1 (by rw [e]; exact hb₀.2.1) g)
  exact ⟨fun g => (h2.1 g).comp fun _ => some, fun x => h2.2 fun k => some (x k)⟩

end FurtherProofs.Orbifold
