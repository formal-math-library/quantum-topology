/-
Evolution operators over the cylinder of an orbifold with late limits without a given eigenvalue.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EvolutionFredholm

/-!
# Evolution operators after an exponential weight

Let the vectors of an inner product space be the smooth sections of a bundle over a compact
orbifold, by an isometry which carries an operator to one of Dirac type.  Then an evolution equation
on paths of vectors gives a Fredholm operator on the sections of class `L²_1` over the cylinder, if
the limits are bounded below after an exponential weight.

## Main result

* `FurtherProofs.Orbifold.IsGappedTerm.isFredholm_evolution`
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasRates IsGappedTerm IsHyperbolic exists_isHyperbolic
  tendsto_weightedTerm_atBot tendsto_weightedTerm_atTop weightedTerm)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F}
  {β : Fin n → V →L[ℝ] V} {A : End ℝ S} {hA : SolvableOperator A} {φ : ℝ → ℝ} {a b : ℝ}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {K : ℝ → End ℝ S}

omit [CompactSpace N] in
/-- Operators over the cylinder of the empty orbifold are Fredholm. -/
private theorem isFredholm_of_isEmpty [IsEmpty N]
    (L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume) : L.IsFredholm := by
  have h1 : Subsingleton (Lp V 2 T.cylinder.volume) :=
    ⟨fun f g => Lp.ext (.of_forall fun p => isEmptyElim p)⟩
  have h2 : Subsingleton F.cylinder.jets := F.cylinder.injective_jetValue.subsingleton
  obtain ⟨e, rfl⟩ : L.IsInvertible := by
    rw [Subsingleton.elim L 0]
    exact ContinuousLinearMap.isInvertible_zero_iff.2 ⟨h2, h1⟩
  exact FloerAnalysis.isFredholm_equiv e

/-- **Operators on paths of vectors** are Fredholm over the cylinder after an exponential weight, if
the early limit with the weight is bounded below. -/
theorem IsGappedTerm.isFredholm_evolution {B₀ : Completion S →L[ℝ] Completion S}
    (h : IsGappedTerm hA b B₀ K B) (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic (-A) (B₀ - a • .id ℝ _) c) (hφ : HasRates φ a b) :
    ContinuousLinearMap.IsFredholm (F.evolution β (weightedTerm U hφ B)) := by
  rcases isEmpty_or_nonempty N with h0 | h0
  · exact isFredholm_of_isEmpty _
  obtain ⟨B₁, Q, Q', hB₁, hQ, hQ', hgap⟩ := h.exists_tendsto_atTop
  obtain ⟨d, hd, h₁⟩ := exists_isHyperbolic hA.toRegularOperator.neg hQ hQ' hgap
  have hcd := lt_min hc hd
  have h1 (v : S) : hβ.operator (U v) = U ((-A) v) := by
    rw [LinearMap.neg_apply, map_neg, ← hβA, LinearMap.neg_apply, neg_neg]
  exact hβ.isFredholm_evolution hs hcl (tendsto_weightedTerm_atBot hφ h.tendsto_atBot)
    (tendsto_weightedTerm_atTop hφ hB₁) hcd ((h₀.mono hcd.le (min_le_left _ _)).termCongr h1)
      ((h₁.mono hcd.le (min_le_right _ _)).termCongr h1)

end FurtherProofs.Orbifold
