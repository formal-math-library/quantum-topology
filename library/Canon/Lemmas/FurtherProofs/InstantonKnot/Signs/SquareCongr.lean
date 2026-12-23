/-
Operators on paths of vectors over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSpaces

/-!
# Paths of vectors over a cylinder

Let the vectors of an inner product space be the smooth sections of a bundle over a closed manifold,
by an isometry which carries an operator to one of Dirac type.  Then an evolution equation on paths
of vectors is realised by an operator on the sections of class `L²_1` over the cylinder, and this is
Fredholm if the limits are bounded below.

## Main definitions

* `FurtherProofs.InstantonKnot.IsGappedTerm hA b B₀ K B`: terms with limits, late without
  eigenvalues of real part `b`.
* `FurtherProofs.InstantonKnot.pathsCongr U Φ`: paths of vectors as paths of sections.

## Main results

* `FurtherProofs.InstantonKnot.IsGappedTerm.isFredholm_evolution`: the operator is Fredholm.
* `FurtherProofs.InstantonKnot.IsSquareSpace.realises_evolution`: it realises the equation.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] (U : S ≃ₗᵢ[ℝ] SmoothSection F)
  (Φ : U₀ →ₗ[ℝ] ℝ → S)

/-- The terms `K t` of order zero have the early limit `B₀`, and late a limit for which the operator
`-A + K t` has no eigenvalue of real part `b`. -/
structure IsGappedTerm {A : End ℝ S} (hA : SolvableOperator A) (b : ℝ)
    (B₀ : Completion S →L[ℝ] Completion S) (K : ℝ → End ℝ S)
    (B : ℝ →ᵇ Completion S →L[ℝ] Completion S) : Prop where
  isOrderZero : IsOrderZero hA K B
  tendsto_atBot : Tendsto B atBot (𝓝 B₀)
  exists_tendsto_atTop : ∃ (B₁ : Completion S →L[ℝ] Completion S) (Q Q' : End ℝ S),
    Tendsto B atTop (𝓝 B₁) ∧ (∀ v : S, B₁ v = Q v) ∧
      (∀ v : S, ContinuousLinearMap.adjoint B₁ v = Q' v) ∧
        ∀ τ x y, IsWeakEigenvector (-A + Q') b τ x y → x = 0 ∧ y = 0

/-- Paths of vectors as paths of sections. -/
def pathsCongr : U₀ →ₗ[ℝ] ℝ → SmoothSection F :=
  LinearMap.pi fun t => U.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj t ∘ₗ Φ

variable {U Φ} {β : Fin n → V →L[ℝ] V} {A : End ℝ S} {hA : SolvableOperator A} {φ : ℝ → ℝ}
  {a b : ℝ} {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {D : X → X} {K : ℝ → End ℝ S}

omit [MeasurableSpace N] [BorelSpace N] in
theorem coe_pathsCongr (u : U₀) (t : ℝ) : (pathsCongr U Φ u t : Completion (SmoothSection F)) =
    completionCongr U (Φ u t : Completion S) := (completionCongr_coe U _).symm

/-- **Operators on paths of vectors** are Fredholm over the cylinder after an exponential weight, if
the early limit with the weight is bounded below. -/
theorem IsGappedTerm.isFredholm_evolution [Nonempty N] {B₀ : Completion S →L[ℝ] Completion S}
    (h : IsGappedTerm hA b B₀ K B) (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic (-A) (B₀ - a • .id ℝ _) c) (hφ : HasRates φ a b) :
    ContinuousLinearMap.IsFredholm (F.evolution β (weightedTerm U hφ B)) := by
  obtain ⟨B₁, Q, Q', hB₁, hQ, hQ', hgap⟩ := h.exists_tendsto_atTop
  obtain ⟨d, hd, h₁⟩ := exists_isHyperbolic hA.toRegularOperator.neg hQ hQ' hgap
  have hcd := lt_min hc hd
  have h1 (v : S) : hβ.operator (U v) = U ((-A) v) := by
    rw [LinearMap.neg_apply, map_neg, ← hβA, LinearMap.neg_apply, neg_neg]
  exact hβ.isFredholm_evolution hs hcl (tendsto_weightedTerm_atBot hφ h.tendsto_atBot)
    (tendsto_weightedTerm_atTop hφ hB₁) hcd ((h₀.mono hcd.le (min_le_left _ _)).termCongr h1)
      ((h₁.mono hcd.le (min_le_right _ _)).termCongr h1)

/-- **Operators on paths of vectors** are realised over the cylinder, if weak solutions with a good
right hand side are good. -/
theorem IsSquareSpace.realises_evolution
    (h : IsSquareSpace (pathsCongr U Φ) φ) (hφ : HasRates φ a b) (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) (hK : IsOrderZero hA K B)
    (hlin : IsLinearMap ℝ fun u : U₀ => D u)
    (hD : ∀ u w : U₀, D u = w ↔ SolvesPath A K (Φ w) (Φ u))
    (hgood : ∀ (f : U₀) (x : ℝ → Completion S), x ∈ weightedBounded φ →
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion S)) x →
        ∃ u : U₀, (∀ t, (Φ u t : Completion S) = x t) ∧ SolvesPath A K (Φ f) (Φ u)) :
    (h.weakSpaces hφ.contDiff).Realises D (F.evolution β (weightedTerm U hφ B)) := by
  have hw (f : U₀) (x : ℝ → Completion S) :
      IsWeak toCompletion (-(toCompletion ∘ₗ (-hβ.operator)))
        ((termCongr U).compLeftContinuousBounded ℝ B)
        (fun t => (pathsCongr U Φ f t : Completion (SmoothSection F)))
        (fun t => completionCongr U (x t)) ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion S)) x := by
    simp only [coe_pathsCongr]
    exact isWeak_termCongr_iff hβA
  refine h.realises hφ.contDiff (A := -hβ.operator)
    (B := (termCongr U).compLeftContinuousBounded ℝ B) (fun v w => ?_) (hβ.isTimeOperator hs hcl)
    (fun t => rfl) hlin (fun u f hf => ?_) fun f x hx hx' => ?_
  · obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    rw [hβA, hβA, U.inner_map_map, U.inner_map_map]
    exact hA.isSymmetric v w
  · simpa only [coe_pathsCongr] using (hw f _).2 (hK.isWeak ((hD u f).1 hf))
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ → Completion S, x = fun t => completionCongr U (y t) :=
      ⟨fun t => (completionCongr U).symm (x t), funext fun t =>
        ((completionCongr U).apply_symm_apply _).symm⟩
    obtain ⟨hc, C, hC⟩ := hx
    obtain ⟨u, hu, hu'⟩ := hgood f y ⟨(completionCongr U).comp_continuous_iff.1 hc, C, fun t => by
      simpa only [← map_smul, (completionCongr U).norm_map] using hC t⟩ ((hw f y).1 hx')
    exact ⟨u, fun t => (coe_pathsCongr u t).trans (congrArg _ (hu t)), (hD u f).2 hu'⟩

end FurtherProofs.InstantonKnot
