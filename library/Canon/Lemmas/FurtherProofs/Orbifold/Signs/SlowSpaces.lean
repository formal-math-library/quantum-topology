/-
Spaces of paths which decay late and grow slowly early, as square integrable sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PathSpaces

/-!
# Spaces of slow paths over an orbifold

The paths of smooth sections over a closed orbifold which decay exponentially late and grow less
than every exponential early are square integrable over the cylinder after a small exponential
weight.  Evolution equations are realised on them by operators on the sections of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.IsSlowSpace.isSquareSpace`: the paths as square integrable sections.
* `FurtherProofs.Orbifold.exists_realises_evolution`: evolution equations.
-/

open Filter Manifold Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (HasRates HasSmoothCore IsOrderZero IsPathOperator IsSlowSpace
  IsWeakEigenvector cylinderSymbol hasRates_weightExponent termCongr_refl weightedTerm
  weightedTerm_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A} {X : Type*}
  [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ η : ℝ}
  {φ : ℝ → ℝ}

omit [T2Space N] [MeasurableSpace N] [BorelSpace N] in
/-- **The paths as square integrable sections** after a small weight. -/
theorem IsSlowSpace.isSquareSpace (h : IsSlowSpace hA Φ δ) (hη : 0 < η) (hφ : HasRates φ η δ) :
    IsSquareSpace Φ φ :=
  IsPathSpace.isSquareSpace ⟨h.injective, h.mem_range_iff⟩ (h.memLp hη hφ)

variable (hA) in
/-- **Evolution equations on slow paths** are realised over the cylinder after a small weight, which
only depends on the early limit. -/
theorem exists_realises_evolution (hc : HasSmoothCore hA)
    (hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0))
    (B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) : ∃ η₀ > 0,
    ∀ {δ η : ℝ} {φ : ℝ → ℝ} {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F}
      (h : IsSlowSpace hA Φ δ) (hη : 0 < η) (hφ : HasRates φ η δ) {K : ℝ → End ℝ (SmoothSection F)}
      {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {Q' : End ℝ (SmoothSection F)} {D : X → X}, η ≤ η₀ → IsOrderZero hA K B →
      Tendsto B atBot (𝓝 B₀) → Tendsto B atTop (𝓝 B₁) →
      (∀ v : SmoothSection F, ContinuousLinearMap.adjoint B₁ v = Q' v) →
      (∀ τ x y, IsWeakEigenvector (-A + Q') δ τ x y → x = 0 ∧ y = 0) → IsPathOperator A K Φ D →
      ((IsSlowSpace.isSquareSpace h hη hφ).weakSpaces hφ.contDiff).Realises D
        (F.evolution β (weightedTerm (.refl ℝ _) hφ B)) := by
  obtain ⟨η₀, hη₀, key⟩ := hA.toRegularOperator.exists_mem_weightedBounded B₀
  refine ⟨η₀, hη₀, fun {δ η φ U Φ} h hη hφ {K B B₁ Q' D} hle hK hB₀ hB₁ hQ' hgap hD => ?_⟩
  refine IsPathSpace.realises ⟨h.injective, h.mem_range_iff⟩ hφ.contDiff (h.memLp hη hφ) hc hK hD hL
    (fun t => ?_) fun r f x hf hx hw => ?_
  · rw [weightedTerm_apply, termCongr_refl]
  · obtain ⟨r', hr', hrr', h1⟩ := key B.continuous hB₀ hB₁ hQ' hgap hw r r.2
      (fun ε hε => hf ⟨ε, hε⟩) η hle (hφ.weightedBounded_le (hasRates_weightExponent η δ) hx)
    exact ⟨⟨r', hr'⟩, fun j => ⟨h1 j j.2, j, le_rfl, hrr'⟩⟩

end FurtherProofs.Orbifold
