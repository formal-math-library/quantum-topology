/-
Framings of equations on slow paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DecayingPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowEquations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder

/-!
# Framings on slow paths

The equations which orient trajectories are defined on slow paths, which decay late and grow less
than every exponential early.  If the limits of an equation have no imaginary eigenvalue, then it
can be solved on slow paths if it can be solved on paths which decay at both ends, and its solutions
decay.  So it has framings without unknowns which are positive on a basis of the solutions.  An
equation with complex linear terms is complex linear.

## Main results

* `FurtherProofs.InstantonKnot.IsSlowSpace.exists_isFraming_isPositiveOn`: framings which are
  positive on solutions.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U U₁ : Submodule ℝ X} {D : X → X}

section Complex

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T I : End ℝ S}
  {hT : SolvableOperator T}

section PathSpace

variable {ι κ : Type*} [Nonempty κ] {Φ : U →ₗ[ℝ] ℝ → S} {lo hi : ι → κ → ℝ}
  (h : IsPathSpace hT Φ lo hi) (hc : HasSmoothCore hT) {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} (hK : IsOrderZero hT K B)
  (hD : IsPathOperator T K Φ D) (hI : IsBoundedTerm hT I)

include h hc hK hD hI

end PathSpace

end Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [Nonempty N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F}
  {Φ₁ : U₁ →ₗ[ℝ] ℝ → SmoothSection F} {β : Fin n → V →L[ℝ] V} {A : End ℝ (SmoothSection F)}
  {hA : SolvableOperator A} {K : ℝ → End ℝ (SmoothSection F)}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (h : IsSlowSpace hA Φ 0)
  (h₁ : IsPathSpace hA Φ₁ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
  (hU : U₁ ≤ U) (hΦ : Φ₁ = Φ ∘ₗ Submodule.inclusion hU) (hc : HasSmoothCore hA)
  (hK : IsOrderZero hA K B) (hD : IsPathOperator A K Φ D) (hB₀ : Tendsto B atBot (𝓝 B₀))
  (hB₁ : Tendsto B atTop (𝓝 B₁)) (g₀ : HasGap A 0 B₀) (g₁ : HasGap A 0 B₁)
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : -hβ.operator = A)

include h h₁ hΦ hc hK hD hB₀ hB₁ g₀ g₁ hs hcl hβA

/-- **An equation on slow paths** can be solved if it can be solved on decaying paths. -/
private theorem exists_apply_eq_of_decaying (hon : ∀ f ∈ U₁, ∃ u ∈ U₁, D u = f) {f : X}
    (hf : f ∈ U) : ∃ u ∈ U, D u = f := by
  obtain ⟨γ, hγ, g₀⟩ := g₀.exists_pos hA.toRegularOperator
  obtain ⟨Q, Q', hQ, hQ', g₁⟩ := g₁
  have hgap (τ x y) := g₁ 0 τ x y abs_zero.le
  obtain ⟨η₀, hη₀, key⟩ := exists_realises_evolution (X := X) hA hc
    (hβA ▸ hβ.isTimeOperator hs hcl) B₀
  have hη := lt_min hη₀ hγ
  have hφ := hasRates_weightExponent (min η₀ γ) 0
  obtain ⟨c, hc₀, h2⟩ := g₀.exists_isHyperbolic hA.toRegularOperator
    ((abs_of_pos hη).trans_le (min_le_right _ _))
  have h3 := IsGappedTerm.isFredholm_evolution (U := .refl ℝ (SmoothSection F))
    ⟨hK, hB₀, B₁, Q, Q', hB₁, hQ, hQ', hgap⟩ hβ hs hcl (DFunLike.congr_fun hβA) hc₀ h2 hφ
  have h4 := IsPathSpace.isSquareSpace h₁ h₁.memLp
  subst hΦ
  have h5 : IsSquareSpace (Φ ∘ₗ Submodule.inclusion hU) (weightExponent (min η₀ γ) 0) :=
    ⟨h4.injective, h4.continuous, fun u => (h.isSquareSpace hη hφ).memLp
      (Submodule.inclusion hU u), h4.exists_eq_smul⟩
  exact (key h hη hφ (min_le_left _ _) hK hB₀ hB₁ hQ' hgap hD).exists_apply_eq_of_le
    h3.isClosed_range hU (h5.weakSpaces hφ.contDiff).denseRange_value
    (fun f hf => (hon f hf).imp fun u hu => ⟨hU hu.1, hu.2⟩) hf

/-- **Framings which are positive on solutions.**  Let `k` more equations make the operator on
decaying paths invertible, and let them be positive on the solutions `w`.  Then the operator on slow
paths has a framing by `k` equations which are positive on `w`. -/
theorem IsSlowSpace.exists_isFraming_isPositiveOn {E₁ F₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {P : WeakSpaces U₁ E₁ F₁} {k : ℕ}
    {S : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin k → ℝ)} (hP : P.Realises D (corner S))
    (hS : S.IsInvertible) {x : Fin k → E₁} {w : Fin k → U₁} (hx : ∀ j, P.incl (x j) = P.value (w j))
    (hx0 : ∀ j, (S (x j, 0)).1 = 0) (hdet : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det)
    {Q₀ : Set (X → ℝ)} (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hmul : ∀ c : ℝ, ∀ q ∈ Q₀, c • q ∈ Q₀) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ b : Border X X, b.IsFraming D U U Q₀ ∧ b.m = 0 ∧
      MonopoleFloer.IsPositiveOn b fun j => (w j : X) := by
  have h2 : LinearIndependent ℝ fun j => (S (x j, 0)).2 :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet.ne'
  obtain ⟨hon, w', hw', hker, hx'⟩ := MonopoleKnot.exists_basis_of_isInvertible hP hS
    (Basis.mk h2 (h2.span_eq_top_of_card_eq_finrank' (by simp)).ge)
  obtain rfl : w' = w := funext fun j => P.value_injective (by
    obtain ⟨y, hy, hy'⟩ := hx' j
    obtain ⟨rfl, -⟩ := Prod.mk_inj.1 (hS.injective
      (hy'.trans (Prod.ext (hx0 j).symm (Basis.mk_apply _ _ j)) : S (y, 0) = S (x j, 0)))
    exact hy.symm.trans (hx j))
  have hlin : IsLinearMap ℝ fun u : U => D u := h.isLinearMap hc hK hD
  refine MonopoleKnot.exists_isFraming_isPositiveOn (w := fun j => Submodule.inclusion hU (w' j))
    hlin (fun f hf => exists_apply_eq_of_decaying h h₁ hU hΦ hc hK hD hB₀ hB₁ g₀ g₁ hβ hs hcl hβA
      hon hf) hQ hmul hsep
    (hw'.map' _ (LinearMap.ker_eq_bot.2 (Submodule.inclusion_injective hU))) fun u =>
      ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h3 := (hker ⟨u, h.mem_of_apply_eq_zero h₁ hU hΦ hc hK hD hB₀ hB₁ g₀ g₁ u.2 h0⟩).1 h0
    have h4 := Submodule.mem_map_of_mem (f := Submodule.inclusion hU) h3
    rwa [Submodule.map_span, ← range_comp] at h4
  · have h3 : Submodule.span ℝ (range fun j => Submodule.inclusion hU (w' j)) ≤
        LinearMap.ker (hlin.mk' _) := Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact (hker (w' j)).2 (Submodule.subset_span ⟨j, rfl⟩))
    exact h3 h0

end FurtherProofs.InstantonKnot
