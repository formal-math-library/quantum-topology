/-
Framings of equations on slow paths over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowEquations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DecayingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTransport

/-!
# Framings on slow paths over orbifolds

The equations which orient trajectories are defined on slow paths, which decay late and grow less
than every exponential early.  If the limits of an equation have no imaginary eigenvalue, then it
can be solved on slow paths if it can be solved on paths which decay at both ends, and its solutions
decay.  So it has framings without unknowns which are positive on a basis of the solutions.  An
equation with complex linear terms has a complex framing.

## Main results

* `FurtherProofs.Orbifold.IsSlowSpace.exists_isFraming_isPositiveOn`: framings which are
  positive on solutions.
* `FurtherProofs.Orbifold.IsSlidingTerm.exists_isComplexFraming`: complex framings.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot
  (HasGap HasSmoothCore IsBoundedTerm IsGappedTerm IsOrderZero IsPathOperator IsSlidingTerm
  IsSlowSpace WeakSpaces corner fasterPart_le hasRates_weightExponent)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U U₁ : Submodule ℝ X} {D : X → X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {Φ₁ : U₁ →ₗ[ℝ] ℝ → SmoothSection F} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A} {K : ℝ → End ℝ (SmoothSection F)}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (h : IsSlowSpace hA Φ 0)
  (h₁ : InstantonKnot.IsPathSpace hA Φ₁ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ))
    fun i _ => (i : ℝ))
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
  have h4 := IsPathSpace.isSquareSpace ⟨h₁.injective, h₁.mem_range_iff⟩
    (IsPathSpace.memLp ⟨h₁.injective, h₁.mem_range_iff⟩)
  subst hΦ
  have h5 : IsSquareSpace (Φ ∘ₗ Submodule.inclusion hU) (weightExponent (min η₀ γ) 0) :=
    ⟨h4.injective, h4.continuous, fun u => (IsSlowSpace.isSquareSpace h hη hφ).memLp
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

omit h h₁ hΦ hc hK hD hB₀ hB₁ g₀ g₁ hs hcl hβA

/-- **Complex framings** of equations on slow paths. -/
theorem IsSlidingTerm.exists_isComplexFraming {k k' : EReal → EReal → End ℝ (SmoothSection F)}
    {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
    (hk : IsSlidingTerm hA k B) (hk' : ∀ p q (v : SmoothSection F), (B (p, q)).adjoint v = k' p q v)
    (hc : HasSmoothCore hA) (h : IsSlowSpace hA Φ 0) {D : EReal → EReal → X → X}
    (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
    (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : -hβ.operator = A) {J : End ℝ (SmoothSection F)} (hJ : IsBoundedTerm hA J)
    (hJJ : ∀ v, J (J v) = -v) {p q : EReal} (hJk : ∀ (t : ℝ) (v : SmoothSection F),
      A (J v) - k (t + p) (t + q) (J v) = J (A v - k (t + p) (t + q) v)) {τ : X → X}
    (hτ : ∀ u v : U, (Φ v = fun t => J (Φ u t)) → τ u = v) {Q₀ : Set (X → ℝ)}
    (hQ : ∀ l ∈ Q₀, IsLinearMap ℝ fun u : U => l u) (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0)
    (hQτ : ∀ l ∈ Q₀, (fun u => -l (τ u)) ∈ Q₀) :
    ∃ c : Border X X, c.IsComplexFraming (D p q) τ τ U U Q₀ := by
  borelize N
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((IsSlidingTerm.eventually_realises hk hk' hc h hD hβ hs hcl hβA).and
    (IsSlidingTerm.eventually_isFraming hk hk' hc h hD hβ hs hcl hβA hQ)).and
      self_mem_nhdsWithin |>.exists
  obtain ⟨h3, h4⟩ := h1 hδ p q
  obtain ⟨b, hb⟩ := h4.exists_isFraming h3
    (fun l hl => ((hQ l hl).mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear)
    fun u hu => hsep u (fasterPart_le hu)
  exact h.exists_isComplexFraming hc (hk.isOrderZero p q) (hD p q) hJ hJJ hJk hτ (h2 p q hb) hQ hsep
    hQτ

end FurtherProofs.Orbifold
