/-
Transport along equations over an orbifold whose terms change from late to early times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTransport

/-!
# The transported sign of equations on slow paths

The terms of equations on slow paths over a closed orbifold depend on two times.  One of them moves
from late to early times, the other one back, and all paths are moved in time by the same amount.
Then each pair of borders has exactly one sign for all large times: the product of the signs of the
four borders over the cylinder after a small exponential weight.

## Main result

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign_iff`: this product.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot
  (AreLocalForms BorderFunction HasSmoothCore IsPathOperator IsSlidingTerm IsSlowSpace IsTimeShift
  IsWeakEigenvector WeakSpaces cylinderSymbol fasterPart orderSize)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.IsSlidingTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X}

/-- **The transported sign** of borders of equations whose terms depend on two times is the product
of their signs over the cylinder. -/
theorem eventually_transportSign_iff (h : IsSlidingTerm hA k B)
    (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
    (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
    (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
    (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : -hβ.operator = A)
    (hgap : ∀ τ x y, IsWeakEigenvector (-A + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {m : ℕ}
    {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀) {τ : ℝ → X → X}
    (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w)
    (hQτ : ∀ l ∈ Q₀, ∀ c, (fun u => l (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0) (hτ₀ : IsTimeShift τ)
    (hU : ∀ c, ∀ u ∈ U, τ c u ∈ U) {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (τ (-T) u) = τ (-T) (O T r u)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)},
      AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (.id ℝ V) (.id ℝ V)
        F.isIdentification_translate γ σ →
      ∀ {x x' y y' : 𝓛}, γ x = B (⊤, ⊥) - δ • .id ℝ _ → γ x' = B (⊥, ⊥) - δ • .id ℝ _ →
      γ y = B (⊤, ⊤) - δ • .id ℝ _ → γ y' = B (⊥, ⊤) - δ • .id ℝ _ →
      ∀ {b c f g : Border X X} {sb sc sf sg : ℤ},
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊤ 0) (σ y x) b sb →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊥ 0) (σ y' x') c sc →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊥) (σ x x') f sf →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊤) (σ y y') g sg →
        (∀ k, (fun u => b.Q u k) ∈ Q₀) → (∀ k, (fun u => c.Q u k) ∈ Q₀) →
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → (∀ k, (fun u => g.Q u k) ∈ Q₀) → b.m = 0 → Even c.m →
        Even c.n → ∀ s, (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) U U Q₀
          ((b.transport (τ T) (τ (-T))).append (f.transport (τ (-T)) (τ T)))
          ((c.transport (τ (-T)) (τ T)).append (g.transport (τ T) (τ (-T)))) s) ↔
            s = sb * sf * (sc * sg) := by
  filter_upwards [eventually_transportSign h h' hc hΦ hD hβ hs hcl hβA hgap hQ₀ hτ hQτ hsep]
    with δ h1 hδ 𝓛 γ σ hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc hf hg hbQ hcQ hfQ hgQ
      hm hcm hcn s
  have h2 := h1 hδ hσ hx hx' hy hy' hb hc hf hg hbQ hcQ hfQ hgQ hcm hcn
  rw [hm, zero_mul, pow_zero, one_mul] at h2
  have h3 := h2.mono fun T hT => (hτ₀.transportSign_iff hU hQτ (hO T)).2 hT
  constructor
  · rintro ⟨T₀, h4⟩
    obtain ⟨T, h5, h6⟩ := (h3.and (eventually_ge_atTop T₀)).exists
    exact (h4 T h6).eq_sign h5
  · rintro rfl
    exact eventually_atTop.1 h3

end FurtherProofs.Orbifold.IsSlidingTerm
