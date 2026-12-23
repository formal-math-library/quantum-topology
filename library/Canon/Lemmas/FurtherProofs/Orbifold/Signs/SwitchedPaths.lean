/-
Switched equations over orbifolds on paths of vectors which are read as paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PairLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedSigns

/-!
# Switched equations on paths of vectors

Paths of vectors become paths of sections of a bundle through an isometry.  Over the cylinder, terms
which depend on two times become operators with slice terms.

## Main definition

* `FurtherProofs.Orbifold.weightedTerms U B δ`: the terms `B` read through the isometry `U`, for
  the products of the paths with `exp (δ t)`.
* `FurtherProofs.Orbifold.MetricFrame.earlyEnd T`: the early end of the cylinder.

## Main result

* `FurtherProofs.Orbifold.isSwitched_earlyEnd`: switched equations on paths of vectors.
-/

open Set Filter Topology Manifold UniformSpace MeasureTheory
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (LooksLike cylinderSymbol diagonal diagonal_apply hasRates_mul termCongr
  weightedTerm weightedTerm_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {U : S ≃ₗᵢ[ℝ] SmoothSection F} {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

variable (U B) in
/-- The terms of an equation read through the isometry `U`, for the products of the solutions with
`exp (δ t)`. -/
def weightedTerms (δ : ℝ) :
    C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :=
  ⟨fun z => termCongr U (B z) - δ • .id ℝ _, by fun_prop⟩

theorem weightedTerm_diagonal (δ : ℝ) (p q : EReal) :
    weightedTerm U (hasRates_mul δ) (diagonal B p q) = diagonal (weightedTerms U B δ) p q :=
  BoundedContinuousFunction.ext fun t => by
    rw [weightedTerm_apply, diagonal_apply, diagonal_apply]
    simp [weightedTerms]

/-- The operators over the cylinder with terms which depend on two times. -/
theorem evolution_weightedTerm (β : Fin n → V →L[ℝ] V) (δ : ℝ) (p q : EReal) :
    F.evolution β (weightedTerm U (hasRates_mul δ) (diagonal B p q)) =
      diagonalOperator (cylinderSymbol β) (weightedTerms U B δ) p q := by
  rw [weightedTerm_diagonal, MetricBundle.evolution_eq_lineOperator]
  rfl

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of an end carry the Borel sets. -/
local instance earlySliceMeasurable : MeasurableSpace N := borel N

/-- The slices of an end carry the Borel sets. -/
local instance earlySliceBorel : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U₀ : Submodule ℝ X} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {U : S ≃ₗᵢ[ℝ] SmoothSection F} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F}
  {ν : Seminorm ℝ (SmoothSection F)} {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

variable (T) in
/-- The early end of the cylinder. -/
abbrev MetricFrame.earlyEnd : T.cylinder.End I := T.cylinderEnd (-1) (by norm_num)

/-- **Switched equations** on paths of vectors. -/
theorem isSwitched_earlyEnd {δ : ℝ} {β : Fin n → V →L[ℝ] V} {h : IsSquareSpace Φ fun t => δ * t}
    {hφ : ContDiff ℝ ∞ fun t => δ * t} {D : EReal → EReal → X → X}
    (hD : ∀ p q, (h.weakSpaces hφ).Realises (D p q)
      (F.evolution β (weightedTerm U (hasRates_mul δ) (diagonal B p q))))
    (hD' : ∀ {ι : Type} {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ),
      Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀) →
        Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀) →
          LooksLike Φ ν l (fun i => D (p i) (q i)) c r U₀ (D p₀ q₀)) :
    IsSwitched (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (weightedTerms U B δ) h hφ ν D where
  realises p q :=
    evolution_weightedTerm (Ψ := T.earlyEnd) (F := F) (U := U) (B := B) β δ p q ▸ hD p q
  looksLike := hD'

end Slice

end FurtherProofs.Orbifold
