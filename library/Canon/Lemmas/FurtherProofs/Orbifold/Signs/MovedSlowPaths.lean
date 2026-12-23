/-
Equations on slow paths over an orbifold whose terms depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSlowPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SquareCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedSigns

/-!
# Switched equations on slow paths

Over a cylinder, evolution equations on slow paths whose terms depend on two times are realised by
operators on the sections of class `L²_1` after each small exponential weight.  They look like each
other where their times are near, and their operators are Fredholm.

## Main results

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_isSwitched`: switched equations.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_isFredholm`: their operators.
-/

open Filter Manifold Module Set Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (HasSmoothCore IsGappedTerm IsHyperbolic IsPathOperator IsSlidingTerm IsSlowSpace
  cylinderSymbol diagonal diagonal_apply exists_isHyperbolic_sub_smul exists_tendsto_coe_add
  fasterPart_le fasterPaths hasRates_mul orderSize tendsto_diagonal)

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

namespace IsSlidingTerm

variable (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))

include h h' hc hΦ hD

/-- **Equations whose terms depend on two times are switched** after each small exponential
weight. -/
theorem eventually_isSwitched
    (hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0)) (m : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      IsSwitched (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β)
        (weightedTerms (.refl ℝ (SmoothSection F)) B δ)
        (IsSlowSpace.isSquareSpace (hΦ.faster hδ.le) hδ (hasRates_mul δ)) (hasRates_mul δ).contDiff
          (orderSize (S := SmoothSection F) hA m) D := by
  choose η hη h1 using fun z : EReal × EReal => exists_realises_evolution (X := X) hA hc hL (B z)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)), δ ≤ η z :=
    (eventually_all_finite (Set.toFinite _)).2 fun z _ => by
      filter_upwards [Ioo_mem_nhdsGT (hη z)] with δ hδ using hδ.2.le
  filter_upwards [h2, h.eventually_gap h' hc hΦ hD] with δ h2 h3 hδ
  have hD' (p q) : IsPathOperator A (fun t => k (t + p) (t + q)) (fasterPaths hA Φ δ) (D p q) :=
    fun u w => hD p q (Submodule.inclusion fasterPart_le u) (Submodule.inclusion fasterPart_le w)
  refine isSwitched_earlyEnd (fun p q => ?_) fun r hp hq => ?_
  · obtain ⟨a, ha, -, -, hp, -⟩ := exists_tendsto_coe_add p
    obtain ⟨b, hb, -, -, hq, -⟩ := exists_tendsto_coe_add q
    obtain ⟨-, z, hz, h4⟩ := h3 p q
    exact h1 (a, b) (hΦ.faster hδ.le) hδ (hasRates_mul δ) (h2 _ ⟨ha, hb⟩) (h.isOrderZero p q)
      (tendsto_diagonal hp hq) hz (h' z.1 z.2) h4 (hD' p q)
  · exact h.looksLike hc m (hΦ.faster hδ.le).contDiff_embed (fun p q v w =>
      ((hΦ.faster hδ.le).solvesPath_iff hc (h.isOrderZero p q) (hD' p q)).2) r hp hq

/-- **The operators over the cylinder are Fredholm** after each small exponential weight. -/
theorem eventually_isFredholm (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : -hβ.operator = A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q,
      (diagonalOperator (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β)
        (weightedTerms (.refl ℝ (SmoothSection F)) B δ) p q).IsFredholm := by
  have h0 (z : EReal × EReal) (v : SmoothSection F) : B z v = (k z.1 z.2 v : SmoothSection F) := by
    simpa [diagonal_apply] using (h.isOrderZero z.1 z.2).apply_coe 0 v
  choose η hη h1 using fun z : EReal × EReal =>
    exists_isHyperbolic_sub_smul hA.toRegularOperator.neg (h0 z) (h' z.1 z.2)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)), δ ≤ η z :=
    (eventually_all_finite (Set.toFinite _)).2 fun z _ => by
      filter_upwards [Ioo_mem_nhdsGT (hη z)] with δ hδ using hδ.2.le
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q, ∃ B₀ c, 0 < c ∧ IsGappedTerm hA δ B₀
      (fun t => k (t + p) (t + q)) (diagonal B p q) ∧
        IsHyperbolic (-A) (B₀ - δ • ContinuousLinearMap.id ℝ _) c := by
    filter_upwards [h2, h.eventually_gap h' hc hΦ hD, self_mem_nhdsWithin] with δ h2 h3 hδ p q
    obtain ⟨a, ha, -, -, hp, -⟩ := exists_tendsto_coe_add p
    obtain ⟨b, hb, -, -, hq, -⟩ := exists_tendsto_coe_add q
    obtain ⟨-, z, hz, h4⟩ := h3 p q
    obtain ⟨c, hc, h5⟩ := h1 (a, b) δ hδ (h2 _ ⟨ha, hb⟩)
    exact ⟨_, c, hc, ⟨h.isOrderZero p q, tendsto_diagonal hp hq, B z, k z.1 z.2, k' z.1 z.2, hz,
      h0 z, h' z.1 z.2, h4⟩, h5⟩
  filter_upwards [h3] with δ h3 p q
  obtain ⟨B₀, c, hc, h4, h5⟩ := h3 p q
  exact evolution_weightedTerm (Ψ := T.earlyEnd) (F := F) (U := .refl ℝ (SmoothSection F))
    (B := B) β δ p q ▸ IsGappedTerm.isFredholm_evolution h4 hβ hs hcl (fun v => by rw [hβA]; rfl) hc
      h5 (hasRates_mul δ)

end IsSlidingTerm

end FurtherProofs.Orbifold
