/-
Slices for the classes of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FirstOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SecondAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.TranslateChart

/-!
# Slices for monopoles

The monopoles on a manifold with cylindrical ends which are bounded with their derivatives form a
space with slices: near each of them the classes of monopoles are the small zeros of the equation
with gauge fixing.  It is enough that each monopole has a gauge transform with a slice map.

## Main result

* `FurtherProofs.MonopoleKnot.hasSlices`: the space of monopoles has slices.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory WithLp Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ}
  {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {e : κ → T.End J} {K' : Set M}

/-- A slice map gives a slice. -/
private theorem exists_isSlice (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v)) {z : boundedSolutions P K}
    {C : ℝ≥0} (hC : HasPhaseGap T (fun x => ((boundedPair z).2 x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => ((boundedPair z).2 x).snd))
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSlice S.targets K (boundedPair z) Ψ) :
    ∃ U, P.IsSlice (S.sliceSpaces hG hK' h1) (secondGaugeGroup T) boundedPair z Ψ U :=
  (exists_isTranslateChart hE he hG hK' h1 hP hterm hs z hC hb h).imp fun _ hU =>
    { toIsTranslateChart := hU
      isLinearization := h.isLinearization
      isPart := h.isPart
      eventually_linearization_mem := fun N hN =>
        (h.eventually_linearization_mem N hN).mono fun _ hx h0 _ hy =>
          (isTranslate_toJet_iff.1 hy).elim fun w hw => hw.2 ▸ hx h0 w hw.1
      eventually_inner_le := fun _ hk _ hc =>
        eventually_inner_le he hG hK' h1 hterm z hC h.isLinearization hk hc }

/-- **Slices for monopoles.**  Each monopole has a gap, and a gauge transform which has a slice map
and is bounded with two derivatives. -/
theorem hasSlices (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v))
    (hK : ∀ z ∈ P.solutions K, S.pairs.IsBounded z.2 →
      (∃ C, HasPhaseGap T (fun x => (z.2 x).snd) C) ∧
        ∃ (g : secondGaugeGroup T) (Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ),
          P.IsSecondSlice S.targets K (z.1, turn g.1 z.2) Ψ ∧
            S.plus.forms.IsBounded (S.plus.gradient fun x => (turn g.1 z.2 x).snd)) :
    P.HasSlices (S.sliceSpaces hG hK' h1) (K ∩ {z | S.pairs.IsBounded z.2}) (secondGaugeGroup T)
      (boundedPair (P := P) (K := K)) where
  range_eq := range_boundedPair
  exists_smul_eq_iff := exists_smul_eq_iff_boundedPair
  exists_isSlice z := by
    obtain ⟨⟨C, hC⟩, g, Ψ, h, hb⟩ := hK (boundedPair z) ⟨z.1.isSolution, z.1.mem⟩ z.2
    have hz : boundedPair (g⁻¹ • g • z) = boundedPair z := congrArg boundedPair (inv_smul_smul g z)
    have hb' : S.plus.forms.IsBounded (S.plus.gradient fun x =>
        ((boundedPair (g⁻¹ • g • z)).2 x).snd) :=
      isBounded_gradient_phase g⁻¹ (MetricBundle.isBounded_prod.1 (g • z).2).2 hb
    obtain ⟨Ψ', h'⟩ : ∃ Ψ', P.IsSecondSlice S.targets K (boundedPair (g⁻¹ • g • z)) Ψ' := by
      have h2 (g : secondGaugeGroup T) (z : boundedSolutions P K) :
          boundedPair (g • z) = ((boundedPair z).1, turn g.1 (boundedPair z).2) := rfl
      rw [h2, h2]
      exact hP.exists_isSecondSlice hterm hs ⟨(g • z).1.isSolution, (g • z).1.mem⟩ g⁻¹ h
    rw [hz] at hb' h'
    exact ⟨Ψ', exists_isSlice hE he hG hK' h1 hP hterm hs hC hb' h'⟩

end FurtherProofs.MonopoleKnot
