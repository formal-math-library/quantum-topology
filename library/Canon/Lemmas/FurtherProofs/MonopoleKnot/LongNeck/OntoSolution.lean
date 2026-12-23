/-
The linearised equations at monopoles near glued pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OntoPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Splitting

/-!
# The linearised equations near glued pairs

Let monopoles on the halves of longer and longer necks have the same limits on the neck.  If the
linearised equations are onto at both, then in the end they are so at monopoles near the glued
pairs.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_surjective`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}

/-- **The linearised equations at monopoles near glued pairs are onto** if they are so on both
halves. -/
theorem IsStretching.eventually_surjective (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    {D' : Λ × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ}
    {D'' : Λ' × S''.pairs.jets →L[ℝ] Lp PairSpace 2 T''.volume × Φ'}
    (hD' : (P'.problem C').IsLinearization z D') (hD'' : (P''.problem C'').IsLinearization z' D'')
    (hs' : Surjective D') (hs'' : Surjective D'') {y : ∀ i, (Λ × Λ') × (M i → PairSpace)}
    (hy : ∀ᶠ i in l, ((P i).problem (C i)).IsSolution (y i))
    (hym : Tendsto (fun i => (y i).1) l (𝓝 (z.1, z'.1)))
    (hyd : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (y i).2 ((X i).glue z.2 z'.2)) :
    ∀ᶠ i in l, Surjective (((P i).problem (C i)).linearization (y i)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ := l.nonempty_of_neBot.some
  have := FiniteDimensional.complete ℝ Λ
  have := FiniteDimensional.complete ℝ Λ'
  have := FiniteDimensional.complete ℝ Φ
  have := FiniteDimensional.complete ℝ Φ'
  have h1 : ∀ᶠ i in l, ((P i).problem (C i)).IsLinearization (y i)
      (((P i).problem (C i)).linearization (y i)) := hy.mono fun i hi => by
    have hP := h.hasRegularEnds i
    obtain ⟨D, hD⟩ := (W i).exists_isLinearization hP.isRegular hP.hasEnds hi hP.isCondition
    rwa [hD.linearization_eq]
  have h2 := h.isSplitting hz (hy.mono fun _ hi => hi.isField) hym hyd
    (D := fun i => ((P i).problem (C i)).linearization (y i)) h1 hD' hD''
  have h3 := (LongNeck.isExhausting_pieces PairSpace X h.tendsto
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable
    (fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
    fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right).extend
      (U := Λ × Λ') (W := Φ × Φ')
  refine (h3.eventually_surjective h2 ?_).mono fun i h4 y => (h4 y).imp' _ fun _ => id
  exact surjective_beside (hs'.comp (ContinuousLinearEquiv.prodComm ℝ S'.pairs.jets Λ).surjective)
    (hs''.comp (ContinuousLinearEquiv.prodComm ℝ S''.pairs.jets Λ').surjective)

end FurtherProofs.MonopoleKnot
