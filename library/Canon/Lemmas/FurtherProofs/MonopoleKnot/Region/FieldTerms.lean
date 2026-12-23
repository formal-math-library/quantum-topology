/-
Monopole equations whose terms agree at fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Continuity

/-!
# Equations which agree at fields

The linearised monopole equations are determined by the pairs with compact support. So equations
whose terms agree at fields have the same linearisations, and they are regular together.

## Main results

* `FurtherProofs.MonopoleKnot.isLinearization_unique`: the linearised equations agree.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isRegularTo_of_term_eq`: **regular solutions**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Linearised equations** depend on the terms at fields only. -/
theorem isLinearization_unique {P P' : Problem S.theory Λ Φ} (hm : P'.metric = P.metric)
    (hc : P'.condition = P.condition) (hP : ∀ l v, S.theory.IsField v → P'.term l v = P.term l v)
    {z : Λ × (M → PairSpace)} (hz : S.theory.IsField z.2)
    {L L' : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} (h : P.IsLinearization z L)
    (h' : P'.IsLinearization z L') : L = L' := by
  have h1 (l : Λ) {w : M → PairSpace} (hw : S.pairs.IsSmooth w) (hw' : HasCompactSupport w)
      (s : ℝ) : P'.sliceEquation z (s • (l, w)) = P.sliceEquation z (s • (l, w)) := by
    obtain ⟨C, hC⟩ := hz.2
    obtain ⟨C', hC'⟩ := (hw.const_smul s).continuous_norm.bddAbove_range_of_hasCompactSupport
      (hw'.smul_left (f := fun _ => s)).norm
    have h2 : S.theory.IsField (z + s • (l, w)).2 := ⟨hz.1.add (hw.const_smul s), C + C', fun x =>
      (norm_add_le _ _).trans (add_le_add (hC x) (hC' ⟨x, rfl⟩))⟩
    funext x
    simp only [Problem.sliceEquation, Problem.equation, hm, hP _ _ h2]
  refine IsTestLinearization.eq (P := P')
    ⟨fun l => ?_, fun {J w} hw hJ => ?_, fun l J w hJ => ?_⟩ h'
  · simp only [h1 l MetricBundle.isSmooth_zero .zero]
    exact (h l 0 0 .zero).1
  · simp only [h1 0 hJ.isSmooth hw]
    exact (h 0 J w hJ).1
  · rw [hc]
    exact (h l J w hJ).2

/-- **Regular solutions** of equations depend on the terms at fields only. -/
theorem SpincBundle.Ends.isRegularTo_of_term_eq [FiniteDimensional ℝ Λ] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) (hN : ∀ k, (N k).IsRegular)
    {F F' : S.Family Λ} (hF : F.HasEnds W.toEnd) {c : Λ → (M → PairSpace) → Φ}
    (hc : S.theory.IsCondition c) (hm : F'.metric = F.metric)
    (ht : ∀ l v, S.theory.IsField v → F'.term l v = F.term l v) {K : Set (Λ × (M → PairSpace))}
    {k : ℤ} (h : (F.problem c).IsRegularTo K k) : (F'.problem c).IsRegularTo K k := by
  intro z hz L' hL' hL hk
  have hz' : (F.problem c).IsSolution z := by
    refine ⟨hz.1.isField, (funext fun x => ?_).trans hz.1.equation_eq_zero, hz.1.condition_eq_zero⟩
    exact congrArg₂ (· + ·) (by rw [Family.problem_metric, Family.problem_metric, hm])
      (congrFun (ht z.1 z.2 hz.1.isField) x).symm
  obtain ⟨L, h1⟩ := W.exists_isLinearization hN hF hz' hc
  obtain rfl := isLinearization_unique (P := F.problem c) (P' := F'.problem c) hm rfl ht hz'.isField
    h1 hL'
  exact h z ⟨hz', hz.2⟩ L h1 hL hk

end FurtherProofs.MonopoleKnot
