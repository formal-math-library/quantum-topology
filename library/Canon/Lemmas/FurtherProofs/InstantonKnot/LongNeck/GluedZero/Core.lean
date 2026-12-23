/-
Zeros of nonlinear maps on long necks.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cuttable
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SplitHalves

/-!
# Operators which split in the limit

* `FurtherProofs.InstantonKnot.LongNeck.isSplitting_of_isHalf`: operators split in the limit if
  they tend to operators on the halves which commute with functions of the time, up to their
  gradients.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold Metric

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}
  {D : ∀ i, (Λ' × Λ'') × (F i).jets →L[ℝ] Lp W 2 (T i).volume × (Φ' × Φ'')}
  {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}
  {D'' : Λ'' × F''.jets →L[ℝ] Lp W 2 T''.volume × Φ''} {C : ℝ}

/-- **Operators split in the limit** if they tend to operators on the halves which commute with
functions of the time, up to their gradients. -/
theorem isSplitting_of_isHalf [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
    [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ''] (hr : Tendsto r l atTop) (hs : Measurable s)
    (hs' : Measurable s') (hD' : CommutesWithTime s D' C) (hD'' : CommutesWithTime s' D'' C)
    (h' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).IsHalf (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (D i) D' ε)
    (h'' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).swap.IsHalf (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (D i) D'' ε) :
    IsSplitting l (fun i => ((X i).pieces W (hF' i) (hF'' i)).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).jets (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'' : _ →L[ℝ] _))) := by
  intro ε hε
  have hε' : 0 < ε / 20 := by positivity
  filter_upwards [h' _ hε', h'' _ hε', hD'.eventually_isCuttable X hr hs hε',
    hD''.eventually_isCuttable (fun i => (X i).swap) hr hs' hε',
    hr.eventually_ge_atTop (8 * neckSlope)] with i a1 a2 a3 a4 a5
  have h := isSplit_beside a1 a2 a3 a4 a5 hε'.le
  rwa [mul_div_cancel₀ ε (by norm_num : (20 : ℝ) ≠ 0)] at h

end FurtherProofs.InstantonKnot.LongNeck
