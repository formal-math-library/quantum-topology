/-
The places where four-manifolds with long necks and their halves are cut, for monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SliceEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Cuts of long necks and of ends

Some ends of two four-manifolds are joined in longer and longer necks.  Pairs on the whole
manifolds are cut in the middle of the neck and far out on the other ends, and pairs on the halves
are cut far out on their ends.  Then the pieces do not depend on the order of the cuts.

## Main results

* `FurtherProofs.MonopoleKnot.isUnion`: the metrics on the slices of the ends.
* `FurtherProofs.MonopoleKnot.areUnions`: the places of the cuts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The slice with its metric. -/
def SliceDatum.toMetricSlice (N : SliceDatum) : MetricSlice (𝓡 3) 3 where
  Slice := N.Slice
  frame := N.metric

theorem SliceDatum.isIdentification_pairs_translate (N : SliceDatum) (c : ℝ) :
    N.spinc.pairs.IsIdentification N.spinc.pairs (translate N.toMetricSlice.Slice c) :=
  SpincBundle.isIdentification_pairs ((sliceSpinors N.isLocalFrameOn N.contMDiff_field
    N.field_ne_zero).toMetricBundle.isIdentification_translate c)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The ends with the metrics of their slices. -/
def Ends.toMetricEnds {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : Ends T N ε) :
    MetricSlice.Ends T (fun k => (N k).toMetricSlice) ε where
  sign_mul_self := W.sign_mul_self
  map := W.map
  mem_source_map := W.mem_source_map
  isIdentification := W.isIdentification
  time := W.time
  isEndSystem := W.isEndSystem

variable [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {s : L → ℝ} {s' : R → ℝ} {S' : SpincBundle T'} {S'' : SpincBundle T''} {K κ κ' : Type*}
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- Long necks with spin-c structures are long necks between ends with given slices. -/
theorem isUnion {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {S : SpincBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}
    {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) :
    MetricSlice.IsUnion (A := SliceDatum.toMetricSlice) X W'.toEnds.toMetricEnds
      W''.toEnds.toMetricEnds W.toEnds.toMetricEnds where
  isEndTime_left := hX.isEndTime_left
  isEndTime_right := hX.isEndTime_right
  sign_eq := hX.sign_eq
  apply_neck := hX.apply_neck
  apply_left := hW.apply_left
  apply_right := hW.apply_right

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

/-- **The places where the manifolds and their halves are cut** are those of unions. -/
theorem areUnions (hr : Tendsto r l atTop) (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) :
    AreUnions (E₀ := fun N : SliceDatum => N.spinc.pairs.jets)
      (F₀ := fun N : SliceDatum => Lp PairSpace 2 N.metric.cylinder.volume) l atTop
      (fun i => (X i).pieces PairSpace
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
      W'.pieces W''.pieces (fun i => (W i).pieces) (fun i => ⟨r i, (X i).pos⟩)
      (fun k a => (SpincBundle.isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn
        (N k).contMDiff_field (N k).field_ne_zero).toMetricBundle.isIdentification_translate
          (ε k * a))).jetEquiv rfl rfl)
      fun k a => ((N k).metric.isIdentification_translate (ε k * a)).lpEquiv PairSpace rfl rfl := by
  have h := MetricSlice.areUnions (A := SliceDatum.toMetricSlice) (F := fun N => N.spinc.pairs)
    PairSpace SliceDatum.isIdentification_pairs_translate hr (fun i => isUnion (hX i) (hW i))
    (fun k => SpincBundle.isIdentification_pairs (W'.isIdentification_plus k))
    (fun k => SpincBundle.isIdentification_pairs (W''.isIdentification_plus k))
    (fun i k => SpincBundle.isIdentification_pairs ((W i).isIdentification_plus k))
    (fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
    fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right
  exact h

end FurtherProofs.MonopoleKnot
