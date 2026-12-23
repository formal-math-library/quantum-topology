/-
Families of equations on a neck which becomes longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Mul

/-!
# The same perturbations on a longer neck

A family of metrics and perturbations is given on a manifold with a long neck.  The neck becomes
longer, and the perturbations stay the same.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.longerFamily`: the family for the longer neck.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {X : LongNeck T' s T'' s' T r}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The family `P` on a neck which is longer by `a`.**  The perturbations are the same. -/
def JoinsEnds.longerFamily (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r)
    {a : ℝ} (ha : 0 ≤ a) (P : Family F Λ) : Family F Λ where
  metric l := X.longer S a * P.metric l
  isSmoothFamily_metric :=
    (MetricFrame.isSmoothFamily_const (X.longer S a)).mul P.isSmoothFamily_metric
  core := P.core ∪ {x | W.time x ≤ 0}
  isCompact_core := P.isCompact_core.union (W.isEndSystem.isCompact_le 0)
  metric_eq_one l x hx := by
    show (X.longer S a).toFun x * (P.metric l).toFun x = 1
    rw [hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 fun h => hx (.inr h)),
      P.metric_eq_one l fun h => hx (.inl h), one_mul]
  fixedTerm := P.fixedTerm
  Index := P.Index
  localTerm := P.localTerm
  hasCompactDomain := P.hasCompactDomain
  support_subset m := (P.support_subset m).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  isSeparated l x := (P.isSeparated l x).imp_left fun h => h.mono fun z hz =>
    congrArg ((X.longer S a).toFun z.2 * ·) hz

end FurtherProofs.InstantonKnot.LongNeck
