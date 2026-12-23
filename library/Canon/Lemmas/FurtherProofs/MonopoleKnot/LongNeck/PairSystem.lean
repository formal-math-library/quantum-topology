/-
Pairs of monopoles of dimension zero on the halves of a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Pairs of monopoles of dimension zero

Monopoles of dimension zero on the halves of a four-manifold, with the same limits on the neck, are
counted up to gauge transformations of the halves.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsZeroPair`: pairs of monopoles of dimension zero.
* `FurtherProofs.MonopoleKnot.IsPairSystem`: representatives of these pairs.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
  (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)) (P' : Problem S'.theory Λ Φ)
  (P'' : Problem S''.theory Λ' Φ') (U' : Set Λ) (U'' : Set Λ') (c : ∀ k, (N₁ k).CriticalClass)
  (c' : ∀ k, (N₂ k).CriticalClass)

/-- The solutions `z.1` and `z.2` on the halves have dimension zero, their parameters are in `U'`
and `U''`, and they have the same limits on the neck.  Their limits at the other ends have the
classes `c` and `c'`. -/
structure IsZeroPair (z : (Λ × (L → PairSpace)) × (Λ' × (R → PairSpace))) : Prop extends
    IsMatched W' W'' P' P'' c c' z.1 z.2 where
  hasDimension_left : P'.HasDimension z.1 0
  hasDimension_right : P''.HasDimension z.2 0
  mem_left : z.1.1 ∈ U'
  mem_right : z.2.1 ∈ U''

/-- The pairs `z j` represent all pairs of solutions of dimension zero which have the same limits on
the neck, each once up to gauge transformations. -/
structure IsPairSystem {γ : Type*} (z : γ → (Λ × (L → PairSpace)) × (Λ' × (R → PairSpace))) :
    Prop where
  isZeroPair (j : γ) : IsZeroPair W' W'' P' P'' U' U'' c c' (z j)
  existsUnique (w) : IsZeroPair W' W'' P' P'' U' U'' c c' w →
    ∃! j, ((z j).1.1 = w.1.1 ∧ IsGaugeEquivalent T' (z j).1.2 w.1.2) ∧
      (z j).2.1 = w.2.1 ∧ IsGaugeEquivalent T'' (z j).2.2 w.2.2

end FurtherProofs.MonopoleKnot
