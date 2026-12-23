/-
Families of equations over orbifolds with a neck which becomes longer.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul

/-!
# The same perturbations on a longer neck over orbifolds

A family of metrics and perturbations is given on an orbifold with a long neck.  The neck becomes
longer, and the perturbations stay the same.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.IsLengthOf`: the data for one length of the neck.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longerFamily`: the family for the longer neck.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open FurtherProofs.InstantonKnot (Slab)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {X : LongNeck T' s T'' s' T r} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The datum `p` for the length `a` of the neck.  The metric for the length zero is `G`, and the
perturbation is `τ` for all lengths. -/
structure IsLengthOf (X : LongNeck T' s T'' s' T r) (S : Slab r) (G : T.Stretch)
    (τ : (M → FormSpace) → M → FormSpace) (a : ℝ) (p : Family F Unit) : Prop where
  metric_eq : p.metric () = X.longer S a * G
  term_eq {A : M → FormSpace} : F.IsConnection A → p.term () A = τ A

/-- **The family `P` on a neck which is longer by `a`.**  The perturbations are the same. -/
def JoinsEnds.longerFamily (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r)
    {a : ℝ} (ha : 0 ≤ a) (P : Family F Λ) : Family F Λ where
  metric l := X.longer S a * P.metric l
  isSmoothFamily_metric :=
    (MetricFrame.isSmoothFamily_const (X.longer S a)).mul P.isSmoothFamily_metric
  core := P.core ∪ {x | W.time x ≤ 0}
  isCompact_core := P.isCompact_core.union (W.isEndSystem.isCompact_le 0)
  metric_eq_one l {x} hx := by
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

end FurtherProofs.Orbifold.LongNeck
