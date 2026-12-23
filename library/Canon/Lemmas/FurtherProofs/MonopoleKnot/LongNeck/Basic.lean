/-
Four-manifolds with spin-c structures which have a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism

/-!
# Long necks and monopoles

A four-manifold with a long neck consists of two others, some of whose ends are joined.  The data of
monopole Floer theory on these ends are the same, so spin-c structures and perturbed equations on
the two halves fit together.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsNeckOf X S W' W''`: the ends `.inl k` of `W'` and `W''` are joined
  in the neck `X`.
* `FurtherProofs.MonopoleKnot.HasOuterEnds X W' W'' W`: the other ends are the ends `W`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsHalf`: a family of perturbed equations on the
  manifold is one of equations on a half.
* `FurtherProofs.MonopoleKnot.TendsToConstants Φ x a`: the field `a` tends to constant fields.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- The ends `.inl k` of `W'` and `W''` are joined in the neck `X` of a manifold with the spin-c
structure `S`. -/
structure IsNeckOf (X : LongNeck T' s T'' s' T r) (S : SpincBundle T)
    (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)) : Prop where
  isIdentification_plus_left : S'.plus.IsIdentification S.plus X.left
  isIdentification_minus_left : S'.minus.IsIdentification S.minus X.left
  isIdentification_plus_right : S''.plus.IsIdentification S.plus X.right
  isIdentification_minus_right : S''.minus.IsIdentification S.minus X.right
  isEndTime_left : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s
  isEndTime_right : IsEndTime (fun k => (W''.toEnd (.inl k)).toMetricEnd) s'
  sign_eq (k : K) : ε' k = -ε k
  apply_neck (k : K) (t : ℝ) (y : (N k).Slice) : t ∈ Ioo 3 (2 * r + 3) →
    X.left (W'.map (.inl k) (ε k * t, y)) = X.right (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y))

/-- The ends `W` of a manifold with the neck `X` are the ends `.inr k` of its halves. -/
structure HasOuterEnds (X : LongNeck T' s T'' s' T r)
    (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂))
    (W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)) : Prop where
  apply_left (k : κ) (p : ℝ × (N₁ k).Slice) : p ∈ (W.map (.inl k)).source →
    W.map (.inl k) p = X.left (W'.map (.inr k) p)
  apply_right (k : κ') (p : ℝ × (N₂ k).Slice) : p ∈ (W.map (.inr k)).source →
    W.map (.inr k) p = X.right (W''.map (.inr k) p)

/-- On the half `j` of a manifold with a neck of length `2 r` the equations of the family `P` are
those of `P'`.  They are local in the time `s` from `R₀` on. -/
structure SpincBundle.Family.IsHalf {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (P : S.Family Λ) (P' : S'.Family Λ')
    (j : OpenPartialHomeomorph L M) (s : L → ℝ) (r R₀ : ℝ) (f : Λ → Λ') : Prop where
  metric_eq (l : Λ) (x : L) : s x < 2 * r → (P.metric l).toFun (j x) = (P'.metric (f l)).toFun x
  metric_eq_one (l : Λ') (x : L) : R₀ ≤ s x → (P'.metric l).toFun x = 1
  term_eq (l : Λ) {u : L → PairSpace} {v : M → PairSpace} {b : ℝ} : R₀ ≤ b → b ≤ 2 * r →
    (∀ x, s x < b → u x = v (j x)) → ∀ x, s x < b → P.term l v (j x) = P'.term (f l) u x

/-- On the ends `Φ k` the field `a` tends to the constant fields `x k`, up to a pair of class
`L²_2`. -/
def TendsToConstants [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] (Φ : K → S.End)
    (x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice) (a : M → PairSpace) : Prop :=
  ∃ (v : M → PairSpace) (J : S.pairs.secondJets) (t₀ : ℝ), S.pairs.IsSmooth v ∧
    S.pairs.IsSecondJet J.1 (fun y => a y - v y) ∧
      ∀ k t, t₀ < (Φ k).sign * t → (Φ k).time v t = 0 ∧ (Φ k).slice v t = x k

end FurtherProofs.MonopoleKnot
