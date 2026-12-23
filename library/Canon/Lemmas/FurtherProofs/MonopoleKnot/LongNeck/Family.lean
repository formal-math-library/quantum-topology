/-
Families of Seiberg-Witten equations on four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Families of equations on longer and longer necks

On both halves of a four-manifold with a long neck the metric, the perturbation and the conditions
are given.  Monopoles on the halves with the same limits in the neck are matched: they belong to
one monopole on the whole.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical`: far out on the ends the equations
  are those of cylinders.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.KeepsAllowed`: solutions have allowed limits if
  those at the incoming ends are allowed.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices`: families whose perturbations
  on the ends are regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds`: such families which keep the
  allowed pairs.
* `FurtherProofs.MonopoleKnot.IsStretching`: a family on longer and longer necks.
* `FurtherProofs.MonopoleKnot.IsMatched`: matched solutions on the halves.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.ExtendsGauge`: gauge transformations of some ends
  extend.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.comp`: subsequences.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ']

/-- The metrics of the family are given by positive symmetric matrices, and far out on the ends `W`
the perturbations are those of the slices.  Perturbations on different necks do not overlap. -/
structure SpincBundle.Family.IsCylindrical (P : S'.Family Λ) (W : S'.Ends N₁ ε₁) : Prop where
  posDef (l : Λ) (x : L) : ((P.metric l).toFun x).PosDef
  hasEnds : P.HasEnds W.toEnd
  isPerturbation_or_disjoint (m m' : P.Index) :
    (P.neckTerm m).toNeck.IsPerturbation (P.neckTerm m').toNeck ∨
      Disjoint (P.neckTerm m).support (P.neckTerm m').support

/-- Solutions whose limits at the incoming ends are allowed have allowed limits at all ends. -/
def SpincBundle.Family.KeepsAllowed (P : S'.Family Λ) (W : S'.Ends N₁ ε₁) : Prop :=
  ∀ (l : Λ) (v : L → PairSpace) (x : ∀ k, MonopoleFloer.Field (N₁ k).Slice),
    (P.problem fun _ _ => ()).IsSolution (l, v) → SpincBundle.IsAsymptotic W.toEnd v x →
      (∀ k, IsStationary (N₁ k).isLocalFrameOn (N₁ k).field (N₁ k).perturbation (x k)) →
        (∀ k, ε₁ k < 0 → x k ∈ (N₁ k).allowed) → ∀ k, x k ∈ (N₁ k).allowed

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] in
/-- Nothing is to be shown if all pairs are allowed. -/
theorem SpincBundle.Family.keepsAllowed_of_eq_univ {P : S'.Family Λ} {W : S'.Ends N₁ ε₁}
    (h : ∀ k, (N₁ k).allowed = univ) : P.KeepsAllowed W :=
  fun _ _ _ _ _ _ _ k => h k ▸ mem_univ _

/-- The perturbations of the family `P` are regular on the ends `W`, which each component has, and
`C` is a condition. -/
structure SpincBundle.Family.HasRegularSlices (P : S'.Family Λ) (W : S'.Ends N₁ ε₁)
    (C : Λ → (L → PairSpace) → Φ) : Prop extends P.IsCylindrical W where
  isRegular (k : κ) : (N₁ k).IsRegular
  exists_lt_time (t : ℝ) (U : Set L) : IsClopen U → U.Nonempty → ∃ x ∈ U, t < W.time x
  isCondition : S'.theory.IsCondition C

/-- The perturbations are regular on the ends, and the family keeps the allowed pairs. -/
structure SpincBundle.Family.HasRegularEnds (P : S'.Family Λ) (W : S'.Ends N₁ ε₁)
    (C : Λ → (L → PairSpace) → Φ) : Prop extends P.HasRegularSlices W C where
  keepsAllowed : P.KeepsAllowed W

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}

/-- On four-manifolds with longer and longer necks the equations of the families `P i` with the
conditions `C i` are those of `P'` and `P''` on the halves.  All necks lead from one half to the
other, or all pairs on them are allowed. -/
structure IsStretching (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂))
    (W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)) (P : ∀ i, (S i).Family (Λ × Λ'))
    (P' : S'.Family Λ) (P'' : S''.Family Λ') (C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ')
    (C' : Λ → (L → PairSpace) → Φ) (C'' : Λ' → (R → PairSpace) → Φ') : Prop where
  tendsto : Tendsto r l atTop
  isNeckOf (i : ι) : IsNeckOf (X i) (S i) W' W''
  hasOuterEnds (i : ι) : HasOuterEnds (X i) W' W'' (W i)
  hasRegularEnds (i : ι) : (P i).HasRegularEnds (W i) (C i)
  hasRegularEnds_left : P'.HasRegularEnds W' C'
  hasRegularEnds_right : P''.HasRegularEnds W'' C''
  sign_eq_or : (∀ k k', ε k = ε k') ∨ ∀ k, (N k).allowed = univ
  exists_isHalf : ∃ R₀, ∀ i, (P i).IsHalf P' (X i).left s (r i) R₀ Prod.fst ∧
    (P i).IsHalf P'' (X i).right s' (r i) R₀ Prod.snd ∧
    (∀ m v u, (S i).theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v ((X i).left x) = u x) → (C i m v).1 = C' m.1 u) ∧
    ∀ m v u, (S i).theory.IsField v → S''.theory.IsField u →
      (∀ x, s' x < R₀ → v ((X i).right x) = u x) → (C i m v).2 = C'' m.2 u

/-- **Subsequences** of longer and longer necks. -/
theorem IsStretching.comp {l : Filter ι} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
    {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : ∀ i, (S i).Family (Λ × Λ')}
    {P' : S'.Family Λ} {P'' : S''.Family Λ'} {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'}
    {C' : Λ → (L → PairSpace) → Φ} {C'' : Λ' → (R → PairSpace) → Φ'}
    (h : IsStretching l X W' W'' W P P' P'' C C' C'') {ι' : Type*} {l' : Filter ι'} {ψ : ι' → ι}
    (hψ : Tendsto ψ l' l) :
    IsStretching l' (fun i => X (ψ i)) W' W'' (fun i => W (ψ i)) (fun i => P (ψ i)) P' P''
      (fun i => C (ψ i)) C' C'' where
  tendsto := h.tendsto.comp hψ
  isNeckOf i := h.isNeckOf (ψ i)
  hasOuterEnds i := h.hasOuterEnds (ψ i)
  hasRegularEnds i := h.hasRegularEnds (ψ i)
  hasRegularEnds_left := h.hasRegularEnds_left
  hasRegularEnds_right := h.hasRegularEnds_right
  sign_eq_or := h.sign_eq_or
  exists_isHalf := h.exists_isHalf.imp fun _ h i => h (ψ i)

/-- The solutions `z` and `z'` on the halves have the same limits on the neck, and limits of the
classes `c` and `c'` at the other ends. -/
structure IsMatched (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)) (P' : Problem S'.theory Λ Φ)
    (P'' : Problem S''.theory Λ' Φ') (c : ∀ k, (N₁ k).CriticalClass)
    (c' : ∀ k, (N₂ k).CriticalClass) (z : Λ × (L → PairSpace)) (z' : Λ' × (R → PairSpace)) :
    Prop where
  left : P'.IsSolution z
  right : P''.IsSolution z'
  exists_limits : ∃ (x : ∀ k, MonopoleFloer.Field (N k).Slice)
    (y : ∀ k, MonopoleFloer.Field (N₁ k).Slice) (w : ∀ k, MonopoleFloer.Field (N₂ k).Slice),
    (∀ k, (N k).IsGenerator (x k)) ∧
    (∀ k, (c k).IsRepresentedBy (y k)) ∧
    (∀ k, (c' k).IsRepresentedBy (w k)) ∧
    SpincBundle.IsAsymptotic W'.toEnd z.2 (fun | .inl k => x k | .inr k => y k) ∧
    SpincBundle.IsAsymptotic W''.toEnd z'.2 (fun | .inl k => x k | .inr k => w k)

/-- Gauge transformations of the slices `N k` extend over the four-manifold, constant in time far
out on all ends. -/
def SpincBundle.Ends.ExtendsGauge (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) : Prop :=
  ∀ h : ∀ k, (N k).Slice → ℂ, (∀ k, h k ∈ gaugeGroup (N k).Slice) → ∃ (g : L → ℂ) (t₀ : ℝ),
    ContMDiff I' 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
    (∀ k t y, t₀ ≤ t → g (W'.map (.inl k) (ε k * t, y)) = h k y) ∧
    ∀ k t y, t₀ ≤ t → g (W'.map (.inr k) (ε₁ k * t, y)) = g (W'.map (.inr k) (ε₁ k * t₀, y))

end FurtherProofs.MonopoleKnot
