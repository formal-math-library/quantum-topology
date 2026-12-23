/-
Limits of monopoles on four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EndLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Density
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.EndEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic

/-!
# Limits on long necks

Monopoles with bounded energy on four-manifolds with longer and longer necks converge on both
halves.  In the necks and at the ends finitely many trajectories are lost.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.HasEnergyAtMost`: the energy on the halves, in the
  neck and at the ends.
* `FurtherProofs.MonopoleKnot.IsNeckLimit`: the limits in a neck.
* `FurtherProofs.MonopoleKnot.IsStretchedLimit`: the limits on the manifold.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- Up to the time `t₀` on the ends the pair `u` on a half has at most the energy `B`, and so has
each end from then on, up to the time `b` of the ends `k` which are joined. -/
structure SpincBundle.Ends.HasEnergyAtMost (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (t₀ b B : ℝ) (u : L → PairSpace) : Prop where
  integral_le : ∫ x in {x | W'.time x ≤ t₀},
    (S'.energyDensity (fun y => (u y).fst) x + ‖(u x).snd‖ ^ 4) ∂T'.volume ≤ B
  integral_neck_le (k : K) : ∫ t in t₀..b, fieldInner (N k).frame
    ((W'.toEnd (.inl k)).gradient u (ε k * t)) ((W'.toEnd (.inl k)).gradient u (ε k * t)) ≤ B
  integral_end_le (k : κ) (c : ℝ) : t₀ ≤ c → ∫ t in t₀..c, fieldInner (N₁ k).frame
    ((W'.toEnd (.inr k)).gradient u (ε₁ k * t)) ((W'.toEnd (.inr k)).gradient u (ε₁ k * t)) ≤ B

variable {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4} {r : ℕ → ℝ}
  (X : ∀ n, LongNeck T' s T'' s' (T n) (r n)) (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
  (W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂))

/-- In the neck `k` the pairs `u n` are trajectories `z n`, up to the sign of the times, from the
time `t₀` on until the same time before the end of the neck.  They tend to a broken trajectory,
whose first and last pieces are at these times.  The other pieces move. -/
structure IsNeckLimit (k : K) (t₀ : ℝ) (u : ∀ n, M n → PairSpace)
    (z : ℕ → ℝ → MonopoleFloer.Field (N k).Slice) {m : ℕ} (τ : Fin (m + 2) → ℕ → ℝ)
    (w : Fin (m + 2) → ℝ → MonopoleFloer.Field (N k).Slice)
    (x : Fin (m + 3) → MonopoleFloer.Field (N k).Slice) : Prop extends
    TendsToBroken (N k).frame (fun n => Icc t₀ (2 * r n + 6 - t₀)) τ z w x where
  isSmoothFamily_path (n : ℕ) : MonopoleFloer.IsSmoothFamily (z n)
  isFlowOn (n : ℕ) : IsFlowOn (N k).isLocalFrameOn (N k).field (fun _ => (N k).perturbation)
    {t | ε k * t ∈ Icc t₀ (2 * r n + 6 - t₀)} fun t => z n (ε k * t)
  left (n : ℕ) (t : ℝ) : t₀ ≤ t → t ≤ r n + 3 →
    (W'.toEnd (.inl k)).time (u n ∘ (X n).left) (ε k * t) = 0 ∧
      (W'.toEnd (.inl k)).slice (u n ∘ (X n).left) (ε k * t) = z n t
  right (n : ℕ) (t : ℝ) : t₀ ≤ t → t ≤ r n + 3 →
    (W''.toEnd (.inl k)).time (u n ∘ (X n).right) (ε' k * t) = 0 ∧
      (W''.toEnd (.inl k)).slice (u n ∘ (X n).right) (ε' k * t) = z n (2 * r n + 6 - t)
  isSmoothFamily (i : Fin (m + 2)) : MonopoleFloer.IsSmoothFamily (w i)
  isSmoothField (i : Fin (m + 3)) : MonopoleFloer.IsSmoothField (x i)
  first (n : ℕ) : τ 0 n = t₀
  last (n : ℕ) : τ (Fin.last _) n = 2 * r n + 6 - t₀
  moves (i : Fin (m + 2)) : i ≠ 0 → i ≠ Fin.last _ → ∃ s, w i s ≠ w i 0

/-- The pairs `u n` on manifolds with longer and longer necks tend to `a` and `b` on the halves.
The neck `k` loses `m k` trajectories, and the ends lose `m₁ k` and `m₂ k`. -/
structure IsStretchedLimit (t₀ : ℝ) (u : ∀ n, M n → PairSpace) (a : L → PairSpace)
    (b : R → PairSpace) (m : K → ℕ) (m₁ : κ → ℕ) (m₂ : κ' → ℕ) : Prop where
  pos : 0 < t₀
  isSmooth_left : S'.pairs.IsSmooth a
  isSmooth_right : S''.pairs.IsSmooth b
  left : S'.pairs.ConvergesSmoothly univ (fun n => u n ∘ (X n).left) a
  right : S''.pairs.ConvergesSmoothly univ (fun n => u n ∘ (X n).right) b
  neck (k : K) : ∃ z τ w x, IsNeckLimit X W' W'' k t₀ u z (m := m k) τ w x
  end_left (k : κ) : ∃ z τ w x, (W'.toEnd (.inr k)).IsBrokenLimit t₀ (fun _ => ⊤)
    (fun n => u n ∘ (X n).left) z (m := m₁ k) τ w x
  end_right (k : κ') : ∃ z τ w x, (W''.toEnd (.inr k)).IsBrokenLimit t₀ (fun _ => ⊤)
    (fun n => u n ∘ (X n).right) z (m := m₂ k) τ w x

end FurtherProofs.MonopoleKnot
