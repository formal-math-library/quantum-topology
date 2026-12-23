/-
Limits of monopoles at a cylindrical end, where trajectories are lost.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Breaking
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Broken limits at an end

On an end monopoles in temporal gauge are trajectories.  A sequence of them with bounded energy
converges at bounded times, and farther out finitely many trajectories move off to infinity.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit`: such limits.
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}

/-- On the end `e` the pairs `u n` are trajectories `z n` from the time `R` until the time `b n`, up
to the sign of the times, and tend to a *broken trajectory*: near the times `τ i n`, which move
apart, they tend to `w i`, and after these times to the pair `x i.succ`.  The first of these times
is `R`. -/
structure SpincBundle.End.IsBrokenLimit (e : S.End) (R : ℝ) (b : ℕ → EReal)
    (u : ℕ → M → PairSpace) (z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice) {m : ℕ}
    (τ : Fin (m + 1) → ℕ → ℝ) (w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice)
    (x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice) : Prop extends
    TendsToBroken e.datum.frame (fun n => {s : ℝ | R ≤ s ∧ (s : EReal) ≤ b n}) τ z w x where
  isSmoothFamily_path (n : ℕ) : MonopoleFloer.IsSmoothFamily (z n)
  isFlowOn (n : ℕ) : IsFlowOn e.datum.isLocalFrameOn e.datum.field (fun _ => e.datum.perturbation)
    {t : ℝ | R ≤ e.sign * t ∧ ((e.sign * t : ℝ) : EReal) ≤ b n} fun t => z n (e.sign * t)
  time_eq_zero (n : ℕ) (s : ℝ) : R ≤ s → (s : EReal) ≤ b n → e.time (u n) (e.sign * s) = 0
  slice_eq (n : ℕ) (s : ℝ) : R ≤ s → (s : EReal) ≤ b n → e.slice (u n) (e.sign * s) = z n s
  isSmoothFamily (i : Fin (m + 1)) : MonopoleFloer.IsSmoothFamily (w i)
  isSmoothField (i : Fin (m + 2)) : MonopoleFloer.IsSmoothField (x i)
  first (n : ℕ) : τ 0 n = R
  /-- The other pieces are trajectories that move, unless they are at the last time. -/
  moves (i : Fin (m + 1)) : i ≠ 0 → (∀ n, (τ i n : EReal) = b n) ∨
    (∀ s : ℝ, ∀ᶠ n in atTop, ((τ i n + s : ℝ) : EReal) ≤ b n) ∧ ∃ s, w i s ≠ w i 0

end FurtherProofs.MonopoleKnot
