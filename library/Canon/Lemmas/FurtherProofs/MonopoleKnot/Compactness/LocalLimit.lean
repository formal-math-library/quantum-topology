/-
Limits of pairs of a form and a spinor after gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# Limits after gauge transformations

A sequence of pairs of a one-form and a spinor has a limit modulo gauge transformations if the
transforms under maps to the unit circle converge with all derivatives on compact sets.  Near a
point it is enough that the maps are defined there.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.HasLocalLimit u x`: near `x` a subsequence of `u` has a
  limit modulo gauge transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.TendstoGauge u g v`: the transforms of `u n` under `g n`
  converge to `v`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)

/-- Near `x` a subsequence of the pairs `u n` converges after gauge transformations there. -/
def HasLocalLimit (u : ℕ → M → PairSpace) (x : M) : Prop :=
  ∃ (s : Set M) (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (v : M → PairSpace), IsOpen s ∧ x ∈ s ∧ StrictMono ψ ∧
    (∀ n, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g n) s ∧ ∀ y ∈ s, ‖g n y‖ = 1) ∧
    (∀ y ∈ s, S.pairs.IsSmoothAt v y) ∧
    S.pairs.ConvergesSmoothly s (fun n => gauge T (g n) (u (ψ n))) v

/-- The transforms of the pairs `u n` under the gauge transformations `g n` converge to `v` with all
derivatives on compact sets. -/
structure TendstoGauge (u : ℕ → M → PairSpace) (g : ℕ → M → ℂ) (v : M → PairSpace) : Prop where
  contMDiff (n : ℕ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n)
  norm_eq_one (n : ℕ) (x : M) : ‖g n x‖ = 1
  isSmooth : S.pairs.IsSmooth v
  convergesSmoothly : S.pairs.ConvergesSmoothly univ (fun n => gauge T (g n) (u n)) v

end FurtherProofs.MonopoleKnot.SpincBundle
