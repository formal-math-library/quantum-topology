/-
Slow pieces of monopole trajectories, and limits of trajectories that break.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# Broken limits of trajectories

If the functional is Morse at all zeros of its gradient, a trajectory with little energy near each
time is near one of finitely many zeros.  So a sequence of trajectories with bounded energy
converges in finitely many windows of time, which move apart, and is near zeros of the gradient
between them.  For trajectories that stay in a region, only the zeros in this region matter.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsRegion he u Ω`: the set `Ω` contains the gauge transforms and the
  limits of its pairs.
* `FurtherProofs.MonopoleKnot.IsMorse he u q Ω`: the functional is Morse at all zeros of the
  gradient in the region `Ω`, with or without spinor.
* `FurtherProofs.MonopoleKnot.IsStationarySystem he u q Ω S`: one zero of the gradient of each
  gauge class in `Ω`.
* `FurtherProofs.MonopoleKnot.IsFlowIn he u q Ω I z`: a trajectory that stays in `Ω`.
* `FurtherProofs.MonopoleKnot.localEnergy e z t`: the energy of a path near the time `t`.
* `FurtherProofs.MonopoleKnot.TendsToBroken e I τ z w x`: convergence to a broken path.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [MeasurableSpace Y] [BorelSpace Y]

section Critical

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The set `Ω` of pairs contains the gauge transforms and the smooth limits of its pairs. -/
structure IsRegion (Ω : Set (MonopoleFloer.Field Y)) : Prop where
  gaugeField_mem : ∀ g ∈ gaugeGroup Y, ∀ x ∈ Ω, gaugeField he u g x ∈ Ω
  mem_of_near : ∀ y, IsSmoothField y → (∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ x ∈ Ω, IsSmoothField x ∧ fieldNorm e k (x - y) ≤ ε) → y ∈ Ω

/-- The functional is *Morse* in the region `Ω`: at all zeros of the gradient in `Ω`, with or
without spinor. -/
structure IsMorse (Ω : Set (MonopoleFloer.Field Y)) : Prop extends IsRegion he u Ω where
  isMorseAt : ∀ x ∈ Ω, IsStationary he u q x → IsMorseAt he u q x

/-- The finite set `S` contains exactly one zero of the gradient of each gauge class in the region
`Ω`. -/
structure IsStationarySystem (Ω S : Set (MonopoleFloer.Field Y)) : Prop where
  finite : S.Finite
  subset : S ⊆ Ω
  isStationary : ∀ x ∈ S, IsStationary he u q x
  existsUnique : ∀ x ∈ Ω, IsStationary he u q x →
    ∃! y, y ∈ S ∧ ∃ g ∈ gaugeGroup Y, gaugeField he u g x = y

/-- The path `z` is a trajectory at the times in `I` and stays in the region `Ω`. -/
def IsFlowIn (Ω : Set (MonopoleFloer.Field Y)) (I : Set ℝ) (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsFlowOn he u (fun _ => q) I z ∧ ∀ t ∈ I, z t ∈ Ω

end Critical

variable (e)

/-- The energy of the path `z` from the time `t - 2` to the time `t + 3`. -/
def localEnergy (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) : ℝ :=
  ∫ s in (t - 2)..(t + 3), fieldNorm e 0 (timeDeriv 1 z s) ^ 2

/-- The paths `z n`, at the times in `I n`, tend to a *broken path*: near the times `τ i n`, which
move apart, they tend to `w i`, and between `τ i n` and the next of these times to the pair
`x i.succ`. -/
structure TendsToBroken {N : ℕ} (I : ℕ → Set ℝ) (τ : Fin N → ℕ → ℝ)
    (z : ℕ → ℝ → MonopoleFloer.Field Y) (w : Fin N → ℝ → MonopoleFloer.Field Y)
    (x : Fin (N + 1) → MonopoleFloer.Field Y) : Prop where
  mem : ∀ i n, τ i n ∈ I n
  tendsto_sub : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop
  tendsToPath : ∀ i, TendsToPath e {s | ∀ᶠ n in atTop, τ i n + s ∈ I n}
    (fun n s => z n (τ i n + s)) (w i)
  tendsto_between : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, ∀ (i : Fin (N + 1)),
    ∀ s ∈ I n, (∀ j : Fin N, j.castSucc < i → τ j n + R ≤ s) →
      (∀ j : Fin N, i ≤ j.castSucc → s ≤ τ j n - R) → fieldNorm e k (z n s - x i) ≤ ε

end FurtherProofs.MonopoleKnot
