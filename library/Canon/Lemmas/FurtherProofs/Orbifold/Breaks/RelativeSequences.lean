/-
Sequences of connections on bundles which are the same on the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerLimits

/-!
# Connections on a sequence of bundles

In a sequence of connections over a four-orbifold with cylindrical ends each connection may live on
another bundle, as long as the bundles are the same on the ends.  The definition is that for one
bundle, with the energies of the bundles of the sequence.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreNearUntil W F' l A t u q`: up to the times
  `t n` the connections are near the classes `u`, and their charge tends to `q`.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {ι : Type*} {T' : ι → MetricFrame I M 4}
  (F' : ∀ n, QuaternionBundle (T' n)) (l : Filter ι) (A : ι → M → FormSpace)

/-- The connections `A n` on the bundles `F' n`, which are `F` on the ends, have bounded energy up
to the times `t n`, which tend to infinity.  Far out they are near the classes `u` up to these
times, and they have little energy there.  Their charge up to these times tends to `q`. -/
structure Ends.AreNearUntil (W : F.Ends N ε) (t : ι → ℝ) (u : ∀ k, (N k).CriticalClass)
    (q : ℝ) : Prop where
  tendsto : Tendsto t l atTop
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ x in {x | W.time x ≤ t n}, (F' n).endDensity W.time (A n) x ∂(T' n).volume ≤ C
  exists_lintegral_lt_le {δ : ℝ} : 0 < δ → ∃ R, ∀ r, ∀ᶠ n in l,
    ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, (F' n).endDensity W.time (A n) x
      ∂(T' n).volume ≤ ENNReal.ofReal δ
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
    (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k)
  tendsto_charge : Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
    ∫ x in {x | W.time x ≤ t n}, (F' n).chargeDensity (A n) x ∂(T' n).volume) l (𝓝 q)

end FurtherProofs.Orbifold.QuaternionBundle
