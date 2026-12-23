/-
Solutions on a four-manifold with ends which break into trajectories at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Chain
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Broken limits

Solutions on a four-manifold with cylindrical ends converge on larger and larger pieces to a
solution, up to bubbles.  Outside of these pieces, on the ends, they break into trajectories.  The
bubbles are counted by their index, which is four times their charge.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLimitBefore P l z t z' u m`: where the time
  is at most `t n` the pairs `z n` converge to `z'`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBrokenAfter l A t k s s' q`: on the end `k`
  the connections `A n` break after the times `t n`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBrokenLimit P l z x z' u m q`: both.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] (P : Problem F.theory Λ Φ) {ι : Type*} (l : Filter ι)

/-- Where the time is at most `t n` the pairs `z n` converge to the solution `z'` of the equation,
up to bubbles of the index `m`.  The limits of `z'` are `u`, and the slices of `z n` are near
them. -/
structure IsLimitBefore (z : ι → Λ × (M → FormSpace)) (t : ι → ℝ) (z' : Λ × (M → FormSpace))
    (u : ∀ k, (N k).CriticalClass) (m : ℕ) : Prop where
  tendsto_fst : Tendsto (fun n => (z n).1) l (𝓝 z'.1)
  isField : F.theory.IsField z'.2
  equation_eq_zero : P.equation z' = 0
  mem_withLimits : z'.2 ∈ W.withLimits u
  integrable : Integrable (F.chargeDensity z'.2) T.volume
  tendsto_charge : Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
    ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (z n).2 x ∂T.volume) l
      (𝓝 (F.charge z'.2 + m / 4))
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
    (N k).IsNear δ ((W.toEnd k).slice (z n).2 r) (u k)
  exists_isClose {δ : ℝ≥0∞} : m = 0 → 0 < δ → ∀ᶠ n in l, ∃ A, F.theory.IsField A ∧
    (∀ x, W.time x ≤ t n → A x = (z n).2 x) ∧ ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g A) z'.2 δ

/-- On the end `k` the connections `A n` are near the class `s` at the times `t n`.  Further out
they break into trajectories, and their limit is `s'`.  The sum of the charges is `q`. -/
def IsBrokenAfter (A : ι → M → FormSpace) (t : ι → ℝ) (k : κ) (s s' : (N k).CriticalClass)
    (q : ℝ) : Prop :=
  ∃ (B : ι → ℝ × (N k).Slice → FormSpace) (b : ι → ℝ),
    (∀ n p, 1 ≤ ε k * p.1 → B n p = A n ((W.endAt k).map p)) ∧
    (∀ δ > 0, ∀ᶠ n in l, W.IsNearAfter (A n) k s' δ (b n)) ∧
    if 0 < ε k then (N k).IsChain l B b s' t s q else
      (N k).IsChain l B (fun n => -t n) s (fun n => -b n) s' q

/-- The pairs `z n` with the limits `x` converge to `z'` up to bubbles of the index `m`, and on the
end `k` they lose trajectories with the charge `q k`.  They converge everywhere if nothing is
lost. -/
structure IsBrokenLimit (z : ι → Λ × (M → FormSpace)) (x : ∀ k, (N k).CriticalClass)
    (z' : Λ × (M → FormSpace)) (u : ∀ k, (N k).CriticalClass) (m : ℕ) (q : κ → ℝ) : Prop where
  exists_isLimitBefore : ∃ t : ι → ℝ, Tendsto t l atTop ∧ W.IsLimitBefore P l z t z' u m ∧
    ∀ k, W.IsBrokenAfter l (fun n => (z n).2) t k (u k) (x k) (q k)
  tendsto_charge : Tendsto (fun n => F.charge (z n).2) l (𝓝 (F.charge z'.2 + m / 4 + ∑ᶠ k, q k))
  exists_isClose {δ : ℝ≥0∞} : m = 0 → u = x → q = 0 → 0 < δ → ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
    T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 δ

end FurtherProofs.Orbifold.QuaternionBundle.Ends
