/-
Solutions on a four-orbifold up to later and later times on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Limit
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.EndIndices

/-!
# Limits of solutions up to later and later times

On a four-orbifold with cylindrical ends connections solve the equations of a family up to later and
later times, for parameters which converge.  If bubbles form, the limit may live on another bundle.
This cannot happen if all bundles concerned are regular and the dimensions are small.  The property
`HasInnerLimits` says so in terms of the given bundle alone.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsQuietUntil l A t`: far out there is little
  energy up to the times `t n`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsNearUntil l A t u q`: up to these times the
  connections are near the classes `u`, and their charge tends to `q`.
* `FurtherProofs.Orbifold.Family.HasInnerLimits P W U ν`: solutions whose dimension is less than
  `ν` have limits without bubbles.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {ι : Type*} (l : Filter ι) (A : ι → M → FormSpace) (t : ι → ℝ)

/-- The connections `A n` have bounded energy up to the times `t n`, which tend to infinity, and far
out there is little of it, up to times which are later than `t n`. -/
structure IsQuietUntil : Prop where
  tendsto : Tendsto t l atTop
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ x in {x | W.time x ≤ t n}, F.endDensity W.time (A n) x ∂T.volume ≤ C
  exists_lintegral_lt_le {δ : ℝ} : 0 < δ → ∃ R, ∀ r, ∀ᶠ n in l,
    ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, F.endDensity W.time (A n) x ∂T.volume ≤
      ENNReal.ofReal δ

/-- Moreover the connections are near the classes `u` far out, up to the times `t n`, and their
charge up to these times tends to `q`. -/
structure IsNearUntil (u : ∀ k, (N k).CriticalClass) (q : ℝ) : Prop
    extends W.IsQuietUntil l A t where
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
    (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k)
  tendsto_charge : Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
    ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume) l (𝓝 q)

end QuaternionBundle.Ends

/-- Solutions up to later and later times, for parameters which converge in `U`, have limits without
bubbles if they are near classes far out, or their charge is that of a solution of dimension at
least `ν`. -/
def Family.HasInnerLimits [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Family F Λ) (W : F.Ends N ε) (U : Set Λ) (ν : ℕ) : Prop :=
  ∀ ⦃ι : Type⦄ (l : Ultrafilter ι) ⦃z : ι → Λ × (M → FormSpace)⦄ ⦃t : ι → ℝ⦄ ⦃l₀ : Λ⦄
    ⦃u : ∀ k, (N k).CriticalClass⦄ ⦃q : ℝ⦄ ⦃c₀ : (∀ k, (N k).CriticalClass) → ℝ⦄,
    l₀ ∈ U → Tendsto (fun n => (z n).1) l (𝓝 l₀) → (∀ n, F.IsConnection (z n).2) →
    (∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r →
      (P.problem fun _ _ => ()).equation (z n) x = 0) →
    W.IsNearUntil l (fun n => (z n).2) t u q → W.HasIndices P.fixedTerm c₀ →
      (∃ B, W.IsLimitBefore (P.problem fun _ _ => ()) l z t (l₀, B) u 0) ∨
        ν ≤ 4 * q + c₀ u + finrank ℝ Λ

end FurtherProofs.Orbifold
