/-
Sets of solutions on a four-manifold with ends with regular local limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Regular limits

Sequences of solutions of small dimension on a four-manifold with ends may lose trajectories, but
they have regular limits near each point, also near points which move away on an end.  This is all
that is needed for estimates which are the same for all these solutions.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsQuietOff W A S e`: outside of the windows
  in `S` the connection `A` has little energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits W P K`: sequences in `K`
  have regular limits near each point.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- On the windows of length one which are not in `S` the connection `A` has energy at most `e`. -/
def IsQuietOff (A : M → FormSpace) (S : Finset (κ × ℕ)) (e : ℝ≥0∞) : Prop :=
  ∀ k (j : ℕ), (k, j) ∉ S →
    ∫⁻ x in W.piece k (Ico j (j + 1)), F.endDensity W.time A x ∂T.volume ≤ e

/-- The members of `K` are solutions with bounded energy.  Along the hyperfilter each sequence in `K`
has a regular limit on the compact sets of the manifold, and also near times which tend to infinity
on an end. -/
structure HasRegularLimits [J.Boundaryless] (P : Perturbation F) (K : Set (M → FormSpace)) :
    Prop where
  isSolution {A : M → FormSpace} : A ∈ K → F.IsSolution P.toFun A
  exists_norm_le {A : M → FormSpace} : A ∈ K → ∃ C, ∀ x, ‖A x‖ ≤ C
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ A ∈ K, ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ C
  exists_limit {A : ℕ → M → FormSpace} : (∀ n, A n ∈ K) →
    ∃ B, P.IsOntoAt B ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ, ∃ g ∈ F.gaugeGroup,
      ∀ x, W.time x ≤ R → ‖F.gaugeTransform g (A n) x - B x‖ ≤ δ
  exists_limit_far {A : ℕ → M → FormSpace} {k : κ} {t : ℕ → ℝ} :
    (∀ n, A n ∈ K) → Tendsto t (hyperfilter ℕ) atTop →
    ∃ B, (N k).perturbation.IsOntoAt B ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ,
      ∃ g ∈ (N k).bundle.cylinder.gaugeGroup, ∀ p, |p.1| ≤ R →
        ‖(N k).bundle.cylinder.gaugeTransform g
          (fun p => A n ((W.endAt k).map (p.1 + ε k * t n, p.2))) p - B p‖ ≤ δ

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
