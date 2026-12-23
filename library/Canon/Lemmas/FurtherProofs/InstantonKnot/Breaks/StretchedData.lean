/-
The dimensions of solutions in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Data in the frames of another metric

A family of metrics and perturbations may be written in the frames of another metric.  The solutions
and their dimensions are the same.

## Main result

* `FurtherProofs.InstantonKnot.Family.HasDimensionsFrom.of_stretch`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {G : T.Stretch} {K : Set M}
  (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)

/-- **The dimensions of solutions** do not depend on the frames. -/
theorem HasDimensionsFrom.of_stretch {W : F.Ends N ε} {R : ℝ} (hR : 0 ≤ R)
    (hW : ∀ x, R < W.time x → G.toFun x = 1) {U : Set Λ} {m : ℤ}
    (h : (P.stretch hK hG).HasDimensionsFrom (W.stretch hR hW) U m) :
    P.HasDimensionsFrom W U m := by
  intro x d z hz hzU
  let e := ((P.problem fun _ _ => ()).transferRebase hK hG).isomorphism
  have h1 : e.pairs z = (z.1, G.components z.2) :=
    Prod.ext rfl ((P.problem fun _ _ => ()).transferRebase_field hK hG z.2)
  have h2 := (e.isSolution_iff z.1 z.2).2 hz.1
  have h3 := (e.hasDimension_iff hz.1).2 hz.2.2
  rw [h1] at h3
  refine h (x := x) (z.1, G.components z.2) ⟨?_, ?_, h3⟩ hzU
  · exact h1 ▸ h2
  · exact (W.mem_withLimits_stretch hR hW hz.1.isField.1 x).2 hz.2.1

end FurtherProofs.InstantonKnot.Family
