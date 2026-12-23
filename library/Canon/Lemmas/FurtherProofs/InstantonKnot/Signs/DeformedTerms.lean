/-
Terms of Hessians which are moved towards complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport

/-!
# Terms of deformed Hessians

The official signs use Hessians which are moved towards their complex linear parts plus the complex
structure of a unit vector field.  Their equations over the cylinder are those with terms which
depend on two times.

## Main results

* `FurtherProofs.InstantonKnot.evolution_eq_slidingOperator`: the operators over the cylinder.
* `FurtherProofs.InstantonKnot.SliceDatum.isDeformedTerm_sub_smul`: the terms.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply)
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

/-- **The operators of equations whose terms depend on two times**, by the terms at each time. -/
theorem evolution_eq_slidingOperator {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {β : Fin n → V →L[ℝ] V}
    {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
    {δ : ℝ} {p q : EReal} {c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hc : ∀ t : ℝ, c t = B (t + p, t + q) - δ • .id ℝ _) :
    F.evolution β c = slidingOperator β B δ p q := by
  have h1 : c = weightedTerm (.refl ℝ (SmoothSection F)) (hasRates_mul δ) (diagonal B p q) :=
    BoundedContinuousFunction.ext fun t => by
      rw [hc, weightedTerm_apply, termCongr_refl, diagonal_apply]
      simp
  exact (congrArg _ h1).trans (evolution_weightedTerm (Ψ := T.earlyEnd) β δ p q)

end Slice

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  {D T : End ℝ (SmoothSection N.bundle.imaginaryPairs)} {s δ : ℝ}

/-- Terms which are switched to complex linear ones, after a weight. -/
theorem isDeformedTerm_sub_smul
    (hT : ∀ u, T u = -N.bundle.isParallelSymbol_imaginaryPairs.operator u) {B : N.ZeroTerm}
    (hB : ∀ u : SmoothSection N.bundle.imaginaryPairs,
      B u = (switchedTerm T (D + T) (-v.sections) s u : SmoothSection N.bundle.imaginaryPairs)) :
    IsDeformedTerm v D s δ (B - δ • .id ℝ _) := fun u => by
  have h1 : switchedTerm T (D + T) (-v.sections) s u = v.deform D s u -
      N.bundle.isParallelSymbol_imaginaryPairs.operator u := by
    simp only [switchedTerm, UnitForm.deform, add_sub_cancel_right, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, hT]
    module
  change B u - δ • (u : Completion (SmoothSection N.bundle.imaginaryPairs)) = _
  rw [hB, h1, sub_right_comm, Completion.coe_sub (_ - _) (δ • u), Completion.coe_smul]

end SliceDatum

end FurtherProofs.InstantonKnot
