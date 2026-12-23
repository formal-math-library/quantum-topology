/-
Lower bounds for the adjoint of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap

/-!
# Dual bounds

The linearised equation at a connection is onto if its adjoint is bounded below.  Such bounds can be
found on pieces of the manifold, and they are invariant under gauge transformations.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.IsOntoAt P A`: the linearised equation at `A` is onto.
* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound P A U c`: on the set `U` the adjoint of
  the linearised equation at `A` is bounded below.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.mono`: smaller sets.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} (P : Perturbation F)
  (A : M → FormSpace)

/-- The linearised equation with gauge fixing at the bounded connection `A` is onto. -/
def IsOntoAt : Prop :=
  ∃ (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K),
    ∀ (C : ℝ≥0) (hC : F.imaginaryForms.IsEmbedded C), Function.Surjective (P.sliceDeriv hA hb hC 0)

/-- On the values `η` with support in `U` the adjoint of the linearised equation at `A` is bounded
below by `c⁻¹`.  Here `q` is the value of the adjoint at `η`. -/
def HasDualBound (U : Set M) (c : ℝ≥0) : Prop :=
  ∀ η q : M → FormSpace, F.values.IsSmooth η → (∀ x i, (η x i).re = 0) → HasCompactSupport η →
    tsupport η ⊆ U → MemLp q 2 T.volume →
    (∀ a, F.IsConnection a → HasCompactSupport a →
      ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, q x⟫ ∂T.volume) →
    eLpNorm η 2 T.volume ≤ c * eLpNorm q 2 T.volume

variable {P A}

theorem HasDualBound.mono {U U' : Set M} {c c' : ℝ≥0} (h : P.HasDualBound A U c) (hU : U' ⊆ U)
    (hc : c ≤ c') : P.HasDualBound A U' c' := fun η q hη hη0 hηc hηU hq hηq =>
  (h η q hη hη0 hηc (hηU.trans hU) hq hηq).trans (by gcongr)

end FurtherProofs.InstantonKnot.Perturbation
