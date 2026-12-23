/-
Terms of order zero over a slice after a small shift.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StructureAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.BoundedTerms

/-!
# Limits which are not symmetric

A term of order zero over a closed three-orbifold, symmetric or not, is the limit of an isomorphism
over the cylinder after every small shift.  If it is complex linear, then so are the shifted terms,
and they are limits like any other.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.eventually_isInvertible_line_sub_smul`: isomorphisms.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.eventually_exists_complexTerm`: **complex linear
  limits**.
-/

open scoped BoundedContinuousFunction Manifold Quaternion RealInnerProductSpace Topology
open Filter MeasureTheory Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (ImaginaryForm hessianMap_hessianMap inner_hessianMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

/-- **Small shifts** of a term of order zero give isomorphisms over the cylinder. -/
theorem eventually_isInvertible_line_sub_smul (β : N.ZeroTerm) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (N.line (.const ℝ (β - δ • .id ℝ _))).IsInvertible := by
  rcases isEmpty_or_nonempty N.Slice with h | h
  · have h1 : Subsingleton (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
      ⟨fun f g => Lp.ext (.of_forall fun p => isEmptyElim p)⟩
    refine .of_forall fun δ => ?_
    rw [Subsingleton.elim (N.line _) 0]
    exact ContinuousLinearMap.isInvertible_zero_iff.2
      ⟨N.bundle.cylinder.imaginaryForms.injective_jetValue.subsingleton, h1⟩
  · have h1 := N.bundle.isParallelSymbol_imaginaryPairs.eventually_isInvertible_evolution_sub_smul
      (fun i p q => inner_hessianMap i p.1 q.1)
      (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) β
    exact (h1.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)).mono fun _ => isInvertible_line

/-- **Complex linear terms**, symmetric or not, are limits after every small shift. -/
theorem UnitForm.eventually_exists_complexTerm (v : N.UnitForm) {β : N.ZeroTerm}
    (h : v.product ∘L β - β ∘L v.product = v.commutator) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ κ : ComplexTerm v, κ.1 = β - δ • .id ℝ _ := by
  filter_upwards [eventually_isInvertible_line_sub_smul β] with δ hδ
  refine ⟨⟨_, hδ, v.line_comp_jetStructure_iff.2 ?_⟩, rfl⟩
  rw [← h]
  ext x
  simp

end FurtherProofs.Orbifold.SliceDatum
