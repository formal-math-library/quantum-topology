/-
The dimensions of connections on isomorphic bundles over closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineSystem

/-!
# Dimensions on isomorphic bundles over closed manifolds

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.hasDimension_iff_index_eq`: the dimension is the
  index for the reference connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.hasDimension_iff`: connections on
  isomorphic bundles over closed four-manifolds have the same dimension, for all metrics and
  perturbations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The deformation operator of the reference connection. -/
theorem deformationOperator_zero (hb : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K) :
    F.deformationOperator F.isConnection_zero hb =
      F.imaginaryForms.diracOperator imaginarySymbol 0 := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [deformationOperator, MetricBundle.diracOperator_eq_add]
  refine ((Lp.coeFn_add _ _).trans ((Filter.EventuallyEq.refl _ _).add
    (coeFn_fieldMulL _ _))).trans (ae_of_all _ fun x => ?_)
  simp

variable [I.Boundaryless] [T2Space M] [CompactSpace M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [T2Space N] [CompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

/-- The dimension is the index for the reference connection. -/
theorem hasDimension_iff_index_eq {P : Perturbation F} {A : M → FormSpace}
    (hA : F.IsConnection A) {d : ℤ} : P.problem.HasDimension ((), A) d ↔
      (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index = d := by
  have h := (P.family Unit).hasDimension_index (l := ()) (fun _ => Matrix.PosDef.one) hA
    F.isConnection_zero ⟨0, fun _ => norm_zero.le⟩
  rw [deformationOperator_zero, finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] at h
  refine ⟨fun ⟨L, hL, _, hd⟩ => ?_, fun hd => hd ▸ h⟩
  obtain ⟨L', hL', -, h1⟩ := h
  rw [← h1, ← hd, hL.eq hL']

/-- **Isomorphic bundles over closed four-manifolds** have connections of the same dimension, for
all metrics and perturbations. -/
theorem IsEquivalence.hasDimension_iff (h : F'.IsEquivalence F j U K) {P : Perturbation F}
    {P' : Perturbation F'} {A : M → FormSpace} {A' : N → FormSpace} (hA : F.IsConnection A)
    (hA' : F'.IsConnection A') {d : ℤ} :
    P'.problem.HasDimension ((), A') d ↔ P.problem.HasDimension ((), A) d := by
  rw [hasDimension_iff_index_eq hA, hasDimension_iff_index_eq hA', h.index_imaginaryForms_eq]

end FurtherProofs.InstantonKnot.QuaternionBundle
