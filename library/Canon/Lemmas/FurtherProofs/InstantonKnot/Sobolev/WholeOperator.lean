/-
Operators of Dirac type under identifications of whole manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification

/-!
# Operators on manifolds which are identified

An identification of two manifolds with bundles, defined everywhere and onto, carries an operator of
Dirac type to the operator with the same symbol.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.diracOperator_jetEquiv`.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

/-- **Operators of Dirac type** are carried along identifications. -/
theorem MetricBundle.IsIdentification.diracOperator_jetEquiv (h : F'.IsIdentification F j)
    (hs : j.source = univ) (ht : j.target = univ) (γ : Fin n → V →L[ℝ] W) {β : M → V →L[ℝ] W}
    {β' : N → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume) (hβ' : MemLp β' ∞ T'.volume)
    (hb : ∀ x, β' x = β (j x)) (J : F.jets) :
    F'.diracOperator γ (fieldMulL T'.volume β' hβ') (h.jetEquiv hs ht J) =
      h.lpEquiv W hs ht (F.diracOperator γ (fieldMulL T.volume β hβ) J) := by
  have c := h.isSharedCutoff hs ht
  have h1 := ((c.intertwines_symbol h (symbolMap γ)).add (c.intertwines_field h hβ hβ' le_rfl
    fun x _ _ => by rw [hb, sub_self, norm_zero])).comm_cut J
  rwa [mul_zero, zero_add, zero_mul, norm_le_zero_iff, sub_eq_zero,
    h.cutLp_isSharedCutoff hs ht] at h1

end FurtherProofs.InstantonKnot
