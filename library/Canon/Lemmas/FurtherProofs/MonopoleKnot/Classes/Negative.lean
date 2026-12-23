/-
Negative spinors over parts of four-manifolds which are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Products

/-!
# Identified positive and negative spinors

If the positive spinors over two parts of Riemannian four-manifolds are identified, with their
connections, then so are the negative ones.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isIdentification_minus_of_plus`
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4} {S' : SpincBundle T'}
  {j : OpenPartialHomeomorph N M}

/-- **Negative spinors are identified** if positive ones are. -/
theorem isIdentification_minus_of_plus (h : S'.plus.IsIdentification S.plus j) :
    S'.minus.IsIdentification S.minus j :=
  MetricBundle.isIdentification_of_forall h.toIsIdentification fun φ x hx hφ => by
    obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
    have hψ := hψ _ (T.mem_source_index _)
    have hv := S.isParallelPairing_spinorVector.isSmoothAt hψ hφ
    have hψ' := (h.isSmoothAt_comp_iff hx).2 hψ
    have hv' := (h.toIsIdentification.trivial.forms.isSmoothAt_comp_iff hx).2 hv
    have h1 : φ = fun y => clifford (spinorVector (ψ y) (φ y)) (ψ y) := funext fun y =>
      (clifford_spinorVector ((hψ1 y).trans norm_one) _).symm
    have h2 : φ ∘ j = fun y => clifford (((fun y => spinorVector (ψ y) (φ y)) ∘ j) y)
      ((ψ ∘ j) y) := congrArg (· ∘ j) h1
    refine ⟨h2 ▸ S'.isParallelPairing_clifford.isSmoothAt hv' hψ', fun i => ?_⟩
    rw [h2, S'.isParallelPairing_clifford.deriv hv'.isDiffAt hψ'.isDiffAt,
      h.toIsIdentification.trivial.forms.deriv_comp hx hv.isDiffAt,
      h.deriv_comp hx hψ.isDiffAt]
    conv_rhs => rw [h1]
    exact (S.isParallelPairing_clifford.deriv hv.isDiffAt hψ.isDiffAt i).symm

end FurtherProofs.MonopoleKnot.SpincBundle
