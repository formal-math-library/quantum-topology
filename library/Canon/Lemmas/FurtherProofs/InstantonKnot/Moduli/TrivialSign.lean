/-
Isomorphisms of spaces of dimension zero have the sign one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign

/-!
# Signs in dimension zero

## Main results

* `FurtherProofs.InstantonKnot.basisSign_of_subsingleton`: an isomorphism of spaces of dimension
  zero has the sign one.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology RealInnerProductSpace
open Set Function Filter Manifold MeasureTheory Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Basis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- An isomorphism of spaces of dimension zero has the sign one. -/
theorem basisSign_of_subsingleton [Subsingleton W] (e : V ≃L[ℝ] W) : basisSign e = 1 := by
  have : IsEmpty (Fin (finrank ℝ W)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  have h1 : basisSign e = SignType.sign ((finBasis ℝ W).det
    (((finBasis ℝ V).map e.toLinearEquiv).reindex (finCongr e.finrank_eq))) := rfl
  rw [h1, Basis.det_apply, Matrix.det_isEmpty, sign_one, SignType.coe_one]

end Basis

end FurtherProofs.InstantonKnot
