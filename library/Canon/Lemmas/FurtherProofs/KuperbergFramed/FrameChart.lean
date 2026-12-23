/-
Maps whose differentials are positive framings.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Framing

/-!
# Charts read in a framing

A map to an oriented manifold whose differential is a positive framing, up to a linear map of
positive determinant, preserves the orientation.

## Main results

* `preservesAt_of_isFraming`: the criterion.
-/

open Manifold Manifold3.KKT Module
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A map whose differential is a positive framing preserves the orientation.** -/
theorem preservesAt_of_isFraming (hF : IsFraming o F) {f : VecThree → M} {q : VecThree}
    {A : VecThree →L[ℝ] VecThree} (hA : 0 < A.det)
    (hf : ∀ v : VecThree, mfderiv (𝓡 3) (𝓡 3) f q v = F (f q) (A v)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o f q := by
  let L : VecThree ≃ₗ[ℝ] VecThree :=
    LinearEquiv.ofBijective (A : VecThree →ₗ[ℝ] VecThree) (bijective_of_det_pos hA)
  refine ⟨L.trans (F (f q)), fun v => (hf v).symm, ?_⟩
  let ω₀ : _root_.Orientation ℝ VecThree (Fin (finrank ℝ VecThree)) :=
    (Manifold.Orientation.euclidean 3).toFun 0
  have h1 : _root_.Orientation.map _ L ω₀ = ω₀ :=
    (_root_.Orientation.map_eq_iff_det_pos ω₀ L (by simp)).2 hA
  refine (Manifold.Orientation.PreservesAt.reindex_map_trans (n₂ := finrank ℝ VecThree)
    (n₃ := finrank ℝ VecThree) L (F (f q)) rfl rfl rfl ω₀).trans ?_
  simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply, h1]
  exact hF.2 (f q)

end FurtherProofs.KuperbergFramed
