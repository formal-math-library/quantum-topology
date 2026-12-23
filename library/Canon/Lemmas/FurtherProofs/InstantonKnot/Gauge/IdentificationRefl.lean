/-
The identity of a manifold with a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# The identity as an identification

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isIdentification_iff_of_eqOn`: the identity is an
  identification where two frames agree.
* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_refl`: a manifold with a bundle is
  identified with itself.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}

/-- The identity is an identification where two frames agree. -/
theorem MetricFrame.isIdentification_iff_of_eqOn {e : OpenPartialHomeomorph M M}
    (he : EqOn e id e.source) :
    T'.IsIdentification T e ↔ ∀ i, ∀ x ∈ e.source, T'.frame i x = T.frame i x := by
  have h1 (i : Fin n) {x : M} (hx : x ∈ e.source) :
      mfderiv I I e x (T'.frame i x) = T.frame i (e x) ↔ T'.frame i x = T.frame i x := by
    rw [(he.eventuallyEq_of_mem (e.open_source.mem_nhds hx)).mfderiv_eq, mfderiv_id]
    exact Eq.congr_right (congrArg (fun y => (T.frame i y : E)) (he hx))
  refine ⟨fun h i x hx => (h1 i hx).1 (h.mfderiv_frame i x hx), fun h =>
    ⟨contMDiffOn_id.congr he, contMDiffOn_id.congr fun y hy => ?_, fun i x hx =>
      (h1 i hx).2 (h i x hx)⟩⟩
  exact (he (e.map_target hy)).symm.trans (e.right_inv hy)

/-- The identity is an identification of metrics with the same frame. -/
theorem MetricFrame.isIdentification_refl_iff :
    T'.IsIdentification T (.refl M) ↔ T'.frame = T.frame :=
  (isIdentification_iff_of_eqOn fun _ _ => rfl).trans
    ⟨fun h => funext₂ fun i x => h i x trivial, fun h _ _ _ => by rw [h]⟩

/-- A manifold with a bundle is identified with itself. -/
theorem MetricBundle.isIdentification_refl {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.IsIdentification F (.refl M) := by
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl]
  exact isIdentification_ofSet F isOpen_univ

end FurtherProofs.InstantonKnot
