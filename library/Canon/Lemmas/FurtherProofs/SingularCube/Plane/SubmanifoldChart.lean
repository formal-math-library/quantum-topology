/-
Charts of submanifolds of codimension two.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Surfaces
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Charts of submanifolds

A set which is near each point a submanifold of codimension two is closed, and near each of its
points it is a subspace in a chart.

## Main results

* `FurtherProofs.SingularCube.isClosed_of_forall_isSubmanifoldAt`
* `FurtherProofs.SingularCube.IsSubmanifoldAt.exists_chart`
-/

open Set Filter Function Manifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {Z : Set M} {x : M}

theorem isClosed_of_forall_isSubmanifoldAt (h : ∀ x, IsSubmanifoldAt I Z x) : IsClosed Z := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨g, hg, -⟩ := h x
  have h0 : g x ≠ 0 := mt hg.self_of_nhds.2.2 hx
  filter_upwards [hg, hg.self_of_nhds.1.continuousAt.eventually_ne h0] with y hy hy0
    using mt hy.2.1 hy0

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **A submanifold of codimension two** is a subspace in a chart. -/
theorem IsSubmanifoldAt.exists_chart (h : IsSubmanifoldAt I Z x) (hx : x ∈ Z) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ ℂ)) × ℂ),
      x ∈ e.source ∧ ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ ℂ)) × ℂ) ∞
        e e.source ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ ℂ)) × ℂ) I ∞
          e.symm e.target ∧ ∀ y ∈ e.source, y ∈ Z ↔ (e y).2 = 0 := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hg
  obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hVo.mem_nhds hxV)
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => r y • g y := contMDiff_of_tsupport fun y hy =>
    r.contMDiffAt.smul (hV y (hr (tsupport_smul_subset_left (r : M → ℝ) g hy))).1
  have hfg : (fun y => r y • g y) =ᶠ[𝓝 x] g := by
    filter_upwards [r.eventuallyEq_one] with y hy
    simp [hy]
  obtain ⟨P, e, hxe, -, -, he, he1, he2⟩ := exists_submersionChart (I := 𝓘(ℝ, ℂ)) hf (p := x)
    (by rw [hfg.mfderiv_eq]; exact hs hx)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (hfg.and (hVo.eventually_mem hxV))
  refine ⟨e.restrOpen W hWo, ⟨hxe, hxW⟩, he1.mono inter_subset_left, he2.mono fun y hy => hy.1,
    fun y hy => ?_⟩
  rw [(hV y (hW y hy.2).2).2, ← (hW y hy.2).1]
  exact (congrArg (·.2 = 0) (he y hy.1)).symm.to_iff

end FurtherProofs.SingularCube
