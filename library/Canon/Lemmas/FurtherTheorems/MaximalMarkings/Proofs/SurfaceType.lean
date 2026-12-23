/-
Compact connected oriented surfaces with any model have a type.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.LinearModelChange
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibreSurface
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.TopManifold.ModelWithCorners

/-!
# The type of a compact oriented surface

A compact connected oriented manifold of dimension two, with any model with corners, is a surface
of some genus with some number of boundary circles.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isOfType_of_compactSpace`
-/

open scoped Manifold ContDiff
open Metric Set Surface Topology Function

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The interior of an oriented surface is orientable in homology. -/
theorem nonempty_rOrientation_interior (o : Manifold.Orientation I S)
    (hE : Module.finrank ℝ E = 2) [T2Space S] {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₜ I.interior S) : Nonempty (TopManifold.ROrientation ℤ 2 Y) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let J := I.transContinuousLinearEquiv L
  obtain ⟨o'⟩ := Manifold.IsOrientableB.transContinuousLinearEquiv ⟨o⟩ L
  let U : TopologicalSpace.Opens S := ⟨I.interior S, I.isOpen_interior (n := ∞) (by simp)⟩
  let e' : Y ≃ₜ U := e
  let := e'.chartedSpacePullback (H := H)
  have := e'.isManifold_pullback J 1
  have : T2Space Y := e.symm.t2Space
  have : BoundarylessManifold J Y := ⟨fun y => by
    have h : (e' y : S) ∈ I.interior S := (e' y).2
    have h' : J.IsInteriorPoint (e' y) := ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      (by
        change L (extChartAt I (e' y : S) (e' y : S)) ∈ interior (range (L ∘ I))
        rw [range_comp]
        exact L.toHomeomorph.isOpenMap.image_interior_subset _ (mem_image_of_mem L h))
    exact h'⟩
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := J) (M := Y)).1
    ⟨⟨fun y => (o'.restrictOpens U).toFun (e' y), fun y₀ => by
      filter_upwards [e'.continuous.continuousAt.eventually
        ((o'.restrictOpens U).locally_const (e' y₀))] with y hy
      obtain ⟨A, hA, hAo⟩ := hy
      refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
      have hc : extChartAt J y₀ ∘ (extChartAt J y).symm =
          extChartAt J (e' y₀) ∘ (extChartAt J (e' y)).symm :=
        funext fun z => congrArg (extChartAt J (e' y₀)) (e'.apply_symm_apply _)
      rw [tangentCoordChange_def, tangentCoordChange_def, hc]
      rfl⟩⟩
  rwa [finrank_euclideanSpace_fin] at h

/-- **A compact connected oriented surface has a type.** -/
theorem exists_isOfType_of_compactSpace (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    [T2Space S] [CompactSpace S] [ConnectedSpace S] : ∃ g n, IsOfType S g n 0 := by
  have hS := TopManifold.isTopologicalManifold_of_model I S hE
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hS
  have : Small.{0} S := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 2) S
  let e : Shrink.{0} S ≃ₜ S := (Shrink.homeomorph _).symm
  have := e.symm.compactSpace
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have hF := hS.of_homeomorph e.symm
  have hb : e ⁻¹' I.interior S = (TopManifold.boundary 2 (Shrink.{0} S))ᶜ := by
    ext x
    rw [mem_preimage, interior_eq_setOf_isPlanarAt I hE, mem_compl_iff, hF.mem_boundary_iff,
      not_not]
    exact ⟨fun ⟨Ψ, hΨ⟩ => ⟨e.toOpenPartialHomeomorph.trans Ψ, by simpa using hΨ⟩,
      fun ⟨Ψ, hΨ⟩ => ⟨e.symm.toOpenPartialHomeomorph.trans Ψ, by simpa using hΨ⟩⟩
  obtain ⟨μ⟩ := nonempty_rOrientation_interior o hE
    (Y := ↥(TopManifold.boundary 2 (Shrink.{0} S))ᶜ) (hb ▸ e.sets rfl)
  obtain ⟨g, n, h⟩ := AlexanderNorm.exists_isOfType_of_rOrientation_compl_boundary hF μ
  exact ⟨g, n, h.of_homeomorph e⟩

end FurtherTheorems.MaximalMarkings
