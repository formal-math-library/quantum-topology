/-
An oriented boundary is recognised at one point of every component.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer

/-!
# Recognising an oriented boundary

A smooth embedding of a closed manifold onto the boundary of an oriented manifold preserves the
boundary orientation as soon as it does so at one point of every component.  At that point this is
shown by a comparison with another oriented boundary.

## Main results

* `UniversalPairing.isBoundary_of_forall_exists`
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {M W : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {N V : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] [TopologicalSpace V]
  [ChartedSpace (EuclideanHalfSpace 3) V] [IsManifold (𝓡∂ 3) ∞ V]
  {oM : Manifold.Orientation (𝓡 2) M} {oW : Manifold.Orientation (𝓡∂ 3) W}
  {oN : Manifold.Orientation (𝓡 2) N} {oV : Manifold.Orientation (𝓡∂ 3) V} {j : M → W} {i : N → V}

/-- **An oriented boundary is recognised at one point of every component**, by a comparison there
with the oriented boundary `i` of another manifold. -/
theorem isBoundary_of_forall_exists (hi : oN.IsBoundary i oV) (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j)
    (hemb : IsEmbedding j) (hrange : range j = (𝓡∂ 3).boundary W)
    (hinj : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 3) j x)) {e : N → M} {f : V → W}
    (h : ∀ x : M, ∃ (U : Set M) (y : N), IsPreconnected U ∧ x ∈ U ∧ e y ∈ U ∧
      f ∘ i =ᶠ[𝓝 y] j ∘ e ∧ MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f (i y) ∧ oV.PreservesAt oW f (i y) ∧
      MDifferentiableAt (𝓡 2) (𝓡 2) e y ∧ oN.PreservesAt oM e y) :
    oM.IsBoundary j oW := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary W) :=
    BoundaryChart.boundaryChartedSpace 3 W
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 3 W
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary W) := BoundaryChart.isManifold_boundary 3 W
  obtain ⟨oB, hB⟩ := Orientation.exists_isBoundary_subtypeVal (m := 2) hcs oW
  let φ : M → (𝓡∂ 3).boundary W := fun x => ⟨j x, hrange ▸ mem_range_self x⟩
  have hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ := fun x =>
    (contMDiffWithinAt_boundary_iff (m := 2) hcs).2 (hj x)
  have hφe : IsEmbedding φ := IsEmbedding.of_comp hφ.continuous continuous_subtype_val hemb
  have hφs : Surjective φ := fun w => by
    obtain ⟨x, hx⟩ := hrange.superset w.2
    exact ⟨x, Subtype.ext hx⟩
  -- the map to the boundary is a local diffeomorphism
  have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x := fun x => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall hφ) ?_
    have hd : Injective (mfderiv (𝓡 2) (𝓡 2) φ x) := fun v w hvw => hinj x (by
      have hc : mfderiv (𝓡 2) (𝓡∂ 3) j x = (mfderiv (𝓡 2) (𝓡∂ 3)
          (Subtype.val : (𝓡∂ 3).boundary W → W) (φ x)).comp (mfderiv (𝓡 2) (𝓡 2) φ x) :=
        mfderiv_comp x ((hB.1 _).mdifferentiableAt one_ne_zero)
          ((hφ x).mdifferentiableAt (by simp))
      rw [hc]
      exact congrArg (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : (𝓡∂ 3).boundary W → W) (φ x)) hvw)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) φ x
    exact ⟨hd, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hd⟩
  refine hB.comp_of_preserves (hφ.of_le (by simp)) hφe hφs fun x => ?_
  obtain ⟨U, y, hU, hxU, hyU, hcomm, hf, hfo, he, heo⟩ := h x
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun z _ => hl z) hyU ?_ hxU
  exact Orientation.PreservesAt.of_comp_right heo (hi.preservesAt_of_comp_eventuallyEq hB hf hfo
    (((hl _).mdifferentiableAt (by simp)).comp y he) hcomm) ((hl _).mdifferentiableAt (by simp)) he

end UniversalPairing
