import Canon.Published2.LinkProjection.TransverseDoublePoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Transverse double points lie off the boundary

A smooth curve on a surface that touches the boundary is tangent to it.  Two curves through the same
boundary point therefore have the same direction there.

## Main result

* `Published2.LinkProjection.IsTransverseDoublePoint.isInteriorPoint`: a transverse double point of
  a projection to a surface is an interior point of the surface.
-/

open Set
open scoped Manifold Topology

namespace Published2.LinkProjection

variable {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace F] [ChartedSpace H' F] {J : ModelWithCorners ℝ E' H'}

/-- At a boundary point `x` of a manifold some non-zero linear form vanishes on the velocities of
all curves through `x`. -/
theorem exists_velocity_eq_zero {x : F} (h : ¬ J.IsInteriorPoint x) :
    ∃ f : StrongDual ℝ E', f ≠ 0 ∧
      ∀ c : ℝ → F, c 0 = x → f (mfderiv 𝓘(ℝ) J c 0 (1 : ℝ)) = 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point J.convex_range.interior isOpen_interior h
  have hle : ∀ a ∈ range J, f a ≤ f (extChartAt J x x) := fun a ha ↦
    (isClosed_le f.continuous continuous_const).closure_subset_iff.2
      (fun b hb ↦ (hf b hb).le) (J.range_subset_closure_interior ha)
  obtain ⟨y, hy⟩ := J.nonempty_interior
  refine ⟨f, ?_, ?_⟩
  · rintro rfl
    simpa using hf y hy
  rintro c rfl
  by_cases hd : MDifferentiableAt 𝓘(ℝ) J c 0
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact f.map_zero
  have hu : HasFDerivAt (extChartAt J (c 0) ∘ c) (mfderiv 𝓘(ℝ) J c 0) 0 :=
    HasFDerivWithinAt.hasFDerivAt (s := range 𝓘(ℝ)) hd.hasMFDerivAt.2 (by simp)
  have hmax : IsLocalMax (f ∘ extChartAt J (c 0) ∘ c) 0 :=
    .of_forall fun t ↦ hle _ ⟨_, rfl⟩
  exact DFunLike.congr_fun (hmax.hasFDerivAt_eq_zero (f.hasFDerivAt.comp 0 hu)) 1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- A transverse double point of a projection to a surface is not on the boundary of the surface. -/
theorem IsTransverseDoublePoint.isInteriorPoint {p : M → F} {K : Set M} {x : F}
    (h : IsTransverseDoublePoint I J p K x) : J.IsInteriorPoint x := by
  obtain ⟨γ, δ, -, hK, -, -, hs⟩ := h
  by_contra hx
  obtain ⟨f, hf, hv⟩ := exists_velocity_eq_zero hx
  have hγ : p (γ 0) = x := (hK.symm.subset (mem_insert _ _)).2
  have hδ : p (δ 0) = x := (hK.symm.subset (mem_insert_of_mem _ rfl)).2
  refine hf (ContinuousLinearMap.coe_inj.1 (LinearMap.ext_on_range hs fun i ↦ ?_))
  fin_cases i
  · exact hv (p ∘ γ) hγ
  · exact hv (p ∘ δ) hδ

end Published2.LinkProjection
