import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Finite products of manifolds

A finite product of manifolds of class `C^n` is a manifold of class `C^n`, modelled on the
product of the models, and its projections to the factors are of class `C^n`.

## Main statements

* `Manifold.isManifold_pi`: a finite product of manifolds is a manifold.
* `Manifold.contMDiff_pi_apply`: the projections of a finite product of manifolds.
* `Manifold.contMDiff_pi`: a map to a finite product of manifolds with components of class `C^n`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {H : ι → Type*}
  [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)) {n : WithTop ℕ∞}
  (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]

/-- A finite product of manifolds of class `C^n` is a manifold of class `C^n`, modelled on the
product of the models. -/
instance isManifold_pi [∀ i, IsManifold (I i) n (M i)] :
    IsManifold (ModelWithCorners.pi I) n (∀ i, M i) := by
  refine isManifold_of_contDiffOn _ n _ ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn 𝕜 n (I i ∘ ((e i).symm ≫ₕ e' i) ∘ (I i).symm)
      ((I i).symm ⁻¹' ((e i).symm ≫ₕ e' i).source ∩ range (I i)) :=
    ((mem_groupoid_of_pregroupoid (PG := contDiffPregroupoid n (I i))).1
      (HasGroupoid.compatible (G := contDiffGroupoid n (I i)) (he i (mem_univ i))
        (he' i (mem_univ i)))).1
  refine hi.comp (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i).contDiff.contDiffOn ?_
  rintro x ⟨hx, y, rfl⟩
  exact ⟨⟨hx.1 i (mem_univ i), hx.2 i (mem_univ i)⟩, y i, rfl⟩

variable {M}

/-- The projections of a finite product of manifolds to the factors are of class `C^n`. -/
theorem contMDiff_pi_apply [∀ i, IsManifold (I i) n (M i)] (i : ι) :
    ContMDiff (ModelWithCorners.pi I) (I i) n fun f : ∀ i, M i => f i := by
  intro f
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply i).continuousAt, ?_⟩
  have hL : ContDiffWithinAt 𝕜 n (fun x : ∀ i, E i => x i) (range (ModelWithCorners.pi I))
      (extChartAt (ModelWithCorners.pi I) f f) :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i).contDiff.contDiffWithinAt
  refine hL.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := ModelWithCorners.pi I) f] with x hx
  have hxi : x i ∈ (extChartAt (I i) (f i)).target :=
    ⟨hx.1 i (mem_univ i), hx.2 i (mem_univ i)⟩
  exact (extChartAt (I i) (f i)).right_inv hxi

/-- A map to a finite product of manifolds is of class `C^n` when its components are. -/
theorem contMDiff_pi {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G} {X : Type*} [TopologicalSpace X]
    [ChartedSpace G X] {f : X → ∀ i, M i} (hf : ∀ i, ContMDiff J (I i) n fun x => f x i) :
    ContMDiff J (ModelWithCorners.pi I) n f := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_pi fun i => (hf i).continuous).continuousAt, ?_⟩
  have h : (extChartAt (ModelWithCorners.pi I) (f x) ∘ f) =
      fun y i => extChartAt (I i) (f x i) (f y i) := rfl
  rw [h]
  exact contMDiffAt_pi_space.2 fun i => (contMDiffAt_iff_target.1 (hf i x)).2

end Manifold
