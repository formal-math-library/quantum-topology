/-
Inverses of local diffeomorphisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Lift

/-!
# Inverses of local diffeomorphisms of orbifolds

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt.eventually`: a local diffeomorphism
  at a point is one near this point.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt.symm`: the inverse.
-/

open scoped Manifold Topology
open Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace J Y] {x : X}

/-- A local diffeomorphism at a point is one near this point. -/
theorem eventually {f : X → Y} (h : IsLocalDiffeomorphAt I J f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt I J f y := by
  obtain ⟨j, e, he, hj⟩ := h
  have h1 : proj '' e.source ∈ 𝓝 x :=
    (isOpenMap_proj _ e.open_source).mem_nhds ⟨_, he.lift_mem_source, proj_lift x⟩
  filter_upwards [h1, eventually_eventually_nhds.2 hj] with y hy hjy
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨e', he', -⟩ := he.exists_comp_move_eventuallyEq hu
  exact ⟨j, e', he', hjy⟩

/-- The inverse of a local diffeomorphism. -/
theorem symm {q : X ≃ₜ Y} (h : IsLocalDiffeomorphAt I J q x) :
    IsLocalDiffeomorphAt J I q.symm (q x) := by
  obtain ⟨j, e, he, hj⟩ := h
  have hx := he.mem_source
  rw [hj.self_of_nhds]
  refine ⟨j.symm, e.symm, he.symm, ?_⟩
  have h1 := (j.continuousAt_symm (j.map_source hx)).tendsto
  rw [j.left_inv hx] at h1
  filter_upwards [j.open_target.mem_nhds (j.map_source hx), h1.eventually hj] with y hy hy'
  rw [j.right_inv hy] at hy'
  exact q.symm_apply_eq.2 hy'.symm

end FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt
