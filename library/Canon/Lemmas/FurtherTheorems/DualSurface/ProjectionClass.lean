import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleFibre
import Canon.Manifold3.ThurstonNormOfHom

/-!
# The class of the projection of a product with the circle

The projection `S¹ × F → S¹` gives a class of `S¹ × F`, the number of turns around the circle.  It
takes every value, and the slices `{p} × F` are dual to it.

## Main results

* `FurtherTheorems.DualSurface.exists_windingNumber_map_fst_eq`: the class takes every value.
* `FurtherTheorems.DualSurface.isDualSurface_fst`: the slices are dual to it.
-/

open Manifold3

namespace FurtherTheorems.DualSurface

variable {F : Type*} [TopologicalSpace F]

/-- Some loop of `S¹ × F` turns `n` times around the circle. -/
theorem exists_windingNumber_map_fst_eq (x₀ : Circle × F) (n : Multiplicative ℤ) :
    ∃ γ : FundamentalGroup (Circle × F) x₀,
      Circle.windingNumber x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ γ) = n := by
  obtain ⟨γ, hγ⟩ := (Circle.fundamentalGroupEquiv x₀.1).surjective n
  let s : C(Circle, Circle × F) := (ContinuousMap.id Circle).prodMk (.const Circle x₀.2)
  refine ⟨FundamentalGroup.map s x₀.1 γ, ?_⟩
  have h1 : FundamentalGroup.map ContinuousMap.fst x₀ (FundamentalGroup.map s x₀.1 γ) = γ :=
    (FundamentalGroup.map_comp_apply ContinuousMap.fst s x₀.1 γ).symm.trans
      (FundamentalGroup.map_id_apply x₀.1 γ)
  rw [h1, ← hγ]
  exact Circle.ofAdd_round_monodromy_exp _ _

/-- The slices `{p} × F` of `S¹ × F` are dual to the class of the projection to the circle. -/
theorem isDualSurface_fst (x₀ : Circle × F) (p : Circle) :
    IsDualSurface ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × F | q.1 = p} := by
  obtain ⟨e, he⟩ := Bundle.Trivialization.exists_fst (F := F) p
  obtain ⟨h, hh⟩ := e.exists_homeomorph_preimage_baseSet
  exact ⟨ContinuousMap.fst, p, e.baseSet, h, e.open_baseSet, he, rfl, hh, fun _ => rfl⟩

end FurtherTheorems.DualSurface
