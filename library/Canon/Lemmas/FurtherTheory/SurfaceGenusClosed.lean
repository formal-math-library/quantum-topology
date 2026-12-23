/-
Closed surfaces with a genus are orientable.
-/
import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique

/-!
# Closed surfaces that have a genus

A space with `Surface.HasGenus S g` that is locally homeomorphic to the plane has no boundary
circle, so it is the closed orientable surface of genus `g`.

## Main results

* `FurtherTheory.SurfaceGenus.isOfType_of_hasGenus`: a closed surface that has the genus `g` is of
  type `(g, 0, 0)`.
-/

open Set Topology
open StableMappingClass.Moduli.PolygonModel (isOfType_closedSurface)

namespace FurtherTheory.SurfaceGenus

/-- A space that has the genus `g` and is locally homeomorphic to the plane is the closed surface
of genus `g`. -/
theorem isOfType_of_hasGenus {S : Type*} [TopologicalSpace S] {g : ℕ} (h : Surface.HasGenus S g)
    (hS : ∀ x : S, Surface.IsPlanarAt x) : Surface.IsOfType S g 0 0 := by
  obtain ⟨B, rfl, ⟨e⟩⟩ := h
  have hr : rims B = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hk : x ∈ kept B := (kept_inter_discs B ▸ hx : x ∈ kept B ∩ discs B).1
    refine (not_isPlanarAt_iff B ⟨x, hk⟩).2 hx ?_
    exact (Surface.isPlanarAt_homeomorph_iff e.symm).1 (hS _)
  have h0 : IsEmpty (Fin B.holes) := by
    refine ⟨fun i => ?_⟩
    have : B.hole i ⟨1, by simp⟩ ∈ rims B := mem_iUnion.2 ⟨i, _, by simp, rfl⟩
    rw [hr] at this
    exact this
  have hk : kept B = univ := eq_univ_of_forall fun x i => h0.elim i
  exact (isOfType_closedSurface B.genus).of_homeomorph
    (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hk.symm)).trans e.symm)

end FurtherTheory.SurfaceGenus
