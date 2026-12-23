/-
The empty surface as the surface with boundary on a surface in a four-manifold.
-/
import Canon.InstantonFloer.OmegaOne

/-!
# The position of the empty surface

* `SingularInstanton.meetsAlongBoundary_empty`: the empty surface is in the position that is asked of
  a compact surface with its boundary on a given surface in a four-manifold.
* `SingularInstanton.RegluedCover.exists_sheet_eq`: without a cut the double cover has a point with
  each label over each point.
-/

open Set
open scoped Manifold ContDiff

namespace SingularInstanton

noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Empty :=
  ChartedSpace.empty _ _

/-- The empty surface meets every surface along its boundary. -/
theorem meetsAlongBoundary_empty {X F : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {j : F → X}
    (hj : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ j) :
    MeetsAlongBoundary j (Empty.elim : Empty → X) where
  surface := hj
  embedding := ⟨⟨ℝ, inferInstance, inferInstance, fun x => x.elim⟩, .of_subsingleton _⟩
  boundary_subset := by
    rintro _ ⟨x, -, -⟩
    exact x.elim
  finite_crossings := toFinite _
  normal x := x.elim
  transverse x := x.elim

/-- Without a cut the double cover has a point with each label over each point. -/
theorem RegluedCover.exists_sheet_eq {S : Type} [TopologicalSpace S] {C : Set S} (hC : C = ∅)
    (s : S) (i : ℤˣ) : ∃ y : proj C ⁻¹' Cᶜ, proj C y = s ∧ sheet C y = i := by
  subst hC
  exact ⟨⟨⟨s, ((fun _ => i : S → ℤˣ) : Filter.Germ _ ℤˣ), univ, fun _ => i,
    ⟨isOpen_univ, fun _ _ => .of_forall fun _ => rfl, fun c hc => hc.2.elim⟩, mem_univ _, rfl⟩,
      notMem_empty _⟩, rfl, rfl⟩

end SingularInstanton
