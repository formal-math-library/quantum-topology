/-
The homology groups of a closed oriented surface have no torsion.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange.Basic
import Canon.Lemmas.Surface.PuncturedBorderedType.Basic

/-!
# The components of a closed oriented surface have a genus

* `FurtherTheory.OddTheory.exists_isOfType_connectedComponent`: the components of a closed oriented
  surface have a genus.
-/

open BordismB CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.OddTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The components of a closed oriented surface have a genus. -/
theorem exists_isOfType_connectedComponent (S : ClosedOrientedManifold 2) (x : S.carrier) :
    ∃ g : ℕ, Surface.IsOfType (connectedComponent x) g 0 0 := by
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 S.carrier ∞
  obtain ⟨oK, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    S.orientation Ψ).exists
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Ψ x)
  have himage : Ψ.toHomeomorph '' connectedComponent x = connectedComponent (Ψ x) := by
    have h := Ψ.toHomeomorph.image_connectedComponentIn (mem_univ x)
    rwa [image_univ, Ψ.toHomeomorph.range_coe, connectedComponentIn_univ,
      connectedComponentIn_univ] at h
  exact ⟨g, hg.of_homeomorph
    ((Ψ.toHomeomorph.image _).trans (Homeomorph.setCongr himage)).symm⟩

end FurtherTheory.OddTheory

end
