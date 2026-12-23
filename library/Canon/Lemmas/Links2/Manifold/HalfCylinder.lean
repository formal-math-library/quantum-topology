/-
The boundary of a half-open cylinder and its identity collar.
-/
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# The half-open cylinder over a manifold without boundary

Let `P` be a smooth manifold without boundary.  The boundary of `[0, ∞) × P` is the zero section
`{0} × P`, so it is homeomorphic to `P`; with the smooth structure of `P` it has the identity
collar.

## Main results

* `Published2.boundary_halfLine_prod`: the boundary of `[0, ∞) × P` is the zero section.
* `Published2.boundaryHomeomorph`: its identification with `P`.
* `Published2.isCollarNeighbourhood_boundary_halfLine_prod`: the identity collar of the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2

variable {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  (JP : ModelWithCorners ℝ EP HP) (P : Type) [TopologicalSpace P] [ChartedSpace HP P]
  [BoundarylessManifold JP P]

/-- The boundary of the half-open cylinder `[0, ∞) × P` is its zero section. -/
theorem boundary_halfLine_prod :
    ((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P) = Manifold.zeroSection P := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  ext p
  constructor
  · intro h
    exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 h.1
  · intro h
    exact ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).2 h, mem_univ _⟩

/-- The boundary of the half-open cylinder `[0, ∞) × P` is homeomorphic to `P`. -/
def boundaryHomeomorph : ((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P) ≃ₜ P :=
  (Homeomorph.setCongr (boundary_halfLine_prod JP P)).trans (Manifold.zeroSectionHomeomorph P)

/-- The boundary of the half-open cylinder `[0, ∞) × P`, with the smooth structure of `P`, has the
identity collar `(t, (0, y)) ↦ (t, y)` of width `1`. -/
theorem isCollarNeighbourhood_boundary_halfLine_prod [IsManifold JP ∞ P] :
    letI : ChartedSpace HP (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
      (boundaryHomeomorph JP P).chartedSpacePullback
    haveI : IsManifold JP ∞ (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
      (boundaryHomeomorph JP P).isManifold_pullback JP ∞
    Manifold.IsCollarNeighbourhood ((𝓡∂ 1).prod JP) JP
      (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) 1
      {p | Manifold.halfLineCoord p.1 ≤ 1} (fun q => (Manifold.halfLineMk q.1, q.2.1.2)) := by
  have key : ∀ (F : Set (EuclideanHalfSpace 1 × P)) (hF : F = Manifold.zeroSection P),
      letI : ChartedSpace HP F := ((Homeomorph.setCongr hF).trans
        (Manifold.zeroSectionHomeomorph P)).chartedSpacePullback
      haveI : IsManifold JP ∞ F := ((Homeomorph.setCongr hF).trans
        (Manifold.zeroSectionHomeomorph P)).isManifold_pullback JP ∞
      Manifold.IsCollarNeighbourhood ((𝓡∂ 1).prod JP) JP F 1
        {p | Manifold.halfLineCoord p.1 ≤ 1}
        (fun q => (Manifold.halfLineMk q.1, q.2.1.2)) := by
    rintro F rfl
    exact Manifold.isCollarNeighbourhood_zeroSection JP P
  exact key _ (boundary_halfLine_prod JP P)

end Published2
