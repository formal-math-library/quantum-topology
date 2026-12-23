/-
The cylinder over the torus is a compact manifold with non-empty boundary.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# The boundary of the cylinder over the torus

The cylinder `[0, 1] × T²` is a compact oriented three-manifold which is not closed: the two
copies of the torus at its ends are boundary points.
-/

open scoped Manifold

namespace BordismB

/-- The boundary of the cylinder over a closed manifold with a point is not empty. -/
theorem boundary_cylinder_ne_empty {m : ℕ} (S : ClosedOrientedManifold m) [h : Nonempty S.carrier] :
    (𝓡∂ (m + 1)).boundary (cylinder S).carrier ≠ ∅ := by
  intro he
  obtain ⟨x⟩ := h
  have hx : (cylinder S).inEnd x ∈ (𝓡∂ (m + 1)).boundary (cylinder S).carrier := by
    rw [(cylinder S).boundary_eq, (cylinder S).image_inCollar_zero]
    exact Or.inl ⟨x, rfl⟩
  rw [he] at hx
  exact hx

end BordismB
