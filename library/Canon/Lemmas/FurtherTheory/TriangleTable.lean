/-
Ideal triangulations on a Farey set with a given table of triangles.
-/
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.Surface.IdealRealization.ModelPattern

/-!
# Triangulations with a given table of triangles

A table `side : Fin n → Fin 3 → ι` lists the sides of `n` triangles counterclockwise.  If every
index is one side or two and the triangles are connected, the surface glued from them has an ideal
triangulation on a Farey set which lies over the table.
-/

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

/-- Every connected table of triangles is that of an ideal triangulation on a Farey set. -/
theorem exists_liesOver_of_faceLinked {n : ℕ} {ι : Type*} (side : Fin n → Fin 3 → ι)
    (hsurj : ∀ i, ∃ f k, side f k = i) (hle : Surface.SideLeTwo side) (f₀ : Fin n)
    (h : ∀ f, Relation.ReflTransGen (Surface.FaceLinked side) f f₀) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → Surface.IdealRealization side) (cusp : C → Filter E)
      (T : FareySet.IdealTriangulation G p cusp ι), LiesOver G T.label side := by
  have := Surface.IdealRealization.connectedSpace_of_faceLinked f₀ h
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, -⟩ :=
    exists_lift_of_surface (Surface.IdealTriangulation.ofSide side hsurj hle)
  exact ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, T, π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩

end FurtherTheory
