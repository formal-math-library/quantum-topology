import Canon.Lemmas.Surface.IdealRealization.Double
import Canon.Published.Surface.DoubleTriangulation

/-!
# The double of an ideal triangulation

The double of a triangulated surface with boundary is glued from the triangles and their mirror
images. `Surface.IdealRealization.doubleSide` labels their sides by two copies of the set of edges,
and leaves the second copies of the boundary edges unused. The ideal triangulation
`Published.Surface.doubleTriangulation` has the same labelling with only the labels that are used as
edges.

## Main results

* `Published.Links.DoubleTriangulation.doubleSide_eq`: the two labellings agree.
* `Published.Links.DoubleTriangulation.homeomorph`: the two doubles are the same surface.
* `Published.Links.DoubleTriangulation.exists_side_eq`: the labellings of ideal triangulations are
  those of finitely many triangles in which every label is used once or twice.
-/

open Surface Surface.IdealRealization

namespace Published.Links.DoubleTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- A side lies on a boundary edge exactly when it is a boundary side. -/
theorem isBoundaryEdge_side_iff (f : F) (k : Fin 3) :
    T.IsBoundaryEdge (T.side f k) ↔ IsBoundarySide T.side f k :=
  ⟨fun h _ hq => h.unique hq rfl, fun h => ⟨(f, k), rfl, h⟩⟩

/-- **The double of an ideal triangulation.** The labelling `Surface.IdealRealization.doubleSide` of
the sides of the triangles and of their mirror images is that of
`Published.Surface.doubleTriangulation`, whose edges are the edges of the surface and a second copy
of those that are not boundary edges. -/
theorem doubleSide_eq (f : F ⊕ F) (k : Fin 3) :
    doubleSide T.side f k =
      Sum.map id Subtype.val ((Published.Surface.doubleTriangulation T).side f k) := by
  obtain f | f := f
  · rfl
  · change _ = Sum.map id Subtype.val (Published.Surface.mirrorEdge T (T.side f (-k)))
    by_cases h : IsBoundarySide T.side f (-k)
    · rw [doubleSide_inr_of_boundary h, Published.Surface.mirrorEdge,
        dif_pos ((isBoundaryEdge_side_iff T f (-k)).2 h)]
      rfl
    · rw [doubleSide_inr_of_not_boundary h, Published.Surface.mirrorEdge,
        dif_neg fun h' => h ((isBoundaryEdge_side_iff T f (-k)).1 h')]
      rfl

/-- The same sides are glued in the two doubles. -/
theorem sideGlued_iff (p q : (_ : F ⊕ F) × idealTriangle) :
    SideGlued (doubleSide T.side) p q ↔
      SideGlued (Published.Surface.doubleTriangulation T).side p q := by
  simp only [SideGlued, doubleSide_eq,
    (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩).eq_iff]

/-- The surfaces glued from the two labellings are homeomorphic. -/
def homeomorph :
    IdealRealization (doubleSide T.side) ≃ₜ
      IdealRealization (Published.Surface.doubleTriangulation T).side where
  toEquiv := Quot.congrRight (sideGlued_iff T)
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- The homeomorphism of the two doubles is the identity on every triangle and on every mirror
image. -/
@[simp]
theorem homeomorph_mk (f : F ⊕ F) (x : idealTriangle) :
    homeomorph T (IdealRealization.mk _ f x) = IdealRealization.mk _ f x := rfl

/-- Every labelling of the sides of finitely many triangles in which each label is used once or
twice is the labelling of an ideal triangulation, so that it has both doubles. -/
theorem exists_side_eq [Finite F] {side : F → Fin 3 → E} (hsurj : ∀ e, ∃ f k, side f k = e)
    (htwo : SideLeTwo side) : ∃ T : IdealTriangulation (IdealRealization side) F E, T.side = side :=
  ⟨⟨side, inferInstance, hsurj, htwo, .refl _⟩, rfl⟩

end Published.Links.DoubleTriangulation
