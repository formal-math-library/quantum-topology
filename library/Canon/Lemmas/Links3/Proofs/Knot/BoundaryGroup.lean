import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Knot.PeripheralSubgroup
import Canon.Lemmas.Manifold3.LinkTubeExterior

/-!
# The boundary groups of a knot exterior

For a 3-manifold `X` and a path from the base point to the boundary, `Manifold3.boundaryGroup` is
the image of the fundamental group of the boundary in that of `X`.  For the exterior of a knot and
a base point on the boundary this is the official `Knot.peripheralSubgroup`; any other path moves
the subgroup along the path.
-/

open Set Metric Topology FundamentalGroup

namespace Published3.Links.BoundaryGroup

/-- An exterior of a knot is a 3-manifold. -/
theorem isTopologicalManifold_of_isExterior {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.IsExterior K E) : TopManifold.IsTopologicalManifold 3 ↥E := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  have h1 := Manifold3.LinkTube.isTopologicalManifold_compl_tubes (n := 1)
    (hν.comp (Homeomorph.uniqueProd (Fin 1) (Circle × ℂ)).isOpenEmbedding)
  have h2 : (ν ∘ Homeomorph.uniqueProd (Fin 1) (Circle × ℂ)) '' {p | ‖p.2.2‖ < 1} =
      ν '' {p | ‖p.2‖ < 1} := by
    rw [image_comp]
    congr 1
    ext p
    exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ hq, fun hp => ⟨(0, p), hp, rfl⟩⟩
  rwa [h2] at h1

/-- Equal subsets have the same image of their fundamental groups. -/
theorem range_map_subtypeVal_congr {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A = B)
    (a : A) :
    (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a).range =
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) ⟨a, h ▸ a.2⟩).range := by
  subst h
  rfl

variable {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : Knot.IsExterior K E)

include h in
/-- A point without a Euclidean neighbourhood in an exterior lies on its boundary torus. -/
theorem mem_boundary_of_mem {x : E} (hx : x ∈ Canon.manifoldBoundary 3 ↥E) :
    x ∈ TopManifold.boundary 3 ↥E :=
  (isTopologicalManifold_of_isExterior h).boundary_eq_other ▸ hx

/-- **Boundary groups of a knot exterior.**  The group of the boundary along a path from `x` to a
boundary point is the official peripheral subgroup at that point, moved to `x` along the path. -/
theorem boundaryGroup_eq_map_peripheralSubgroup {x : E} (j : Manifold3.BoundaryPath x) :
    Manifold3.boundaryGroup j =
      (Knot.peripheralSubgroup h ⟨j.1, mem_boundary_of_mem h j.1.2⟩).map
        (fundamentalGroupMulEquivOfPath j.2).symm.toMonoidHom := by
  rw [Manifold3.boundaryGroup, Canon.CharacterVariety.pi1Image, MonoidHom.range_comp,
    range_map_subtypeVal_congr (isTopologicalManifold_of_isExterior h).boundary_eq_other.symm]
  rfl

/-- **Peripheral subgroups.**  At a base point on the boundary torus of a knot exterior the group of
the boundary is the official peripheral subgroup. -/
theorem boundaryGroup_eq_peripheralSubgroup (x : Canon.manifoldBoundary 3 ↥E) :
    Manifold3.boundaryGroup ⟨x, Path.refl (x : E)⟩ =
      Knot.peripheralSubgroup h ⟨x, mem_boundary_of_mem h x.2⟩ := by
  rw [boundaryGroup_eq_map_peripheralSubgroup h]
  refine (congrArg (Subgroup.map · _) (MonoidHom.ext fun g => ?_)).trans (Subgroup.map_id _)
  exact (MulEquiv.symm_apply_eq _).2 (fundamentalGroupMulEquivOfPath_refl g).symm

end Published3.Links.BoundaryGroup
