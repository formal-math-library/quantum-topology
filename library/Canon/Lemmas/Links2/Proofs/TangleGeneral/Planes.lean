import Canon.TangleGeneral.Descent.Proofs.Family

/-!
# The space of normal planes

The labels of tangles in the proofs on the general tangle hypothesis lie over a space of planes,
`TangleGeneral.Descent.Planes r e n`.  It is the official Grassmannian `RealGrassmannian` of the
planes of dimension `r + e` in the Euclidean space with `r + (e + n)` coordinates, the first `r` of
which are listed apart.

## Main results

* `Published2.Links.NormalPlanes.planes_eq`: the two spaces are equal.
* `Published2.Links.NormalPlanes.exists_homeomorph`: hence the space of normal planes is the
  classical Grassmannian of the planes of dimension `r + e` in `ℝ^(r + (e + n))`.
-/

open Module

attribute [local instance] RealGrassmannian.topology

namespace Published2.Links.NormalPlanes

/-- The space of normal planes is the Grassmannian. -/
theorem planes_eq (r e n : ℕ) : TangleGeneral.Descent.Planes r e n =
    RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :=
  rfl

/-- The space of normal planes is the Grassmannian of the planes of dimension `r + e` in
`ℝ^(r + (e + n))`: a plane is carried to the plane with the same points, whose coordinates are
numbered in one row. -/
theorem exists_homeomorph (r e n : ℕ) :
    ∃ h : TangleGeneral.Descent.Planes r e n ≃ₜ
        RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin (r + (e + n)))),
      ∀ P x, x ∈ RealGrassmannian.toSubmodule P ↔
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv x ∈
          RealGrassmannian.toSubmodule (h P) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := r) (n := e + n))
  have hrange : ∀ P : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →L[ℝ] _,
      (L.conjStarAlgEquiv P).range = P.range.map (L.toLinearEquiv : _ →ₗ[ℝ] _) := fun P => by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨P (L.symm x), ⟨L.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨L x, congrArg (fun z => L (P z)) (L.symm_apply_apply x)⟩
  refine ⟨L.toContinuousLinearEquiv.conjContinuousAlgEquiv.toHomeomorph.subtype fun P => ?_,
    fun P x => ?_⟩
  · refine and_congr ⟨fun h => h.map L.conjStarAlgEquiv, fun h => ?_⟩ ?_
    · have := IsStarProjection.map (x := L.conjStarAlgEquiv P) h L.conjStarAlgEquiv.symm
      rwa [StarAlgEquiv.symm_apply_apply] at this
    · rw [← LinearEquiv.finrank_map_eq L.toLinearEquiv]
      exact iff_of_eq (congrArg (fun V : Submodule ℝ _ => finrank ℝ V = r + e) (hrange P).symm)
  · refine Iff.trans ?_ (iff_of_eq (congrArg (L x ∈ ·) (hrange P.1))).symm
    exact ((Submodule.mem_map_equiv (e := L.toLinearEquiv) (x := L x) P.1.range).trans
      (iff_of_eq (congrArg (· ∈ P.1.range) (L.symm_apply_apply x)))).symm

end Published2.Links.NormalPlanes
