/-
The boundary of the surface with one boundary circle is path connected.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.TypeBoundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The boundary circle

## Main results

* `Surface.OneBoundary.isPathConnected_boundary`: the boundary circle is path connected.
-/

open Set Metric TopManifold

namespace Surface.OneBoundary

/-- The boundary circle of the surface is path connected: it corresponds to the rim of the one
removed disc. -/
theorem isPathConnected_boundary {g : ℕ} (S : OneBoundary g) : IsPathConnected S.boundary := by
  have hb : S.boundary = {s | ¬ IsPlanarAt s} :=
    S.isOfType.topManifold_boundary_eq_setOf_not_isPlanarAt
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := S.isOfType
  have hsub := circles_subset_compl_discs D (P : Set (standard g))
    (fun j => (hD j).injective) hdisj hDP
  have hcirc : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 hcirc
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → S.carrier := fun u =>
    e.symm ⟨D 0 u, hsub (mem_iUnion.2 ⟨0, u, u.2, rfl⟩)⟩
  have hrange : range f = S.boundary := by
    ext s
    rw [hb, mem_ofPred_eq, ← isPlanarAt_homeomorph_iff e,
      not_isPlanarAt_compl_discs_iff D (P : Set (standard g))
        hM (fun j => (hD j).continuous) P.finite_toSet]
    constructor
    · rintro ⟨u, rfl⟩
      simp only [f, Homeomorph.apply_symm_apply]
      exact mem_iUnion.2 ⟨0, u, u.2, rfl⟩
    · intro hs
      obtain ⟨j, u, hu, hus⟩ := mem_iUnion.1 hs
      refine ⟨⟨u, hu⟩, ?_⟩
      simp only [f]
      rw [e.symm_apply_eq]
      refine Subtype.ext ?_
      rw [← hus, Subsingleton.elim j 0]
  rw [← hrange]
  exact isPathConnected_range
    (e.symm.continuous.comp (((hD 0).continuous.comp continuous_subtype_val).subtype_mk _))

end Surface.OneBoundary
