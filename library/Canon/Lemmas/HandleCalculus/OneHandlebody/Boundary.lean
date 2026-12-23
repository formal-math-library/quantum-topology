/-
Boundary and orientation of the model 1-handlebody.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Model
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.OrientedManifold

/-!
# Boundary and orientation of the model 1-handlebody

* `HandleCalculus.OneHandlebody.isInteriorPoint_iff`: the interior points of the model are the
  points of negative height.
* `HandleCalculus.OneHandlebody.boundary_eq`: the boundary is the frontier in `ℝ⁴`.
* `HandleCalculus.OneHandlebody.nonempty_homeomorph_boundary`: the boundary is homeomorphic to
  the frontier.
* `HandleCalculus.OneHandlebody.exists_orientation`: the model has an orientation that the
  inclusion carries to the standard one.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.OneHandlebody

attribute [local instance] OneHandlebody.chartedSpace

variable (k : ℕ)

/-- The interior points of the model are the points of negative height. -/
theorem isInteriorPoint_iff (x : Trisection.model k) :
    (𝓡∂ 4).IsInteriorPoint x ↔ Model.height k x < 0 := by
  have hH : ContDiff ℝ ∞ fun q => -Model.height k q := (Model.contDiff_height k).neg
  obtain ⟨c, hc, hcx⟩ := Manifold.exists_domainChart_sublevel (m := 3)
    (F := EuclideanSpace ℝ (Fin 0)) (Φ := fun _ => 0) (H := fun q => -Model.height k q)
    (K := Trisection.model k) contDiff_const
    (fun _ _ y => ⟨0, Subsingleton.elim _ _⟩) hH
    (fun y => by simp [Model.mem_model_iff])
    (fun y _ h0 => by
      have hne := Model.fderiv_height_ne_zero (neg_eq_zero.1 h0)
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (Model.height k) y v ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (ContinuousLinearMap.ext h)
      rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const _)
        (hH.differentiable (by simp) y)]
      rintro ⟨a, t⟩
      refine ⟨(t / -(fderiv ℝ (Model.height k) y v)) • v, Prod.ext (Subsingleton.elim _ _) ?_⟩
      simp [fderiv_fun_neg]
      field_simp)
    (by simp) x
  rw [Manifold.DomainChart.isInteriorPoint_iff (exists_domainChart k) c x hc,
    interior_range_modelWithCornersEuclideanHalfSpace]
  exact hcx.trans neg_pos

/-- The boundary of the model is its frontier in `ℝ⁴`. -/
theorem boundary_eq :
    (𝓡∂ 4).boundary (Trisection.model k) = Subtype.val ⁻¹' frontier (Trisection.model k) := by
  ext x
  show (𝓡∂ 4).IsBoundaryPoint x ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ frontier (Trisection.model k)
  rw [(𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff, Model.frontier_model,
    not_lt]
  exact ⟨fun h => (Model.mem_model_iff.1 x.2).antisymm h, fun h => (h : Model.height k x = 0).ge⟩

/-- The boundary of the model is homeomorphic to its frontier. -/
theorem nonempty_homeomorph_boundary :
    Nonempty (↥((𝓡∂ 4).boundary (Trisection.model k)) ≃ₜ ↥(frontier (Trisection.model k))) := by
  have h : (Subtype.val : Trisection.model k → EuclideanSpace ℝ (Fin 4)) ''
      (𝓡∂ 4).boundary (Trisection.model k) = frontier (Trisection.model k) := by
    rw [boundary_eq, Subtype.image_preimage_coe]
    exact inter_eq_right.2 (Model.isClosed_model k).frontier_subset
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)⟩

/-- The model has an orientation that its inclusion carries to the standard one. -/
theorem exists_orientation :
    haveI := isManifold k
    ∃ o : Manifold.Orientation (𝓡∂ 4) (Trisection.model k),
      o.Preserves (Manifold.Orientation.euclidean 4) Subtype.val := by
  have := isManifold k
  exact ⟨_, Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 4) Subtype.val
    ((Manifold.DomainChart.contMDiff_val (exists_domainChart k)).of_le (by simp))
    (Manifold.DomainChart.bijective_mfderiv_val (exists_domainChart k) rfl)⟩

end HandleCalculus.OneHandlebody

end
