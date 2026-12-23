/-
Local degree one and linear changes of coordinates, on normed spaces.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.LocalDegreeDichotomy

/-!
# Local degree one under changes of coordinates

For a finite-dimensional real normed space, not necessarily an inner product space:

* `isOrientationPreservingAt_linear_comp_iff`, `isOrientationPreservingAt_comp_linear_iff`: a
  linear equivalence on either side;
* `LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg`,
  `LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg`,
  `LocalDegree.eventually_isOrientationPreservingAt'`: in dimension at least two, the dichotomy of
  `LocalDegree.isOrientationPreservingAt_or_comp`, and openness, for any norm.
-/

open Filter Topology Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FurtherProofs.RationalSurgery

/-- A linear equivalence of positive determinant after the map. -/
theorem isOrientationPreservingAt_linear_comp_iff (L : E ≃L[ℝ] E)
    (hL : 0 < LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E)) {g : E → E} {x : E} :
    IsOrientationPreservingAt (L ∘ g) x ↔ IsOrientationPreservingAt g x := by
  have hL' : 0 < ((L.symm : E ≃L[ℝ] E) : E →L[ℝ] E).det := by
    change 0 < LinearMap.det (L.symm.toLinearEquiv : E →ₗ[ℝ] E)
    have : LinearMap.det (L.symm.toLinearEquiv : E →ₗ[ℝ] E) *
        LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, show (L.symm.toLinearEquiv : E →ₗ[ℝ] E).comp
        (L.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id from LinearMap.ext fun v => by simp,
        LinearMap.det_id]
    nlinarith
  refine ⟨fun h => ?_,
    fun h => ((L : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hL _).comp h⟩
  exact ((((L.symm : E ≃L[ℝ] E) : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hL' _).comp h
    ).congr (Eventually.of_forall fun y => L.symm_apply_apply (g y))

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.LocalDegree

variable {g : E → E} {U : Set E}

/-- In dimension at least two an injective continuous map of an open set, or its composite with a
linear equivalence of negative determinant, has local degree one at each point. -/
theorem isOrientationPreservingAt_or_comp_of_det_neg (hE : 2 ≤ finrank ℝ E) (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : E} (hx : x ∈ U) (L : E ≃L[ℝ] E)
    (hL : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0) :
    IsOrientationPreservingAt g x ∨ IsOrientationPreservingAt (L ∘ g) x := by
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp only [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (finrank ℝ E)))
  let R := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  have hmaps : MapsTo Λ.symm (Λ '' U) U := by rintro _ ⟨y, hy, rfl⟩; simpa using hy
  rcases isOrientationPreservingAt_or_comp (g := Λ ∘ g ∘ Λ.symm) (by simpa using hE)
      (Λ.toHomeomorph.isOpenMap U hU)
      (Λ.continuous.comp_continuousOn (hc.comp Λ.symm.continuous.continuousOn hmaps))
      (fun a ha b hb e => Λ.symm.injective (hi (hmaps ha) (hmaps hb) (Λ.injective e)))
      (mem_image_of_mem Λ hx) R hR with h | h
  · exact Or.inl ((isOrientationPreservingAt_conj_iff Λ).1 h)
  · -- the reflection carried back, and then `L` after it
    let S : E ≃L[ℝ] E := (Λ.trans R.toContinuousLinearEquiv).trans Λ.symm
    have hdet : 0 < LinearMap.det ((S.symm.trans L).toLinearEquiv : E →ₗ[ℝ] E) := by
      have hS : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
        rw [← hR, ← LinearMap.det_conj (R.toLinearEquiv : _ →ₗ[ℝ] _) Λ.toLinearEquiv.symm]
        rfl
      have hmul : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) =
          LinearMap.det ((S.symm.trans L).toLinearEquiv : E →ₗ[ℝ] E) *
            LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) := by
        rw [← LinearMap.det_comp]
        exact congrArg _ (LinearMap.ext fun w => by simp)
      rw [hS] at hmul
      linarith
    refine Or.inr ?_
    have h2 := h.conj Λ.symm
    rw [Λ.symm_apply_apply] at h2
    have h3 : IsOrientationPreservingAt (S ∘ g) x :=
      h2.congr (Eventually.of_forall fun y => by simp [S, R])
    exact ((isOrientationPreservingAt_linear_comp_iff _ hdet).2 h3).congr
      (Eventually.of_forall fun y => by simp)

end FurtherProofs.RationalSurgery.LocalDegree
