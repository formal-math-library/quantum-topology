/-
Charts of the three-sphere missing any given point.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Charts of the sphere

Stereographic projection turned by a rotation is a positive chart of the sphere minus any point.

## Main results

* `FloerLinks.Ball.exists_isSphereChart`: every point is left out by some chart.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A rotation carries the north pole to any point of the sphere. -/
theorem exists_rotation_pole (q : sphere (0 : E₄) 1) :
    ∃ A : E₄ ≃ₗᵢ[ℝ] E₄, A (Knot.spherePole : E₄) = q ∧
      0 < LinearMap.det (A.toLinearEquiv : E₄ →ₗ[ℝ] E₄) := by
  rcases eq_or_ne q Knot.spherePole with rfl | hne
  · exact ⟨LinearIsometryEquiv.refl ℝ E₄, rfl, by simp⟩
  set e : E₄ := EuclideanSpace.single 0 1
  have hdet : ∀ v : E₄, v ≠ 0 → LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = -1 := fun v hv => by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  refine ⟨(ℝ ∙ e)ᗮ.reflection.trans (ℝ ∙ ((Knot.spherePole : E₄) - q))ᗮ.reflection, ?_, ?_⟩
  · have hfix : (ℝ ∙ e)ᗮ.reflection (Knot.spherePole : E₄) = (Knot.spherePole : E₄) :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (by simp [e, Knot.spherePole, EuclideanSpace.inner_single_left]))
    rw [LinearIsometryEquiv.trans_apply, hfix]
    exact Submodule.reflection_sub
      ((norm_eq_of_mem_sphere Knot.spherePole).trans (norm_eq_of_mem_sphere q).symm)
  · refine lt_of_lt_of_eq one_pos (Eq.symm ((LinearMap.det_comp
      (ℝ ∙ ((Knot.spherePole : E₄) - q))ᗮ.reflection.toLinearMap
      (ℝ ∙ e)ᗮ.reflection.toLinearMap).trans ?_))
    rw [hdet _ (sub_ne_zero.2 fun h => hne (Subtype.ext h).symm), hdet e (by simp [e])]
    norm_num

/-- **Every point of the sphere is left out by a chart.** -/
theorem exists_isSphereChart (q : sphere (0 : E₄) 1) : Exists (IsSphereChart q) := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA, hdet⟩ := exists_rotation_pole q
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (sphereEquiv A) :=
    (contMDiff_sphereEquiv A).of_le le_top
  refine ⟨sphereEquiv A ∘ Knot.stereoInv, hs.comp Knot.contMDiff_stereoInv,
    (sphereEquiv A).injective.comp Knot.stereoInv_injective, ?_,
    ((preserves_sphereEquiv_iff 3 A).2 hdet).comp Knot.preserves_stereoInv
      (hs.mdifferentiable (by simp)) (Knot.contMDiff_stereoInv.mdifferentiable (by simp))⟩
  rw [range_comp, Knot.range_stereoInv_eq_compl_pole, image_compl_eq (sphereEquiv A).bijective,
    image_singleton, show sphereEquiv A Knot.spherePole = q from Subtype.ext hA]

end FloerLinks.Ball

end
