/-
The three-sphere without a point as an open set of space.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Manifolds in space off a point

A three-sphere without a point embeds in space, for each orientation of the sphere.

## Main definition

* `FurtherProofs.ContactClass.IsSpaceChart N p φ`: such an embedding.

## Main result

* `FurtherProofs.ContactClass.exists_isSpaceChart`
-/

open Set Function FloerAnalysis Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Off the point `p` the map `φ` embeds the manifold in space and preserves orientation. -/
structure IsSpaceChart (N : BasedThreeManifold) (p : N.carrier)
    (φ : N.carrier → EuclideanSpace ℝ (Fin 3)) : Prop where
  injOn : InjOn φ {p}ᶜ
  isLocalDiffeomorphAt : ∀ x ≠ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x
  preservesAt : ∀ x ≠ p, N.orientation.PreservesAt (Manifold.Orientation.euclidean 3) φ x

/-- The antipodal map of space reverses orientation. -/
theorem preservesAt_neg (x : EuclideanSpace ℝ (Fin 3)) :
    (-Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph x := by
  refine Manifold.Orientation.preservesAt_neg_left_iff.2
    (Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_)
  have h : ∀ v, fderiv ℝ (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)).toDiffeomorph x v = -v := fun v =>
    DFunLike.congr_fun (ContinuousLinearEquiv.neg ℝ).fderiv v
  simp_rw [h]
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]

/-- **The sphere in space.**  Off each point a three-sphere embeds in space. -/
theorem exists_isSpaceChart {N : BasedThreeManifold}
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p : N.carrier) :
    ∃ φ, IsSpaceChart N p φ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set e := stereographic' 3 (Φ p)
  have hs : e.source = {Φ p}ᶜ := stereographic'_source _
  have he := Manifold.stereographic'_mem_maximalAtlas (n := 3) (Φ p)
  have hmem : ∀ x ≠ p, Φ x ∈ e.source := fun x hx => hs ▸ Φ.injective.ne hx
  have hl : ∀ x ≠ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ Φ) x := fun x hx =>
    IsLocalDiffeomorphAt.comp (𝓡 3) _ (Φ.isLocalDiffeomorph x)
      (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e (contMDiffOn_of_mem_maximalAtlas he)
        (contMDiffOn_symm_of_mem_maximalAtlas he) (hmem x hx))
  have hinj : InjOn (e ∘ Φ) {p}ᶜ := fun x hx y hy h =>
    Φ.injective (e.injOn (hmem x hx) (hmem y hy) h)
  have ht : e.target = univ := stereographic'_target _
  have hcon : IsPreconnected ({p}ᶜ : Set N.carrier) := by
    have h1 : ({p}ᶜ : Set N.carrier) = Φ.symm '' (e.symm '' e.target) := by
      rw [e.symm_image_target_eq_source, hs]
      ext x
      refine ⟨fun hx => ⟨Φ x, Φ.injective.ne hx, Φ.symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩ h
      exact hy (Φ.apply_symm_apply y ▸ congrArg Φ h)
    rw [h1]
    exact ((ht ▸ isPreconnected_univ).image _ e.continuousOn_symm).image _
      Φ.symm.continuous.continuousOn
  have hpres : ∀ o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)), ∀ x₀ ≠ p,
      N.orientation.PreservesAt o' (e ∘ Φ) x₀ → ∀ x ≠ p, N.orientation.PreservesAt o' (e ∘ Φ) x :=
    fun o' x₀ hx₀ h₀ x hx => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_compl_singleton hcon
      (fun y hy => ((hl y hy).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
      (fun y hy => ((hl y hy).mfderivToContinuousLinearEquiv (by simp)).bijective) hx₀ h₀ hx
  have hx₀ : Φ.symm (e.symm 0) ≠ p := fun h => by
    have h1 : e.symm 0 ∈ e.source := e.map_target (ht ▸ mem_univ _)
    rw [hs] at h1
    exact h1 (Φ.apply_symm_apply (e.symm 0) ▸ congrArg Φ h)
  rcases Manifold.carriesOrientation_or_neg (E := EuclideanSpace ℝ (Fin 3))
    (E' := EuclideanSpace ℝ (Fin 3)) (N.orientation.toFun (Φ.symm (e.symm 0)))
    ((Manifold.Orientation.euclidean 3).toFun ((e ∘ Φ) (Φ.symm (e.symm 0))))
    ((hl _ hx₀).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨e ∘ Φ, hinj, hl, hpres _ _ hx₀ h⟩
  · refine ⟨(ContinuousLinearEquiv.neg ℝ).toDiffeomorph ∘ e ∘ Φ,
      fun x hx y hy h => hinj hx hy (neg_injective h), fun x hx =>
        IsLocalDiffeomorphAt.comp (𝓡 3) _ (hl x hx) (Diffeomorph.isLocalDiffeomorph _ _),
      fun x hx => (preservesAt_neg _).comp
        (hpres (-Manifold.Orientation.euclidean 3) _ hx₀ h x hx)
        ((ContinuousLinearEquiv.toDiffeomorph _).contMDiff.mdifferentiableAt (by simp))
        ((hl x hx).contMDiffAt.mdifferentiableAt (by simp))⟩

end FurtherProofs.ContactClass

end
