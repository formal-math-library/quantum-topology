import Canon.Lemmas.Links3.Proofs.Heegaard.PointedDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg.Swap
import Canon.Published3.HeegaardDiagram.Conjugate

/-!
# Heegaard diagrams with the two families of circles exchanged

The proofs on smooth surfaces exchange the two families of circles of a pointed Heegaard diagram and
reverse the orientation of the surface.  On Riemann surfaces this is the official conjugate of a
pointed diagram.

## Main result

* `Published3.Links.Heegaard.IsIsomorphism.exists_conjugate`: smooth diagrams that are isomorphic to
  a pointed diagram become isomorphic to its conjugate.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (D : FloerAnalysis.PointedDiagram)

/-- The identity map from the surface of a pointed diagram to its conjugate. -/
def toConjugate : (smoothDiagram D).swap.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯
    (smoothDiagram (HeegaardDiagram.conjugate D)).surface :=
  (toPlane D.Surface).symm.trans ((ConjugateSurface.diffeomorph D.Surface).trans
    (toPlane (HeegaardDiagram.conjugate D).Surface))

/-- The identity map to the conjugate surface reverses the orientation. -/
theorem isOrientationPreserving_toConjugate :
    IsOrientationPreserving (smoothDiagram D).swap.orientation
      (smoothDiagram (HeegaardDiagram.conjugate D)).orientation (toConjugate D) := by
  intro (x : D.Surface)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) (toConjugate D) (toPlane D.Surface x)
  have h1 := (hasMFDerivAt_toPlane (S := (HeegaardDiagram.conjugate D).Surface)
    (ConjugateSurface.of D.Surface x)).comp x (ConjugateSurface.hasMFDerivAt_of x)
  have h2 := ((toConjugate D).contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp x
    (hasMFDerivAt_toPlane x)
  have h3 := hasMFDerivAt_unique h2 h1
  have hA : A.toLinearMap = Frame.toPlane.toLinearEquiv.toLinearMap ∘ₗ
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ
        Frame.toPlane.toLinearEquiv.symm.toLinearMap := LinearMap.ext fun v =>
    (congrArg A (Frame.toPlane.apply_symm_apply v)).symm.trans
      (DFunLike.congr_fun h3 (Frame.toPlane.symm v))
  have hdet : LinearMap.det A.toLinearMap = -1 := by
    rw [hA]
    exact (LinearMap.det_conj _ _).trans Complex.det_conjAe
  have hb : Bijective A.toLinearMap := by
    rw [hA]
    exact Frame.toPlane.bijective.comp (Complex.conjCLE.bijective.comp Frame.toPlane.symm.bijective)
  refine (preservesOrientation_or_neg hb (-euclideanOrientation 2)
    (euclideanOrientation 2)).resolve_right fun h => ?_
  have := hdet ▸ (preservesOrientation_self_iff_det_pos _ _).1 h
  norm_num at this

/-- The exchanged smooth diagram of a pointed diagram is the smooth diagram of its conjugate. -/
theorem isIsomorphism_toConjugate : IsIsomorphism (toConjugate D) where
  isOrientationPreserving := isOrientationPreserving_toConjugate D
  range_alpha := (range_image_beta D (ConjugateSurface.of D.Surface)).trans
    (range_alpha_smoothDiagram (HeegaardDiagram.conjugate D)).symm
  range_beta := (range_image_alpha D (ConjugateSurface.of D.Surface)).trans
    (range_beta_smoothDiagram (HeegaardDiagram.conjugate D)).symm
  image_base := (range_comp _ _).symm

/-- An isomorphism of smooth diagrams is one of the exchanged diagrams. -/
theorem IsIsomorphism.swap {H K : PointedHeegaardDiagram}
    {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ K.surface} (hΦ : IsIsomorphism Φ) :
    IsIsomorphism (H := H.swap) (H' := K.swap) Φ where
  isOrientationPreserving x := preservesOrientation_neg_iff.2 (hΦ.isOrientationPreserving x)
  range_alpha := hΦ.range_beta
  range_beta := hΦ.range_alpha
  image_base := hΦ.image_base

variable {D}

/-- **The conjugate diagram.**  If a smooth diagram is isomorphic to the pointed diagram `D`, then
the smooth diagram with the two families of circles exchanged and the orientation reversed is
isomorphic to the official conjugate of `D`. -/
theorem IsIsomorphism.exists_conjugate {H : PointedHeegaardDiagram}
    {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface} (hΦ : IsIsomorphism Φ) :
    ∃ Ψ : H.swap.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram (HeegaardDiagram.conjugate D)).surface,
      IsIsomorphism Ψ :=
  ⟨_, hΦ.swap.trans (isIsomorphism_toConjugate D)⟩

end Published3.Links.Heegaard
