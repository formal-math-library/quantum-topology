/-
Raw pairs of pants in a surface bordism are embedded pairs of pants.
-/
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Links3.Proofs.Bordism.StandardPants
import Canon.Published3.Surface.EmbeddedPants

/-!
# Embedded pairs of pants in surface bordisms

The classification of surface bordisms maps its standard pair of pants `BordismB.pantsDomain` in the
complex plane to the bordism, `BordismB.IsRawPants`.  In the coordinates of the Euclidean plane
these maps are the embedded pairs of pants `Published3.IsEmbeddedPants` that are parametrised by the
standard pair of pants.
-/

open Set BordismB
open scoped Manifold ContDiff

namespace Published3.Links.EmbeddedPants

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {d : ℂ → W.carrier}

/-- An oriented local diffeomorphism may be read in the Euclidean plane. -/
theorem isPlaneDiffeoAt_iff (z : ℂ) : IsPlaneDiffeoAt W.orientation d z ↔
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (d ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr z) ∧
    (Manifold.Orientation.euclidean 2).PreservesAt W.orientation
      (d ∘ Complex.orthonormalBasisOneI.repr.symm) (Complex.orthonormalBasisOneI.repr z) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e z :=
    e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z
  have he' (y : EuclideanSpace ℝ (Fin 2)) : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ e.symm y :=
    e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph y
  have hc : (d ∘ e.symm) ∘ e = d := funext fun z => congrArg d (e.symm_apply_apply z)
  constructor
  · rintro ⟨h, ho⟩
    have h' : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (d ∘ e.symm) (e z) :=
      (he' (e z)).comp (𝓡∂ 2) W.carrier (by rwa [e.symm_apply_apply])
    refine ⟨h', (preserves_complexToEuclidean z).of_comp_right ?_
      (h'.mdifferentiableAt (by simp)) ((he z).mdifferentiableAt (by simp))⟩
    rwa [hc]
  · rintro ⟨h, ho⟩
    rw [IsPlaneDiffeoAt, ← hc]
    exact ⟨(he z).comp (𝓡∂ 2) W.carrier h, ho.comp (preserves_complexToEuclidean z)
      (h.mdifferentiableAt (by simp)) ((he z).mdifferentiableAt (by simp))⟩

/-- **Raw pairs of pants** are the embedded pairs of pants whose parameters run through the standard
pair of pants. -/
theorem isRawPants_iff (θ : ℝ) : IsRawPants W d ↔
    IsEmbeddedPants (StandardPants.surface θ) W.orientation
      (d ∘ Complex.orthonormalBasisOneI.repr.symm) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hmem (z : ℂ) : e z ∈ (StandardPants.surface θ).openPart ↔
      ‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖ := by
    simp [e, StandardPants.surface, GoldmanTuraev.PlanarSurface.openPart, Complex.dist_eq,
      ← SetLike.mem_coe]
  have hc : (d ∘ e.symm) ∘ e = d := funext fun z => congrArg d (e.symm_apply_apply z)
  rw [IsEmbeddedPants, ← StandardPants.image_pantsDomain θ]
  constructor
  · intro h
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · refine h.continuousOn.comp e.symm.continuous.continuousOn ?_
      rintro _ ⟨z, hz, rfl⟩
      rwa [e.symm_apply_apply]
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
      exact congrArg e (h.injOn hz hw (by simpa [e] using hzw))
    · obtain ⟨z, rfl⟩ := e.surjective y
      obtain ⟨h₀, h₁, h₂⟩ := (hmem z).1 hy
      exact (isPlaneDiffeoAt_iff z).1 (h.isPlaneDiffeoAt z h₀ h₁ h₂)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, fun z h₀ hl hr => (isPlaneDiffeoAt_iff z).2 (h₃ _ ((hmem z).2 ⟨h₀, hl, hr⟩))⟩
    · rw [← hc]
      exact h₁.comp e.continuous.continuousOn (mapsTo_image e pantsDomain)
    · rw [← hc]
      exact h₂.comp e.injective.injOn (mapsTo_image e pantsDomain)

end Published3.Links.EmbeddedPants
