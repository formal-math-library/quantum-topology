import Canon.Lemmas.Links3.Knot.SurfaceImageFixed
import Canon.Lemmas.Links3.Proofs.Knot.SurfaceInFourSpace
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Images of link cobordisms under diffeomorphisms of the slab

Some proofs carry a cobordism in the slab `ℝ³ × [0, 1]` by a diffeomorphism to another one, and have
two names for the result: one for all diffeomorphisms, with any links that the result cuts out of
the two ends, and one for those that fix both ends. If such a cobordism and an official surface in
four-space are the same oriented surface, then so are their images.

## Main results

* `Published3.Links.SurfaceImage.isSame_pushforward`
* `Published3.Links.SurfaceImage.isSame_map`
-/

open Canon (SpaceTime)
open Published3.Links.SurfaceInFourSpace (IsSame)
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceImage

variable {n₀ n₁ n₀' n₁' : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀'}
  {L₁' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁'} {M₀ M₁ M₀' M₁' : Canon.Link}
  {T : Canon.LinkCobordism M₀ M₁} {S : Knot.SurfaceInFourSpace L₀ L₁}

/-- **Images.** A diffeomorphism of the slab carries a cobordism of the proofs and an official
surface that are the same oriented surface to the same oriented surface. -/
theorem isSame_pushforward (h : IsSame T S) (ψ : SpaceTime ≃ₘ[ℝ] SpaceTime)
    (hψ : CarriesEnds ψ L₀ L₁ L₀' L₁')
    (h₀ : Canon.IsOrientedSlice (ψ '' T.carrier) (fun q u v => T.IsPositiveFrame (ψ.symm q)
      (fderiv ℝ ψ.symm q u) (fderiv ℝ ψ.symm q v)) 0 M₀')
    (h₁ : Canon.IsOrientedSlice (ψ '' T.carrier) (fun q u v => T.IsPositiveFrame (ψ.symm q)
      (fderiv ℝ ψ.symm q u) (fderiv ℝ ψ.symm q v)) 1 M₁') :
    IsSame (T.pushforward ψ.toEquiv ψ.contMDiff.contDiff ψ.symm.contMDiff.contDiff hψ.1 h₀ h₁)
      (SurfaceInFourSpace.image S ψ hψ) :=
  ⟨congrArg (ψ '' ·) h.surface_eq, fun _ _ _ hp => h.wedge_pos _ _ _ hp⟩

/-- **Images, with fixed ends.** A diffeomorphism of the slab that fixes both ends pointwise carries
a cobordism of the proofs and an official surface that are the same oriented surface to the same
oriented surface. -/
theorem isSame_map (h : IsSame T S) (ψ : SpaceTime ≃ₘ[ℝ] SpaceTime)
    (hψ : ∀ p, 0 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (hf : ∀ x, ψ (x, 0) = (x, 0) ∧ ψ (x, 1) = (x, 1)) :
    IsSame (T.map ψ.toEquiv ψ.contMDiff.contDiff ψ.symm.contMDiff.contDiff hf hψ)
      (SurfaceInFourSpace.image S ψ (carriesEnds_of_fixed ψ hψ hf L₀ L₁)) :=
  isSame_pushforward h ψ _ _ _

end Published3.Links.SurfaceImage
