/-
Diffeomorphic cobordisms between links in 3-spheres have the same readings.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Equivalence
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabChart
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceReading

/-!
# Readings of diffeomorphic cobordisms

A diffeomorphism that carries the surface of one cobordism to that of another one, and respects the
collars, carries product coordinates to product coordinates in which the same link cobordisms of
`ℝ³` are read.

## Main results

* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsDiffeomorphism.mem_iff`: the surfaces.
* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsDiffeomorphism.isSlabChart`: the coordinates.
* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsDiffeomorphism.isReadIn`: the readings.
-/

open BordismB FoamCat Lasagna Set Metric
open scoped Manifold ContDiff

namespace FurtherTheorems.LinksInSpheres

variable {X Y : LinkInSphere} {C C' : OrientedCobordism X Y}
  {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
  {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.sphere.carrier}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.sphere.carrier}
  {Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → C.space.carrier}

namespace OrientedCobordism.IsDiffeomorphism

/-- A diffeomorphism of cobordisms carries the points of the one surface to those of the other. -/
theorem mem_iff (h : C.IsDiffeomorphism C' ψ) (w : C.space.carrier) :
    ψ w ∈ C'.surface.carrier ↔ w ∈ C.surface.carrier := by
  rw [← h.2.2.2.1]
  exact ψ.injective.mem_set_image

/-- A diffeomorphism of cobordisms carries product coordinates to product coordinates. -/
theorem isSlabChart (h : C.IsDiffeomorphism C' ψ) (hΘ : IsSlabChart C.space f g Θ) :
    IsSlabChart C'.space f g (ψ ∘ Θ) := by
  obtain ⟨-, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, -⟩ := h
  refine ⟨ψ.contMDiff.comp_contMDiffOn hΘ.contMDiffOn, ψ.injective.comp_injOn hΘ.injOn,
    fun w _ => ?_, fun q hq => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨w, rfl⟩ := ψ.surjective w
    obtain ⟨q, hq, rfl⟩ := hΘ.surjOn (mem_univ w)
    exact ⟨q, hq, rfl⟩
  · rw [mfderiv_comp_mfderivWithin q (ψ.contMDiff.mdifferentiable (by simp) _)
      ((hΘ.contMDiffOn q hq).mdifferentiableWithinAt (by simp))
      ((uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) q hq)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (hΘ.bijective q hq)
  · exact (congrArg ψ (hΘ.bottom p)).trans (hin _ (by simpa [Manifold.halfLineMk] using hε))
  · exact (congrArg ψ (hΘ.top p)).trans (hout _ (by simpa [Manifold.halfLineMk] using hε'))

/-- **Diffeomorphic cobordisms have the same readings.** -/
theorem isReadIn (h : C.IsDiffeomorphism C' ψ) (hΘ : IsSlabChart C.space f g Θ)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {S : Knot.LinkCobordism L L'}
    (hτ : IsSphereChart q τ) (hS : IsReadIn C.surface Θ τ S) :
    IsReadIn C'.surface (ψ ∘ Θ) τ S := by
  refine ⟨fun x t ht => (hS.mem_iff x t ht).trans (h.mem_iff _).symm, fun U φ hφ v hv ht => ?_⟩
  have hF := (mdifferentiableAt_slab hΘ.contMDiffOn hτ ht).comp v
    (hφ.differentiableAt hv).mdifferentiableAt
  have hc : ∀ u : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4)
      (fun w => (ψ ∘ Θ) (τ (φ w).1, (φ w).2)) v u = mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ
        (Θ (τ (φ v).1, (φ v).2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4)
          (fun w => Θ (τ (φ w).1, (φ w).2)) v u) := fun u =>
    DFunLike.congr_fun (mfderiv_comp v (ψ.contMDiff.mdifferentiable (by simp) _) hF) u
  rw [← h.2.2.2.2]
  refine ⟨_, hS.mem_frames U φ hφ v hv ht, Prod.ext ?_ ?_⟩
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (hc (0, 1)).symm)
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (hc (1, 0)).symm)

end OrientedCobordism.IsDiffeomorphism

end FurtherTheorems.LinksInSpheres
