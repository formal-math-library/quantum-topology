/-
Another 3-manifold at an end of a 4-manifold.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarFrames

/-!
# Change of the 3-manifold at an end

The end of a collar can be parametrised by another 3-manifold, along a diffeomorphism.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.collarFrame c t s v`: a pair of tangent vectors in a collar.
* `FurtherTheorems.LinksInSpheres.IsProductInCollar.comp_prodMap`: product surfaces stay products.
-/

open scoped Manifold ContDiff
open Manifold FoamCat Lasagna Set

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {W N N' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- A pair of tangent vectors in a collar: `s` times the direction of the half line, and a tangent
vector of the 3-manifold. -/
def collarFrame (c : EuclideanHalfSpace 1 × N → W) (t : EuclideanHalfSpace 1) (s : ℝ)
    (v : TangentBundle (𝓡 3) N) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W :=
  (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      ⟨(t, v.proj), (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
    tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩)

/-- Such a pair in a collar with another 3-manifold at the end. -/
theorem collarFrame_comp_prodMap {c : EuclideanHalfSpace 1 × N → W}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c) (f : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (t : EuclideanHalfSpace 1) (s : ℝ) (v : TangentBundle (𝓡 3) N') :
    collarFrame (c ∘ Prod.map id f) t s v = collarFrame c t s (tangentMap (𝓡 3) (𝓡 3) f v) := by
  have hm : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3))
      (Prod.map id f : EuclideanHalfSpace 1 × N' → _) (t, v.proj) _ :=
    (hasMFDerivAt_fst (t, v.proj)).prodMk (HasMFDerivAt.comp (t, v.proj)
      ((f.contMDiff v.proj).mdifferentiableAt (by simp)).hasMFDerivAt (hasMFDerivAt_snd _))
  have h1 : ∀ u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (t, v.proj),
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (c ∘ Prod.map id f) ⟨(t, v.proj), u⟩ =
        tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
          ⟨(t, f v.proj), (u.1, mfderiv (𝓡 3) (𝓡 3) f v.proj u.2)⟩ := fun u => by
    rw [tangentMap_comp_at _ (hc _) hm.mdifferentiableAt]
    exact congrArg _ (congrArg (Bundle.TotalSpace.mk _) (DFunLike.congr_fun hm.mfderiv u))
  exact Prod.ext ((h1 _).trans (congrArg (fun ξ => tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
    ⟨(t, f v.proj), (EuclideanSpace.single (0 : Fin 1) s, ξ)⟩)
      (map_zero (mfderiv (𝓡 3) (𝓡 3) f v.proj)))) (h1 _)

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N']

/-- A diffeomorphism that carries the tangent vectors of a link to those of another carries the
points of the one to those of the other. -/
theorem mem_carrier_iff_of_tangents {K : OrientedFramedLink (𝓡 3) N}
    {K' : OrientedFramedLink (𝓡 3) N'} (f : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hf : tangentMap (𝓡 3) (𝓡 3) f '' K'.tangents = K.tangents) (x : N') :
    f x ∈ K.carrier ↔ x ∈ K'.carrier := by
  rw [OrientedFramedLink.carrier, ← hf, image_image]
  constructor
  · rintro ⟨v, hv, hx⟩
    exact ⟨v, hv, f.injective hx⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- A product in a collar stays one when the 3-manifold is replaced along a diffeomorphism that
carries its link to the other one. -/
theorem IsProductInCollar.comp_prodMap [IsManifold (𝓡∂ 4) ∞ W] {K : OrientedFramedLink (𝓡 3) N}
    {K' : OrientedFramedLink (𝓡 3) N'} {c : EuclideanHalfSpace 1 × N → W} {s : ℝ}
    {F : OrientedSurface (𝓡∂ (3 + 1)) W} (h : IsProductInCollar K c s F)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c) (f : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hf : tangentMap (𝓡 3) (𝓡 3) f '' K'.tangents = K.tangents) :
    IsProductInCollar K' (c ∘ Prod.map id f) s F :=
  ⟨fun p => (h.1 _).trans (mem_carrier_iff_of_tangents f hf p.2), fun t v hv =>
    mem_of_eq_of_mem (collarFrame_comp_prodMap hc f t s v)
      (h.2 t _ (hf.le (mem_image_of_mem _ hv)))⟩

end FurtherTheorems.LinksInSpheres

end
