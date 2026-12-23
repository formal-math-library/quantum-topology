/-
The homeomorphism of two complexes given by a bijection of their vertices.
-/
import Canon.Lemmas.Links2.Proofs.GeometricComplex.Barycentric
import Canon.Other.Proofs.Lemmas.Manifold.RelabelledComplex
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold

/-!
# The homeomorphism given by a bijection of vertices

A bijection of the vertices of two finite complexes that matches their faces gives a piecewise
linear homeomorphism of their realisations.  The map of the proofs is the official linear extension
of the map of the vertices.

## Main results

* `Published2.Links.PiecewiseLinear.ofVertexEquiv_eq_linearExtension`
-/

open Geometry.SimplicialComplex Published2.GeometricComplex

namespace Published2.Links.PiecewiseLinear

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-- **The homeomorphism given by a bijection `e` of vertices is the linear extension of `e`.**  Let
`e` match the faces of two finite complexes, and let `f` send each vertex `v` of the standard
realisation of the first, a basis vector, to the basis vector of `e v`.  Then the piecewise linear
homeomorphism of the proofs is the official linear extension of `f`, at every point of the
polyhedron. -/
theorem ofVertexEquiv_eq_linearExtension (e : V ≃ W)
    (h : ∀ s, s.map e.toEmbedding ∈ L.faces ↔ s ∈ K.faces)
    {f : (standardRealization K.toPreAbstractSimplicialComplex).vertices → W → ℝ}
    (hf : ∀ v hv, f ⟨Pi.single v 1, hv⟩ = Pi.single (e v) 1)
    (x : (standardRealization K.toPreAbstractSimplicialComplex).space) :
    (Canon.PLHomeomorph.ofVertexEquiv e h).toFun x = linearExtension _ f x := by
  set g : (V → ℝ) →ᴬ[ℝ] (W → ℝ) :=
    (LinearMap.funLeft ℝ ℝ e.symm).toContinuousLinearMap.toContinuousAffineMap
  have hfg : f = fun v => g v.1 := by
    funext ⟨u, hu⟩
    obtain ⟨s, hs, hsu⟩ := id hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (hsu ▸ Finset.mem_singleton_self u)
    refine (hf v hu).trans (funext fun w => ?_)
    change _ = (Pi.single v 1 : V → ℝ) (e.symm w)
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  obtain ⟨t, ht, hx⟩ := mem_space_iff.1 x.2
  rw [hfg, ← GeometricComplex.vertexMap_eq_linearExtension, Canon.vertexMap_eq_affine ht hx
    (g := g) fun _ _ => rfl]
  rfl

end Published2.Links.PiecewiseLinear
