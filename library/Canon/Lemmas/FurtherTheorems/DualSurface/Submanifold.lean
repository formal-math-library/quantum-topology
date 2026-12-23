import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Manifold3.ThurstonNormOfHom

/-!
# Dual surfaces are properly embedded

A surface dual to a class of a 3-manifold is a fibre of a map to the circle, over a point near which
the map is a product.  If it is a compact orientable surface, with or without boundary, it is
locally flat with its boundary on the boundary of the manifold, so a proper submanifold.

## Main results

* `FurtherTheorems.DualSurface.exists_halfPlane_chart`: a compact orientable surface has charts to the
  half-plane.
* `FurtherTheorems.DualSurface.isProperSubmanifold_of_isDualSurface`: dual surfaces are properly
  embedded.
-/

open Set Topology Manifold3
open scoped Manifold

namespace FurtherTheorems.DualSurface

/-- A compact orientable surface, possibly disconnected and with boundary, has a chart to the closed
half-plane at each of its points. -/
theorem exists_halfPlane_chart {S : Type*} [TopologicalSpace S] {c : ℕ}
    (hS : Surface.HasChiMinus S c) (s : S) :
    ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), s ∈ ψ.source := by
  obtain ⟨k, C, g, n, hopen, -, hcover, htype, -⟩ := hS
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ s))
  obtain ⟨W, -, -, ⟨e⟩⟩ := (htype j).exists_bordism_tensorPow
  have : Nonempty W.carrier := ⟨e.symm ⟨s, hj⟩⟩
  have he : IsOpenEmbedding fun x => (e x : S) :=
    (hopen j).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hs : (he.toOpenPartialHomeomorph _).symm s = e.symm ⟨s, hj⟩ := by
    have h := (he.toOpenPartialHomeomorph _).left_inv (x := e.symm ⟨s, hj⟩) (by simp)
    simpa using h
  refine ⟨(he.toOpenPartialHomeomorph _).symm.trans
    (chartAt (EuclideanHalfSpace 2) (e.symm ⟨s, hj⟩)), ⟨e.symm ⟨s, hj⟩, by simp⟩, ?_⟩
  show (he.toOpenPartialHomeomorph _).symm s ∈
    (chartAt (EuclideanHalfSpace 2) (e.symm ⟨s, hj⟩)).source
  rw [hs]
  exact mem_chart_source _ _

/-- **Dual surfaces are properly embedded.**  A compact orientable surface, with or without
boundary, that is dual to a class is a proper two-dimensional submanifold: the product neighbourhood
of the surface gives the charts. -/
theorem isProperSubmanifold_of_isDualSurface {N : Type*} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N} {c : ℕ} (h : IsDualSurface φ S)
    (hS : Surface.HasChiMinus S c) : TopManifold.IsProperSubmanifold 3 2 S := by
  obtain ⟨f, p, U, e, hU, hpU, hfS, hf, -⟩ := h
  have hmem : ∀ {x}, x ∈ S ↔ f x = p := fun {x} => by rw [← hfS]; rfl
  have hc : IsOpenEmbedding fun q : ↥S × ↥U => (e.symm (q.2, q.1) : N) :=
    (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hfc : ∀ q : ↥S × ↥U, f (e.symm (q.2, q.1)) = q.2 := fun q => by
    rw [← hf, e.apply_symm_apply]
  have hpre : (fun q : ↥S × ↥U => (e.symm (q.2, q.1) : N)) ⁻¹' S =
      univ ×ˢ {(⟨p, hpU⟩ : ↥U)} := by
    ext q
    rw [mem_preimage, hmem, hfc]
    simp [Subtype.ext_iff]
  have hslice : TopManifold.IsProperSubmanifold 3 2 (univ ×ˢ {(⟨p, hpU⟩ : ↥U)} : Set (↥S × ↥U)) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      (exists_halfPlane_chart hS)
      ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p).subtypeRestr
        (s := (⟨U, hU⟩ : TopologicalSpace.Opens Circle)) ⟨⟨p, hpU⟩⟩,
        by simp [OpenPartialHomeomorph.subtypeRestr_source]⟩
  refine ⟨by norm_num, ?_, fun x hx => ?_⟩
  · rw [← hfS]
    exact isClosed_singleton.preimage f.continuous
  · have hxU : x ∈ f ⁻¹' U := by
      rw [mem_preimage, hmem.1 hx]
      exact hpU
    have hx' : (e.symm (⟨p, hpU⟩, (e ⟨x, hxU⟩).2) : N) = x := by
      rw [← show e ⟨x, hxU⟩ = (⟨p, hpU⟩, (e ⟨x, hxU⟩).2) from
        Prod.ext (Subtype.ext ((hf _).trans (hmem.1 hx))) rfl, e.symm_apply_apply]
    have hq := hslice.2.2 ((e ⟨x, hxU⟩).2, ⟨p, hpU⟩) (by simp)
    rw [← hpre] at hq
    rw [← hx']
    exact hq.imp (fun h => h.of_isOpenEmbedding hc) fun h => h.of_isOpenEmbedding hc

end FurtherTheorems.DualSurface
