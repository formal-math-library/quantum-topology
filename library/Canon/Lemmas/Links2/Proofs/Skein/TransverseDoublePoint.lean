import Canon.Lemmas.Links2.LinkProjection.TransverseDoublePoint
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Transverse double points of the shadow of a tangle

`Canon.Skein.Tangle.IsTransverseAt` asks that at most two branches of a tangle lie over an interior
point of the surface, and that they cross transversally. The points with this property over which
there are two points of the tangle are the official transverse double points of its projection to
the surface.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.Skein

open Canon Canon.Skein.Tangle LinkProjection

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **The transverse double points of a tangle.** A point of the surface is an official transverse
double point of the projection of a tangle exactly when it lies under two points of the tangle and
the branches of the tangle are transverse there. -/
theorem isTransverseDoublePoint_iff (T : Canon.Skein.Tangle F) (x : F) :
    IsTransverseDoublePoint ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) Prod.fst T.image x ↔
      x ∈ T.shadowCrossings ∧ T.IsTransverseAt x := by
  constructor
  · intro h
    have hi := h.isInteriorPoint
    obtain ⟨γ, δ, hne, hK, hγ, hδ, hs⟩ := h
    have hmem : ∀ y ∈ T.image, y.1 = x → y = γ 0 ∨ y = δ 0 := fun y hy hyx =>
      hK.subset ⟨hy, hyx⟩
    have h0 := hK.symm.subset (mem_insert _ _)
    have h1 := hK.symm.subset (mem_insert_of_mem _ rfl)
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge (by simp)
    have hc : T.IsCurveThrough γ (γ 0) := ⟨hγ.mono fun _ h => h.2, rfl, hγ.mono fun _ h => h.1⟩
    have hd : T.IsCurveThrough δ (δ 0) := ⟨hδ.mono fun _ h => h.2, rfl, hδ.mono fun _ h => h.1⟩
    refine ⟨⟨_, h0.1, _, h1.1, hne, h0.2, h1.2⟩, hi, fun y hy z hz w hw hyx hzx hwx => ?_,
      fun y hy z hz hyz hyx hzx => ?_⟩
    · rcases hmem y hy hyx with rfl | rfl <;> rcases hmem z hz hzx with rfl | rfl <;>
        rcases hmem w hw hwx with rfl | rfl <;> simp
    · rcases hmem y hy hyx with rfl | rfl <;> rcases hmem z hz hzx with rfl | rfl
      · exact absurd rfl hyz
      · exact ⟨γ, δ, hc, hd, hli⟩
      · exact ⟨δ, γ, hd, hc, LinearIndependent.pair_symm_iff.1 hli⟩
      · exact absurd rfl hyz
  · rintro ⟨⟨y, hy, z, hz, hyz, hyx, hzx⟩, h⟩
    obtain ⟨c, d, hc, hd, hi⟩ := h.independent y hy z hz hyz hyx hzx
    refine ⟨c, d, ?_, ?_, hc.eventually_mem.and hc.smooth, hd.eventually_mem.and hd.smooth,
      hi.span_eq_top_of_card_eq_finrank (by simp)⟩
    · rwa [hc.zero, hd.zero]
    · rw [hc.zero, hd.zero]
      refine Subset.antisymm (fun w hw => ?_) ?_
      · rcases h.noTriple y hy z hz w hw.1 hyx hzx hw.2 with e | e | e
        · exact absurd e hyz
        · exact .inl e.symm
        · exact .inr e.symm
      · rintro _ (rfl | rfl)
        exacts [⟨hy, hyx⟩, ⟨hz, hzx⟩]

end Published2.Links.Skein
