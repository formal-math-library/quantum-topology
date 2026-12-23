/-
The vectors of the framed links in a 3-manifold with boundary.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.GilmerMasbaum.SurgeryScalar
import Canon.Published2.BHMV.LinkVectors

/-!
# The vectors of the framed links in a 3-manifold with boundary

A compact 3-manifold with boundary `S` gives, with every framed link in its interior, a vector of
the space `V_p(S)` of Blanchet, Habegger, Masbaum and Vogel.  In the proofs the links are curves
with a vector field, and officially they are embedded annuli.  The sets of vectors agree.

## Main definitions and results

* `Published2.Links.BHMV.filling`: an official 3-manifold with boundary `S`, in the proofs.
* `Published2.Links.BHMV.image_linkVectors`: the sets of vectors agree for every official
  3-manifold.
* `Published2.Links.BHMV.exists_image_linkVectors_eq`: every set of vectors of the proofs is one of
  these.
-/

open BordismB Set
open Skein.OtherBridge (linkClass IsInterior)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))

/-- A 3-manifold with boundary `S`, officially a bordism to `S` from a surface without points, as a
weighted bordism from the empty surface. -/
def filling {E S : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S) :
    Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther :=
  ⟨M.toOtherWeighted.bordism.withEmptySource, M.toOtherWeighted.weight⟩

include hp hA hθ

/-- Diffeomorphic 3-manifolds with boundary `S` have the same vectors of links. -/
theorem linkVectors_subset {T : Canon.ExtendedSurface}
    {x y : Canon.LinkedBordism Canon.ExtendedSurface.empty T} (h : x.IsEquivalent y) :
    x.toWeightedBordism.linkVectors θ ⊆ y.toWeightedBordism.linkVectors θ := by
  obtain ⟨hw, φ, ho, hin, hout, -⟩ := h
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  let L' := L.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _
  have hL' : ∀ i t, (L'.band i t).proj ∈
      (Canon.collarModel 2).interior y.bordism.carrier := fun i t =>
    ((φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hL i t)
  exact ⟨⟨L', hL'⟩, (WRT.vector_congr hp hA hθ (x := x.toWeightedBordism.withLink L hL)
    (y := y.toWeightedBordism.withLink L' hL') ⟨hw, φ, ho, hin, hout, .refl _⟩).symm⟩

/-- **The vectors of the framed links in a 3-manifold with boundary `S` agree**, for every official
3-manifold `M`: the isomorphism of the spaces `V_p(S)` carries the official set onto that of the
proofs. -/
theorem image_linkVectors {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) :
    WRT.stateSpaceEquiv hp hA hθ S '' Published2.BHMV.linkVectors p A M =
      (filling M).linkVectors θ := by
  have hi : ∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (i) (t : ℝ),
      ((M.toBordismB.toOtherLink K).band i t).proj ∈
        (Canon.collarModel 2).interior (filling M).bordism.carrier := fun K i t =>
    M.toBordismB.isInterior_toOtherLink K _
      ((M.toBordismB.toOtherLink K).proj_band_mem_image i t)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨K, rfl⟩, rfl⟩
    exact ⟨⟨M.toBordismB.toOtherLink K, hi K⟩, (WRT.stateSpaceEquiv_mk ..).symm⟩
  · rintro _ ⟨⟨L, hL⟩, rfl⟩
    obtain ⟨L₀, rfl⟩ : ∃ L₀ : Canon.FramedLink (Canon.collarModel 2) M.toBordismB.toOther.carrier,
      L₀ = L := ⟨L, rfl⟩
    obtain ⟨K', hK'⟩ := Quotient.exists_rep (linkClass L₀)
    obtain ⟨K, hK⟩ := M.toBordismB.exists_framedLink_eq_preimage K'
    exact ⟨_, ⟨K, rfl⟩, (WRT.stateSpaceEquiv_mk ..).trans (WRT.vector_congr hp hA hθ
      (Canon.WeightedBordism.isEquivalent_withLink (filling M) (M.toBordismB.isIsotopic_toOtherLink
        hK (Canon.LinkedBordism.image_subset_interior (M := filling M) hL) hK'.symm) hL
          (hi K))).symm⟩

/-- For every 3-manifold `H` of the proofs with boundary `S` there is an official one with the same
vectors of framed links. -/
theorem exists_image_linkVectors_eq {S : ExtendedSurface}
    (H : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther) :
    ∃ (E : ExtendedSurface) (_ : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S),
      WRT.stateSpaceEquiv hp hA hθ S '' Published2.BHMV.linkVectors p A M = H.linkVectors θ := by
  obtain ⟨⟨⟨E, hE⟩, M, L⟩, h⟩ := WRT.exists_fillingLinked_isEquivalent
    (H.withLink (Canon.FramedLink.emptyLink _ _) fun i => i.elim0)
  exact ⟨E, hE, M, (image_linkVectors hp hA hθ M).trans
    ((linkVectors_subset hp hA hθ h).antisymm (linkVectors_subset hp hA hθ h.symm))⟩

end Published2.Links.BHMV

end
